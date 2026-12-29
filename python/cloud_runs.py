"""Section 5.1 and Table 3: controlled runs on the public cloud simulator.

The scheduler receives no order. It tries tasks, and the simulator refuses a task if a prerequisite is missing.
  priority: one random ranking per run; the first accepted task, from the highest rank down, is the next task.
  step: a new random ranking at every step.
Only the core of the simulator is loaded (state, clock, router, handlers). No account and no network are needed.
Writes cloud_runs.csv and simulator.log to the current folder.
Usage: python3 cloud_runs.py REPO [repetitions]
"""

import sys, json, random, glob, os, logging, collections, math, types

root = sys.argv[1]
R = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
h = logging.FileHandler("simulator.log", mode="w")
h.setLevel(logging.DEBUG)
h.setFormatter(logging.Formatter("%(asctime)s %(name)s %(levelname)s %(message)s"))
s = logging.StreamHandler()
s.setLevel(logging.WARNING)
logging.basicConfig(level=logging.DEBUG, handlers=[h, s])
sys.path.insert(0, root)
import execution  # empty package file

g = types.ModuleType("execution.aliyun_gym")
g.__path__ = [root + "/execution/aliyun_gym"]
sys.modules["execution.aliyun_gym"] = g  # its __init__ would load the client classes for the real cloud
from execution.aliyun_gym.core.state_store import StateStore
from execution.aliyun_gym.core.chaos_injector import ChaosInjector
from execution.aliyun_gym.core.time_keeper import VirtualClock
from execution.aliyun_gym.core.action_router import ActionRouter

state, clock = StateStore(), VirtualClock()
router = ActionRouter(state, ChaosInjector(failure_rate=0.0), clock, enable_latency=False)
NO = "not-created-yet"


def call(b, a):
    """One API call. b holds the identifiers that earlier steps have returned. Missing ones are sent as 'not-created-yet'."""
    v = lambda k: b.get(k, NO)
    reg = {"RegionId": "cn-hangzhou"}
    P, q = {
        "CreateVpc": ("VPC", dict(CidrBlock="172.16.0.0/12")),
        "CreateVSwitch": ("VPC", dict(VpcId=v("VpcId"), ZoneId="cn-hangzhou-h", CidrBlock="172.16.0.0/24")),
        "CreateSecurityGroup": ("ECS", dict(VpcId=v("VpcId"))),
        "AuthorizeSecurityGroup": (
            "ECS",
            dict(
                SecurityGroupId=v("SecurityGroupId"),
                IpProtocol="tcp",
                PortRange="80/80",
                SourceCidrIp="0.0.0.0/0",
            ),
        ),
        "RunInstances": (
            "ECS",
            dict(
                VSwitchId=v("VSwitchId"),
                SecurityGroupId=v("SecurityGroupId"),
                InstanceType="ecs.c6.large",
                ImageId="centos_7_9_x64_20G_alibase_20230816.vhd",
                Amount=1,
            ),
        ),
        "CreateLoadBalancer": (
            "SLB",
            dict(
                VpcId=v("VpcId"),
                VSwitchId=v("VSwitchId"),
                AddressType="intranet",
                LoadBalancerSpec="slb.s1.small",
            ),
        ),
        "CreateLoadBalancerHTTPListener": (
            "SLB",
            dict(
                LoadBalancerId=v("LoadBalancerId"),
                ListenerPort=80,
                BackendServerPort=80,
                StickySession="off",
                HealthCheck="on",
                Bandwidth=-1,
            ),
        ),
        "StartLoadBalancerListener": (
            "SLB",
            dict(LoadBalancerId=v("LoadBalancerId"), ListenerPort=80, ListenerProtocol="http"),
        ),
        "AddBackendServers": (
            "SLB",
            dict(
                LoadBalancerId=v("LoadBalancerId"),
                BackendServers=json.dumps([{"ServerId": v("ServerId"), "Weight": "100"}]),
            ),
        ),
        "CreateDBInstance": (
            "RDS",
            dict(
                VpcId=v("VpcId"),
                VSwitchId=v("VSwitchId"),
                Engine="MySQL",
                EngineVersion="8.0",
                DBInstanceClass="mysql.n2.medium.2c",
                DBInstanceStorage=20,
                DBInstanceNetType="Intranet",
                SecurityIPList="172.16.0.0/12",
                PayType="Postpaid",
            ),
        ),
        "CreateAccount": (
            "RDS",
            # Fixed dummy values for the local simulator only. Never supply real credentials.
            dict(DBInstanceId=v("DBInstanceId"), AccountName="testuser", AccountPassword="Example@12345"),
        ),
        "ModifySecurityIps": ("RDS", dict(DBInstanceId=v("DBInstanceId"), SecurityIps="172.16.0.0/12")),
        "CreateInstance": (
            "REDIS",
            dict(VpcId=v("VpcId"), VSwitchId=v("VSwitchId"), InstanceClass="redis.master.mid.default"),
        ),
        "DescribeInstanceAttribute": ("REDIS", dict(InstanceId=v("CacheId"))),
        "AllocateEipAddress": ("VPC", dict(Bandwidth="5", InternetChargeType="PayByTraffic")),
        "AssociateEipAddress": (
            "VPC",
            dict(AllocationId=v("AllocationId"), InstanceId=v("LoadBalancerId"), InstanceType="SlbInstance"),
        ),
    }[a]
    r = router.dispatch(a, dict(reg, **q), product=P)
    if "Code" in r:
        return r["Code"]
    new = {
        "CreateVpc": "VpcId",
        "CreateVSwitch": "VSwitchId",
        "CreateSecurityGroup": "SecurityGroupId",
        "CreateLoadBalancer": "LoadBalancerId",
        "CreateDBInstance": "DBInstanceId",
        "AllocateEipAddress": "AllocationId",
    }.get(a)
    if new:
        b[new] = r[new]
    if a == "RunInstances":
        b["ServerId"] = r["InstanceIdSets"]["InstanceIdSet"][0]
    if a == "CreateInstance":
        b["CacheId"] = r["InstanceId"]
    return None


errors = collections.Counter()


def reset():
    state.clear()
    clock.reset()


def one_run(V, rule, rng):
    reset()
    b = {}
    out = []
    left = list(V)
    calls = 0
    if rule == "priority":
        rng.shuffle(left)  # the place in this list is the priority in this run
    while left:
        for a in (left if rule == "priority" else rng.sample(left, len(left))):
            calls += 1
            e = call(b, a)
            if e is None:
                break
            errors[a, e] += 1
        else:
            raise RuntimeError(("stuck", left, dict(errors)))
        left.remove(a)
        out.append(a)
    return out, calls


def enforced(V):
    """The order inferred from the simulator: for every reachable set of completed tasks, test every remaining task."""
    seen = {frozenset(): ()}
    st = [()]
    ok = collections.defaultdict(list)
    while st:
        hist = st.pop()
        for a in V:
            if a in hist:
                continue
            reset()
            b = {}
            for x in hist:
                assert call(b, x) is None
            if call(b, a) is None:
                ok[a].append(set(hist))
                k = frozenset(hist + (a,))
                if k not in seen:
                    seen[k] = hist + (a,)
                    st.append(hist + (a,))
    need = {a: set.intersection(*ok[a]) for a in V}
    for k in seen:  # a step is available exactly when its needed steps are finished
        for a in V:
            if a not in k:
                assert (need[a] <= k) == any(k == s for s in ok[a]), (a, k)
    return need, len(seen)


def closure(V, E):
    P = {v: set() for v in V}
    for a, b in E:
        P[b].add(a)
    for _ in V:
        for v in V:
            for u in list(P[v]):
                P[v] |= P[u]
    return P


if __name__ == "__main__":
    res = []
    for f in sorted(
        glob.glob(root + "/data/cloud_iac_dataset/ground_truth/*.json"),
        key=lambda f: (len({x for e in json.load(open(f))["edges"] for x in e}), f),
    ):
        d = json.load(open(f))
        name = os.path.basename(f)[:-5]
        V = sorted({x for e in d["edges"] for x in e})
        X = closure(V, d["edges"])
        T, states = enforced(V)
        print(
            f"\n## {name}: {len(V)} steps; {states} reachable states; relations: experts {sum(map(len,X.values()))}, enforced by the simulator {sum(map(len,T.values()))}"
        )
        print(
            "   experts only:",
            sorted((a, b) for b in V for a in X[b] - T[b]),
            "| simulator only:",
            sorted((a, b) for b in V for a in T[b] - X[b]),
        )
        for rule in ("priority", "step"):
            Ns = []
            calls = runs = 0
            for r in range(R):
                rng = random.Random(f"{name}-{rule}-{r}")
                I = {b: set(V) - {b} for b in V}
                N = 0
                while I != T:
                    o, c = one_run(V, rule, rng)
                    N += 1
                    calls += c
                    runs += 1
                    done = set()
                    for a in o:
                        I[a] &= done
                        done.add(a)
                Ns.append(N)
            Ns.sort()
            q = Ns[math.ceil(0.95 * R) - 1]
            print(
                f"   {rule:8s} runs until the recovered order is exact: median {Ns[R//2]}, 95% of {R} repetitions at most {q}, largest {Ns[-1]}; API calls per run {calls/runs:.1f}",
                flush=True,
            )
            res.append(
                (
                    name,
                    len(V),
                    sum(map(len, T.values())),
                    rule,
                    R,
                    Ns[R // 2],
                    q,
                    Ns[-1],
                    round(calls / runs, 1),
                )
            )
    print("\nreasons why the simulator refused a step:")
    [print("  ", *k, v) for k, v in sorted(errors.items())]
    with open("cloud_runs.csv", "w") as f:
        f.write("task,steps,relations,rule,repetitions,median,q95,max,api_calls_per_run\n")
        [f.write(",".join(map(str, x)) + "\n") for x in res]
