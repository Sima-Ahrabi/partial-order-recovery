"""Functions for workflow files of WfCommons: read, transitive closure, test for series-parallel orders."""

import json


def load(p):
    d = json.load(open(p))
    w = d["workflow"]
    s = w.get("specification", w)
    T = s["tasks"]
    ids = [t.get("id", t["name"]) for t in T]
    ix = {i: k for k, i in enumerate(ids)}
    nm = {t["name"]: k for k, t in enumerate(T)}
    E = set()
    for k, t in enumerate(T):
        for p_ in t.get("parents", []):
            a = ix.get(p_, nm.get(p_))
            if a is not None and a != k:
                E.add((a, k))
        for c in t.get("children", []):
            b = ix.get(c, nm.get(c))
            if b is not None and b != k:
                E.add((k, b))
    return [t["name"] for t in T], E, d


def closure(n, E):
    pred = [0] * n
    ind = [0] * n
    ch = [[] for _ in range(n)]
    for a, b in E:
        ch[a].append(b)
        ind[b] += 1
    q = [i for i in range(n) if ind[i] == 0]
    o = []
    while q:
        x = q.pop()
        o.append(x)
        for y in ch[x]:
            pred[y] |= pred[x] | 1 << x
            ind[y] -= 1
            if ind[y] == 0:
                q.append(y)
    return pred if len(o) == n else None


def is_sp(n, pred):
    succ = [0] * n
    for y in range(n):
        x = pred[y]
        while x:
            b = x & -x
            succ[b.bit_length() - 1] |= 1 << y
            x ^= b
    comp = [pred[i] | succ[i] for i in range(n)]
    st = [(1 << n) - 1]
    while st:
        S = st.pop()
        if S & (S - 1) == 0:
            continue
        for mode in (0, 1):
            left = S
            parts = []
            while left:
                b = left & -left
                c = b
                fr = b
                left ^= b
                while fr:
                    b = fr & -fr
                    fr ^= b
                    i = b.bit_length() - 1
                    nb = (comp[i] if mode == 0 else ~comp[i]) & left
                    c |= nb
                    fr |= nb
                    left &= ~nb
                parts.append(c)
            if len(parts) > 1:
                st += parts
                break
        else:
            return False
    return True
