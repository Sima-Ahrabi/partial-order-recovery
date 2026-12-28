# Data

## Included

| File | Content |
|---|---|
| `two_chains.txt` | Two parallel chains of five tasks |
| `chains_5_25.txt`, `chains_15_15.txt`, `chains_1_29.txt` | Two parallel chains between a first and a last task |
| `genome_order.txt`, `one_order.txt` | The order of the genome workflow with 41 tasks, in two formats |

The input formats differ by program.

- `two_chains.txt` uses a tree expression for `fast_algorithm.cpp`. Each `x` represents a
  distinct task. `SEQ` orders the children and `AND` puts them in parallel.
- `chains_*.txt` and `genome_order.txt` start with the task count. For each task in order,
  its predecessor count is followed by the zero-based indices of all its predecessors.
- `one_order.txt` is for `real_orders.cpp`. Its header contains the instance name, task count
  and series-parallel flag (1 or 0). The predecessor lists follow as whitespace-separated integers.

The genome workflow is the instance `epigenomics-chameleon-hep-1seq-100k-001` of WfCommons WfInstances
(https://github.com/wfcommons/WfInstances, commit `d939d374183deb3468a7fab5b5ecedafbf6a2f99`, license LGPL-3.0). Only the order of its
tasks is stored here.

## Not included

**Cloud scenarios and agent runs (REPO).** Use the public [Cloud-IaC-6 study](https://proceedings.mlr.press/v306/li26x.html) and its
[po_inference_agent repository](https://github.com/search?q=po_inference_agent+in%3Aname&type=repositories). Check out
commit `f87e137dfa9d5ec936413328de3252ab7d4901f4` and use the local checkout path in place of `REPO`.
Use absolute paths. Start each command block in the repository root.

```
cd python
python3 cloud_runs.py REPO 1000
python3 cloud_histories.py REPO 100
python3 cloud_failure.py REPO
python3 cloud_structure.py REPO
python3 server_example.py REPO
python3 agent_sequences.py REPO
python3 introduction_numbers.py REPO
```

The scripts use only the core of the simulator. There is no connection to a real cloud system.

**Other workflows (WFROOT).** Get WfInstances at the commit above. WFROOT is the folder that contains `pegasus` and
`makeflow`.

```
cd python
python3 export_orders.py WFROOT REPO/data/cloud_iac_dataset orders.txt
g++ -O3 -std=c++17 -fopenmp ../cpp/real_orders.cpp -o real_orders
./real_orders orders.txt 1000 20000 104
```

For Section S6, leave out the rows that start with `agent:` and keep the orders with 11 to 104 tasks. The value 20001
means that more than 20,000 runs were needed.
