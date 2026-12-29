"""The 60 agent runs: which contain all expert tasks, and which are valid sequences?

Also counts the failed runs and, for the scenario with one server, in which orders the two incomparable
pairs appear (first occurrences). Repeated tasks are kept. Actions that are not in the expert order are ignored.
Usage: python3 agent_sequences.py REPO
"""

from pathlib import Path
import json
import sys
from collections import Counter

root = Path(sys.argv[1]) / "data" / "cloud_iac_dataset"
totals = Counter()
seen = Counter()
for file in sorted((root / "traces").glob("trace_*.json")):
    record = json.loads(file.read_text(encoding="utf-8"))
    name = record["intent"]["intent_type"]
    graph = root / "ground_truth" / (name + ".json")
    edges = json.loads(graph.read_text(encoding="utf-8"))["edges"]
    tasks = {label for edge in edges for label in edge}
    actions = record["action_sequence"]
    sequence = [task for task in actions if task in tasks]
    covers = set(sequence) == tasks
    once = covers and len(sequence) == len(tasks)
    valid = once and all(sequence.index(a) < sequence.index(b) for a, b in edges)
    totals["runs"] += 1
    totals["runs marked as failed"] += record["status"] != "success"
    if name == "simple_ecs":
        for other in ("CreateSecurityGroup", "AuthorizeSecurityGroup"):
            if other in actions:
                first = actions.index("CreateVSwitch") < actions.index(other)
                seen["CreateVSwitch before " + other if first else other + " before CreateVSwitch"] += 1
    totals["first subnet before first firewall"] += actions.index("CreateVSwitch") < actions.index(
        "CreateSecurityGroup"
    )
    totals["all task labels present"] += covers
    totals["all present with repeated labels"] += covers and not once
    totals["valid after projection"] += valid
    totals["valid without projection"] += valid and actions == sequence
    if covers:
        print(
            "run",
            file.name.split("_")[1] + "_" + file.stem.split("_")[-1],
            name,
            "valid after projection" if valid else "not valid after projection",
        )
for key, value in totals.items():
    print(key, value)
print("one server, orders of the incomparable pairs:", dict(seen))
