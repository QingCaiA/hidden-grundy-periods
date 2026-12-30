"""Physical slot and independent graph checks from the local Liu replay, generalized."""
import re
from collections import Counter
from .store import require
ALLOW = {"propext", "Classical.choice", "Quot.sound"}

def parse(stdout,mods,requested):
    sizes, axioms, seen, primaries, copies, union = {}, {}, set(), {}, {}, set()
    companions = {}
    delta, summary, graph = None, None, None
    for line in stdout.splitlines():
        tag, *items = line.split("\t")
        if tag == "MODULE":
            m, k = items
            require(m in mods and m not in sizes, line)
            sizes[m] = int(k)
        elif tag == "AX":
            m, n, kind, text = items
            require(m in sizes and (m, n) not in axioms, line)
            require(text.startswith("#[") and text.endswith("]"), line)
            deps = [d.strip() for d in text[2:-1].split(",") if d.strip()]
            require(set(deps) <= ALLOW and len(deps) == len(set(deps)), line)
            require(kind in {"theorem", "definition", "generated-rec", "inductive", "constructor",
                             "recursor", "opaque"}, line)
            union.update(deps)
            axioms[m, n] = kind, ",".join(sorted(deps))
            seen.add(n)
        elif tag == "REPLAY":
            m, n = items
            require((m, n) in axioms and n not in primaries, line)
            primaries[n] = m
        elif tag == "RECHECK":
            m, n, k = items
            require((m, n) in axioms and n in primaries and primaries[n] != m, line)
            require((m, n) not in copies and int(k) > 0, line)
            require(axioms[m, n] == axioms[primaries[n], n], line)
            copies[m, n] = int(k)
        elif tag == "COMPANION":
            n, parent = items
            require(n not in companions and n == parent + "._unsafe_rec", line)
            companions[n] = parent
        elif tag == "DELTA":
            require(len(items) == 1 and delta is None, line)
            delta = int(items[0])
        elif tag.startswith("GRAPH "):
            require(graph is None, line)
            graph = re.fullmatch(r"GRAPH nodes=(\d+) axioms=#\[([^\]]*)\]", line)
            require(graph, line)
        elif tag.startswith("PASS "):
            require(summary is None, line)
            summary = line
        elif line.strip():
            raise RuntimeError(f"unexpected diagnostic: {line}")
    require(set(sizes) == set(mods), "module coverage")
    require(Counter(m for m, n in axioms) == Counter(sizes), "physical slots per module")
    require(graph and int(graph[1]) >= len(seen) and
            {d.strip() for d in graph[2].split(",") if d.strip()} == union, "graph audit")
    require(set(primaries) == seen and len(seen) == delta, "kernel delta coverage")
    require(set(companions) == {n for (m, n), (k, _) in axioms.items() if k == "generated-rec"},
            "generated recursion coverage")
    for n, parent in companions.items():
        require(axioms[primaries[n], parent][0] == "definition", f"missing parent {parent}")
    require({(m, n) for n, m in primaries.items()} | set(copies) == set(axioms),
            "physical replay coverage")
    require(summary == f"PASS modules={len(mods)} entries={len(axioms)} "
                       f"unique={delta} copies={len(copies)}", "replay totals")
    theorems={k for (m,k),(kind,_) in axioms.items() if kind=="theorem"}
    require(set(requested)<=theorems,"entry theorem outside replay closure")
    require(stdout.rstrip().endswith(summary),"missing final marker")
    return dict(modules=len(mods),physical=len(axioms),unique=delta,theorems=len(theorems),
                axioms=sorted(union),copies=len(copies),rechecked=len(copies),companions=len(companions))
