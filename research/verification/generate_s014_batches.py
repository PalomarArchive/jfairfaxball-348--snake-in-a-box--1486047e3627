#!/usr/bin/env python3
"""Generate bounded proof trees, not trusted certificates. Every leaf is kernel checked."""
import argparse
from math import comb
from pathlib import Path

def generate(r, cap):
    out = ["module", "", "public import Snake240Arithmetic", "", "public section",
           "namespace Snake240", "", "set_option maxRecDepth 10000",
           "set_option maxHeartbeats 2000000", ""]
    leaves = 0
    covered = 0
    def visit(pre, remaining, low):
        nonlocal leaves, covered
        name = f"degree{r}_b_" + ("_".join(map(str, pre)) if pre else "root")
        expr = f"batchOK {r} [{','.join(map(str, pre))}] {remaining} {low} = true"
        size = comb(9-low+remaining, remaining)
        if size <= cap:
            leaves += 1
            covered += size
            out.extend([f"theorem {name} : {expr} := by decide +kernel", ""])
        else:
            assert remaining > 0 and low < 9
            children = [visit(pre+[k], remaining-1, k) for k in range(low, 10)]
            n = len(children)
            out.extend([f"theorem {name} : {expr} := by", "  apply batchStep",
                        "  intro i hi", "  have hib := List.mem_range.mp hi",
                        "  have hc : " + " ∨ ".join(f"i = {i}" for i in range(n)) + " := by omega",
                        "  rcases hc with " + " | ".join(["rfl"]*n)])
            out.extend(f"  · exact {child}" for child in children)
            out.append("")
        return name
    root = visit([], r, 1)
    assert covered == comb(8+r, r)
    out += [f"#print axioms {root}", "", "end Snake240", ""]
    assert len(out) <= 10000, (r, len(out))
    print(f"degree {r}: {covered} multisets, {leaves} leaves, {len(out)} source lines")
    return "\n".join(out)

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--degree", type=int, choices=range(3, 10), required=True)
    p.add_argument("--cap", type=int, default=64)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    assert a.cap > 0
    a.output.write_text(generate(a.degree, a.cap), encoding="utf-8")
