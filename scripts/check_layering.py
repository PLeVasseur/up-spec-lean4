#!/usr/bin/env python3
"""Programmatic Vertical Layering (L1) Import-Graph & Citation Purity Checker.

Enforces the strict L1 vertical layering invariant over all Lean 4 modules under
UPProtocol/ plus UPProtocol.lean:
  Layer 0 (Prelude):           imports ONLY Prelude
  Layer 1 (Basics):            imports ONLY Prelude, Basics
  Layer 2 (NeutralTransport):  imports ONLY Prelude, Basics, NeutralTransport
  Layer 2 (NeutralWires):      imports ONLY Prelude, Basics, NeutralWires
  Layer 2 (NeutralExecution):  imports ONLY Prelude, Basics, NeutralExecution
  Layer 3 (Profile):           imports ONLY Prelude, Basics, Neutral*, Profile (NEVER Safety)
  Layer 4 (Safety):            imports lower neutral + Profile + Safety
  Layer 5 (Root):              UPProtocol umbrella

Also checks:
  - Strict DAG (zero import cycles via Kahn's algorithm)
  - Zero profile/safety SID or path citations (`safety/`, `ssr-`, `seooc-`, `asil-`, `strict-`)
    in Layer 1 (Basics) and Layer 2 (NeutralTransport / NeutralWires / NeutralExecution)
  - Non-empty Profile -> Neutral dependencies and Safety -> Profile dependencies
"""

from __future__ import annotations

import argparse
import glob
import json
import re
import sys
from collections import defaultdict, deque
from pathlib import Path

LAYER_RANK = {
    "Prelude": 0,
    "Basics": 1,
    "NeutralTransport": 2,
    "NeutralWires": 2,
    "NeutralExecution": 2,
    "Profile": 3,
    "Safety": 4,
    "Root": 5,
}

ALLOWED_IMPORT_LAYERS = {
    "Prelude": {"Prelude"},
    "Basics": {"Prelude", "Basics"},
    "NeutralTransport": {"Prelude", "Basics", "NeutralTransport"},
    "NeutralWires": {"Prelude", "Basics", "NeutralWires"},
    "NeutralExecution": {"Prelude", "Basics", "NeutralExecution"},
    "Profile": {
        "Prelude",
        "Basics",
        "NeutralTransport",
        "NeutralWires",
        "NeutralExecution",
        "Profile",
    },
    "Safety": {
        "Prelude",
        "Basics",
        "NeutralTransport",
        "NeutralWires",
        "NeutralExecution",
        "Profile",
        "Safety",
    },
    "Root": {
        "Prelude",
        "Basics",
        "NeutralTransport",
        "NeutralWires",
        "NeutralExecution",
        "Profile",
        "Safety",
    },
}

NEUTRAL_LAYERS = {"Basics", "NeutralTransport", "NeutralWires", "NeutralExecution"}
# The shared prelude is imported by every layer, so it is held to the same neutral citation and
# vocabulary purity as the neutral layers.
CITATION_SCAN_LAYERS = NEUTRAL_LAYERS | {"Prelude"}

IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.']+)")
FORBIDDEN_NEUTRAL_RE = re.compile(
    r"safety/(?:requirements|profiles|elements)/|\b(?:ssr|seooc|asil|strict)-[a-z0-9-]+|\b(?:seooc|asil|up-rust)\b",
    re.IGNORECASE,
)


def classify_module(mod: str) -> str:
    if mod == "UPProtocol":
        return "Root"
    parts = mod.split(".")
    if len(parts) < 3 or parts[0] != "UPProtocol":
        raise ValueError(f"Unclassified UPProtocol module: {mod}")
    domain = parts[2]
    if domain == "Prelude":
        return "Prelude"
    if domain == "Basics":
        return "Basics"
    if domain == "Transport":
        return "NeutralTransport"
    if domain == "Wires":
        return "NeutralWires"
    if domain == "Execution":
        return "NeutralExecution"
    if domain == "Profile":
        return "Profile"
    if domain == "Safety":
        return "Safety"
    raise ValueError(f"Unknown domain '{domain}' in module '{mod}'")


def path_to_module(path: str) -> str:
    if path == "UPProtocol.lean":
        return "UPProtocol"
    return path[:-5].replace("/", ".")


def parse_imports(path: str) -> list[str]:
    imports: list[str] = []
    with open(path, encoding="utf-8") as f:
        for raw in f:
            line = raw.split("--", 1)[0]
            m = IMPORT_RE.match(line)
            if m:
                imports.append(m.group(1))
    return imports


def main() -> int:
    parser = argparse.ArgumentParser(description="Check L1 vertical layering rules.")
    parser.add_argument("--emit-json", default=None, help="Optional JSON output path.")
    args = parser.parse_args()

    lean_files = sorted(glob.glob("UPProtocol/**/*.lean", recursive=True) + ["UPProtocol.lean"])
    modules: dict[str, dict] = {}
    project_edges: list[dict[str, str]] = []
    import_violations: list[dict[str, str]] = []
    citation_violations: list[dict] = []

    for path in lean_files:
        mod = path_to_module(path)
        layer = classify_module(mod)
        imps = parse_imports(path)
        local_imps = [i for i in imps if i == "UPProtocol" or i.startswith("UPProtocol.")]
        ext_imps = [i for i in imps if i not in local_imps]
        modules[mod] = {
            "path": path,
            "layer": layer,
            "rank": LAYER_RANK[layer],
            "local_imports": local_imps,
            "external_imports": ext_imps,
        }

    # Check vertical import edges and build graph for DAG check
    indegree: dict[str, int] = {m: 0 for m in modules}
    adj: dict[str, list[str]] = defaultdict(list)
    safety_to_profile_edges: list[dict[str, str]] = []
    profile_to_neutral_edges: list[dict[str, str]] = []

    for mod, info in sorted(modules.items()):
        src_layer = info["layer"]
        allowed = ALLOWED_IMPORT_LAYERS[src_layer]
        for target in info["local_imports"]:
            if target not in modules:
                import_violations.append(
                    {
                        "from": mod,
                        "from_layer": src_layer,
                        "to": target,
                        "to_layer": "MISSING",
                        "reason": "Import target module not found in repository",
                    }
                )
                continue
            dst_layer = modules[target]["layer"]
            edge = {"from": mod, "from_layer": src_layer, "to": target, "to_layer": dst_layer}
            project_edges.append(edge)
            # Edge direction in dependency DAG: target -> mod
            adj[target].append(mod)
            indegree[mod] += 1
            if dst_layer not in allowed:
                import_violations.append(
                    {
                        **edge,
                        "reason": f"Layer '{src_layer}' is forbidden from importing layer '{dst_layer}'",
                    }
                )
            if src_layer == "Safety" and dst_layer == "Profile":
                safety_to_profile_edges.append(edge)
            if src_layer == "Profile" and dst_layer in NEUTRAL_LAYERS:
                profile_to_neutral_edges.append(edge)

    # Topological sort (Kahn's algorithm) to prove strict DAG
    q = deque(sorted(m for m, deg in indegree.items() if deg == 0))
    topo_order: list[str] = []
    while q:
        u = q.popleft()
        topo_order.append(u)
        for v in sorted(adj[u]):
            indegree[v] -= 1
            if indegree[v] == 0:
                q.append(v)
    cycles_detected = len(topo_order) != len(modules)

    # Check neutral layer citation purity
    for mod, info in sorted(modules.items()):
        if info["layer"] not in CITATION_SCAN_LAYERS:
            continue
        with open(info["path"], encoding="utf-8") as f:
            for lineno, raw in enumerate(f, 1):
                m = FORBIDDEN_NEUTRAL_RE.search(raw)
                if m:
                    citation_violations.append(
                        {
                            "module": mod,
                            "layer": info["layer"],
                            "path": info["path"],
                            "line": lineno,
                            "match": m.group(0),
                            "text": raw.strip(),
                        }
                    )

    layer_counts: dict[str, int] = defaultdict(int)
    for info in modules.values():
        layer_counts[info["layer"]] += 1

    structural_errors: list[str] = []
    if cycles_detected:
        structural_errors.append("Import cycle detected in UPProtocol module graph")
    if layer_counts["Profile"] == 0:
        structural_errors.append("No Profile layer modules found")
    if not profile_to_neutral_edges:
        structural_errors.append("Profile layer does not import any Neutral layer modules")
    if not safety_to_profile_edges:
        structural_errors.append("Safety layer does not build on any Profile layer modules")

    status = (
        "PASS"
        if not import_violations and not citation_violations and not structural_errors
        else "FAIL"
    )

    report = {
        "schema": "up-spec-lean4.layering-import-graph.v1",
        "status": status,
        "module_count": len(modules),
        "edge_count": len(project_edges),
        "is_dag": not cycles_detected,
        "layer_counts": dict(sorted(layer_counts.items())),
        "import_violations_count": len(import_violations),
        "citation_violations_count": len(citation_violations),
        "structural_errors": structural_errors,
        "import_violations": import_violations,
        "citation_violations": citation_violations,
        "profile_to_neutral_edge_count": len(profile_to_neutral_edges),
        "safety_to_profile_edges": safety_to_profile_edges,
        "topological_order": topo_order,
        "modules": {k: modules[k] for k in sorted(modules)},
        "edges": project_edges,
    }

    if args.emit_json:
        out_path = Path(args.emit_json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"LAYERING_CHECK={status} MODULES={len(modules)} EDGES={len(project_edges)} "
        f"DAG={not cycles_detected} IMPORT_VIOLATIONS={len(import_violations)} "
        f"CITATION_VIOLATIONS={len(citation_violations)} "
        f"SAFETY_TO_PROFILE_EDGES={len(safety_to_profile_edges)}"
    )
    if import_violations:
        for v in import_violations[:20]:
            print("LAYERING_IMPORT_VIOLATION:", v, file=sys.stderr)
    if citation_violations:
        for v in citation_violations[:20]:
            print("NEUTRAL_CITATION_VIOLATION:", v, file=sys.stderr)
    if structural_errors:
        for err in structural_errors:
            print("LAYERING_STRUCTURAL_ERROR:", err, file=sys.stderr)

    return 0 if status == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
