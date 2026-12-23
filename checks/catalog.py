"""Generate the subject tables and validate the source and proof links."""
import argparse
import re
from collections import defaultdict
from pathlib import Path

# A test exercises the indicated examples or estimates only.
TESTS = {
    "demand/prediction/mask_pairs": "predict:masks predict:margins",
    "demand/locality/shared_probes": "local:moment local:switched local:joint local:forecast",
    "demand/divisions/adaptive_paths": "path:gray path:partial path:sections path:select majority:all",
    "reversible/slack/common_labels": "slack:reverse slack:trit slack:persist slack:number",
    "reversible/cuts/exceptional_blocks": "core:sharp core:allocations slack:switches",
    "reversible/prices/sixteen_slots": "price:sixteen",
    "reversible/transfer/latin_prices": "transfer:four transfer:balanced",
    "reversible/transfer/group_actions": "transfer:fixed transfer:crossing",
    "demand/alternatives/low_excess": "parityfloor:rigid",
    "demand/voting/three_voters": "voting:small",
    "reading/recovery/port_orders": "ports:finite",
    "circuits/addition/five_colors": "five:nineteen",
    "circuits/stability/legal_examples": "examples:five",
    "probability/percolation/hypercube_connectivity": "cubes:three",
    "routing/circulation/cubic_radial_bounds": "cubic:radial cubic:upper cubic:lower",
    "routing/circulation/changes_of_norm": "transition:harmonic transition:sixth",
    "rings/charge_counts": "ring:forests ring:budgets",
    "covers/copying/cover_transitions": "cover:three inter:abelian",
    "covers/depth/three_group_capacity": "cap:three",
    "geometry/replacement/exact_replacement": "grid:threshold",
    "demand/selection/four_values": "sel:zero sel:local",
    "switches/bypasses/paired_demand": "switch:paired",
    "demand/avoidance/conditional_locations": "seven:upper",
}


def link(title, path):
    return f"[{title}]({path})"


def update(path, lines, write):
    content = "\n".join(lines) + "\n"
    if write:
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_text(content)
    assert path.exists() and path.read_text() == content, f"Run make catalog for {path}"


def modules(write):
    rows = ["# Lean modules", "", "Import MathematicalInvention for the entire library.",
            "See [proof scope](formal.md) for the precise statement of each link.", "",
            "| Module | Direct imports |", "| --- | --- |"]
    library = Path("MathematicalInvention")
    modules = {str(p.relative_to(library))[:-5].replace("/", "."): p
               for p in library.rglob("*.lean")}
    project = "MathematicalInvention."
    def imports(path):
        return re.findall(r"^import (\S+)", path.read_text(), re.M)
    root = imports(Path("MathematicalInvention.lean"))
    assert sorted(root) == sorted(project + m for m in modules)
    for name, path in sorted(modules.items()):
        deps = []
        for target in imports(path):
            if target == "Std":
                deps.append("Std")
                continue
            short = target.removeprefix(project)
            assert target.startswith(project) and short in modules, (path, target)
            deps.append(link(short, "../" + str(modules[short])))
        rows.append(f"| {link(name, '../' + str(path))} | {', '.join(deps)} |")
    update(Path("docs/modules.md"), rows, write)
    return set(modules.values())


def catalog(write):
    root = Path("tex/Collected-Results.tex")
    files = [Path(s + ".tex") for s in re.findall(r"\\input\{(.*?)\}", root.read_text())]
    assert len(files) == len(set(files))
    assert set(files) == set(Path("tex").rglob("*.tex")) - {root, Path("tex/Selected-Proofs.tex")}
    tables = defaultdict(list)
    labels, questions, used, seen = set(), set(), set(), set()
    proofs, tests = defaultdict(list), defaultdict(list)
    make = Path("Makefile").read_text()
    for path, tags in TESTS.items():
        src = f"checks/{path}.py"
        assert src in make, src
        for tag in tags.split():
            tests[tag].append(link("check", "../../" + src))
    assert set(Path("checks").rglob("*.py")) == {Path(f"checks/{k}.py") for k in TESTS} | {Path("checks/catalog.py")}
    formal = Path("docs/formal.md").read_text()
    section = 0
    for path in files:
        text = path.read_text()
        key = None
        for m in re.finditer(r"\\label\{(.*?)\}|\\begin\{proof\}(\[.*?\])?", text, re.S):
            line = text.count("\n", 0, m.start()) + 1
            loc = f"../../{path}#L{line}"
            if not m[1]:
                targets = re.findall(r"\\ref\{(.*?)\}", m[2]) if m[2] else [key]
                # One proof completes two results across different sections.
                if m[2] and "Proof and completion" in m[2]:
                    targets.append("edit:tree")
                assert targets
                for target in targets:
                    proofs[target].append(link(f"proof {len(proofs[target])+1}", loc))
                continue
            key = m[1]
            assert key not in seen, key
            seen.add(key)
            head = text.splitlines()[line - 1]
            if head.startswith(r"\section{"):
                section += 1
                number = 0
                title = head.split(r"\label")[0][9:-1]
            else:
                number += 1
                labels.add(key)
                if head.startswith(r"\begin{question}"):
                    questions.add(key)
                assert title and section
                tag = re.search(r"\\leanref\{([^}]+)\}\{(\d+)\}\{([^}]+)\}", head)
                lean = ""
                if tag:
                    mod, row, caption = tag.groups()
                    src = Path(f"MathematicalInvention/{mod}.lean")
                    used.add(src)
                    code = src.read_text()
                    dest = f"{src}#L{row}"
                    back = f"{path}#L{line}"
                    decl = next(s.split(" · ")[-1] for s in code.splitlines()
                                if back + " · " + key + " · " in s)
                    assert code.splitlines()[int(row)-1].startswith("theorem " + decl.split(".")[-1]), dest
                    assert any(f"{section}.{number} {caption}]" in s and back in s
                               and decl in s and dest in s for s in formal.splitlines()), key
                    lean = link(decl, "../../" + dest)
                tables[path.parts[1]].append((str(path.parent), section, title, number, key, loc, lean))
    assert used == modules(write)
    assert set(proofs) == labels - questions and tests.keys() <= labels, (set(proofs) ^ (labels - questions), tests.keys()-labels)
    folder = Path("docs/subjects")
    for subject, entries in tables.items():
        rows = [f"# {subject.capitalize()}", "", "[Subject map](../../README.md) · "
                "[Lean scope](../formal.md) · [Reading guide](../guide.md)", "",
                "Numbers open statements. Proofs may be shared or split across files. "
                "Checks cover finite cases.", ""]
        previous = None
        for directory, sec, title, i, key, loc, lean in sorted(entries, key=lambda t: (t[0], t[1], t[3])):
            if (directory, sec) != previous:
                rows.extend([f"## {sec} · {title}", "", link(directory, "../../" + directory), "",
                             "| Entry | Label | Argument | Lean | Finite test |",
                             "| --- | --- | --- | --- | --- |"])
                previous = directory, sec
            answers = " · ".join(proofs[key]) or "open"
            rows.append(f"| {link(str(sec)+'.'+str(i), loc)} | {key} | {answers} | {lean} | {' · '.join(tests[key])} |")
        update(folder / f"{subject}.md", [s for row in rows for s in (["", row] if row.startswith("## ") else [row])], write)
    assert {p.stem for p in folder.glob("*.md")} == tables.keys()
    index = Path("README.md").read_text()
    assert all(f"(docs/subjects/{name}.md)" in index for name in tables)
    for path in [Path("README.md"), *Path("docs").rglob("*.md")]:
        for raw in re.findall(r"\]\(([^)]+)\)", path.read_text()):
            if raw.startswith("https://"):
                continue
            rel, _, row = raw.partition("#L")
            target = path.parent / rel
            assert target.exists(), (path, raw)
            if row:
                assert 0 < int(row) <= len(target.read_text().splitlines()), raw
    print(f"Checked {section} sections, {len(labels)} entries and {len(used)} Lean modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    catalog(parser.parse_args().write)
