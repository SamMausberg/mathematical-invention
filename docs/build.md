# Building and extending the books

## Build

Install Elan, GNU Make, Python 3.10 or later and TeX Live with latexmk, pdfLaTeX, Latin Modern,
AMS packages, geometry, hyperref and microtype. Run `make check` in a
fresh checkout. Elan selects Lean 4.33.1. Lean and Python use only their standard libraries.

- `make pdf` builds [the statements](../tex/Collected-Results.tex) as `build/Collected-Results.pdf`.
- `make proofs` builds [the expanded edition](../tex/Selected-Proofs.tex) as `build/Selected-Proofs.pdf`.
- `make lean` checks the [library](../MathematicalInvention.lean). Set `LAKE` to override
  the local installation under `.lake/toolchains/v4.33.1/bin` or Lake on the search path.
- `make check-cubes` runs the [exact certificate check](../checks/probability/percolation/hypercube_connectivity.py) on
  the table printed in [the proof of 44.3](../tex/probability/percolation/hypercube-connectivity.tex).
- `make check-cubic` verifies the [cubic estimates](../checks/routing/circulation/cubic_radial_bounds.py) using the
  coefficients in [the radial and nonradial bounds](../tex/routing/circulation/cubic-radial-bounds.tex).
- `make check-transition` checks the [diagonal weights and moments](../checks/routing/circulation/changes_of_norm.py)
  in [the circulation calculation](../tex/routing/circulation/changes-of-norm.tex).
- `make check-circuits` verifies the [five-input minimum](../checks/circuits/stability/legal_examples.py)
  and the [nineteen-position tree](../checks/circuits/addition/five_colors.py).
- `make check-rings` compares [charges and forests](../checks/rings/charge_counts.py) and verifies the
  second-deck tests on small sets.
- `make check-covers` verifies the [small record systems](../checks/covers/copying/cover_transitions.py) and
  the crossed permutation count.

Both editions use [one preamble](../tex/preamble.tex) and the section order in
[Collected-Results.tex](../tex/Collected-Results.tex). The files are grouped by subject.

- `make check-selection` checks small [plane](../checks/demand/selection/four_values.py)
  and [bypass](../checks/switches/bypasses/paired_demand.py) cases.
- `make check-switching` tests [two conditional tables](../checks/demand/avoidance/conditional_locations.py).
- `make check-alternatives` enumerates [low excess on four bits](../checks/demand/alternatives/low_excess.py)
  and [three-voter covers](../checks/demand/voting/three_voters.py).
- `make check-recovery` computes [minimum port widths](../checks/reading/recovery/port_orders.py).
- `make check-adaptive` tests [predictions](../checks/demand/prediction/mask_pairs.py),
  [shared probes](../checks/demand/locality/shared_probes.py) and [adaptive divisions](../checks/demand/divisions/adaptive_paths.py).
- `make check-reversible` covers [blocks](../checks/reversible/cuts/exceptional_blocks.py),
  [group actions](../checks/reversible/transfer/group_actions.py), [four-slot transfers](../checks/reversible/transfer/latin_prices.py),
  [common labels](../checks/reversible/slack/common_labels.py) and the [sixteen-slot certificate](../checks/reversible/prices/sixteen_slots.py).
- `make check-catalog` checks source coverage, imports, proof starts and local links.

## Standalone paper

[Optimal records](../papers/optimal-records/README.md) builds separately from the
books. Its [finished PDF](../papers/optimal-records/paper.pdf) is the sole
exception to the rule on generated PDFs. Rebuild in a temporary directory
and replace this file only when updating the paper.

## Adding a result

1. Choose the subject by the question being answered. Use a subtopic when
   it separates distinct questions within that subject. Mirror the path
   across TeX, Lean and checks. For instance, a routing calculation belongs
   in [circulation](../tex/routing/circulation) beside its
   [formal estimates](../MathematicalInvention/Routing/Circulation) and
   [numerical tests](../checks/routing/circulation).
2. Name the mathematical object or operation. Use lowercase with hyphens
   in TeX, PascalCase for Lean and lowercase with underscores in Python.
   Keep a label such as `cubic:radial` stable across moves. Put section and
   statement labels on their opening lines. Append new sections to the
   book order to preserve numbering. Keep proofs in the same sources.
   The default proof follows its statement. Name shared proof targets
   explicitly with TeX references in the proof heading.
3. Import a new module in the top-level Lean library. Keep the declaration
   name stable. Use the existing two-way convention in
   [the radial estimates](../tex/routing/circulation/cubic-radial-bounds.tex)
   and [the corresponding module](../MathematicalInvention/Routing/Circulation/RadialVariation.lean).
   Add the declaration link and its precise limits in [formal.md](formal.md).
4. Register any finite test in the Makefile and the TESTS map in
   [the catalog checker](../checks/catalog.py). For a new subject add
   its relative link to the [subject map](../README.md).
5. Run `make catalog` to regenerate the module and subject tables.
   Run `make check`, inspect the affected pages and commit the updated
   tables with the sources. Generated book PDFs stay outside version control.
