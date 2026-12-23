LAKE ?= $(or $(wildcard .lake/toolchains/$(shell cut -d: -f2 lean-toolchain)/bin/lake),lake)

.PHONY: check check-cubes lean pdf proofs

check: lean pdf proofs check-cubes check-cubic check-transition check-circuits
check: check-rings

.PHONY: check-transition
check-transition:
	python3 checks/routing/circulation/changes_of_norm.py tex/routing/circulation/changes-of-norm.tex

check-cubes:
	python3 checks/probability/percolation/hypercube_connectivity.py tex/probability/percolation/hypercube-connectivity.tex

lean:
	$(LAKE) build

pdf: document = Collected-Results
proofs: document = Selected-Proofs
pdf proofs:
	mkdir -p build
	SOURCE_DATE_EPOCH=1704067200 FORCE_SOURCE_DATE=1 latexmk -norc -pdf \
		-halt-on-error -interaction=nonstopmode -outdir=build tex/$(document).tex
	! grep -E 'Overfull|undefined|multiply defined|Missing character' build/$(document).log

.PHONY: check-cubic
check-cubic:
	python3 checks/routing/circulation/cubic_radial_bounds.py tex/routing/circulation/cubic-radial-bounds.tex

.PHONY: check-circuits
check-circuits:
	python3 checks/circuits/stability/legal_examples.py tex/circuits/stability/legal-examples.tex
	python3 checks/circuits/addition/five_colors.py

.PHONY: check-rings
check-rings:
	python3 checks/rings/charge_counts.py

check: check-covers
.PHONY: check-covers
check-covers:
	python3 checks/covers/copying/cover_transitions.py
	python3 -B checks/covers/depth/three_group_capacity.py
	python3 checks/geometry/replacement/exact_replacement.py

check: check-selection
.PHONY: check-selection
check-selection:
	python3 checks/demand/selection/four_values.py
	python3 checks/switches/bypasses/paired_demand.py

check: check-switching
.PHONY: check-switching
check-switching:
	python3 checks/demand/avoidance/conditional_locations.py

.PHONY: catalog check-catalog
catalog:
	python3 checks/catalog.py --write

check: check-catalog
check-catalog:
	python3 checks/catalog.py

.PHONY: check-alternatives check-recovery
check: check-alternatives check-recovery
check-alternatives:
	python3 checks/demand/alternatives/low_excess.py
	python3 checks/demand/voting/three_voters.py

check-recovery:
	python3 checks/reading/recovery/port_orders.py

.PHONY: check-adaptive
check: check-adaptive
check-adaptive:
	python3 checks/demand/prediction/mask_pairs.py
	python3 checks/demand/locality/shared_probes.py
	python3 checks/demand/divisions/adaptive_paths.py

.PHONY: check-reversible
check: check-reversible
check-reversible:
	python3 checks/reversible/slack/common_labels.py
	python3 checks/reversible/cuts/exceptional_blocks.py
	python3 checks/reversible/prices/sixteen_slots.py
	python3 checks/reversible/transfer/latin_prices.py
	python3 checks/reversible/transfer/group_actions.py
