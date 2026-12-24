.PHONY: all check lean
all:
	set -e; cd paper; out=$$(mktemp -d); \
	for pass in 1 2 3; do \
	  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory="$$out" main.tex > "$$out/pass.log" || { tail -50 "$$out/pass.log"; exit 1; }; \
	done; \
	cp "$$out/main.pdf" main.pdf; \
	echo "Build log: $$out/main.log"; \
	grep -E "Warning|Overfull|Underfull|Output written" "$$out/main.log" || true
check:
	shasum -a 256 -c MANIFEST.sha256
lean:
	@mkdir -p build
	cd lean && lake exe cache get && bash scripts/build.sh GaussEq
	cd lean && lake env lean GaussEqAudit.lean | grep . > ../build/lean-axioms.txt
	cmp build/lean-axioms.txt evidence/lean-axioms.txt && echo "MATCH: Lean axiom report equals evidence/lean-axioms.txt"
