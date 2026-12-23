.PHONY: all check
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
