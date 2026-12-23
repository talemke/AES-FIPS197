ISABELLE ?= isabelle
SESSION  := AES
LOGIC    := CryptHOL
THEORIES := $(wildcard $(SESSION)/*.thy)
VARIANTS := -o "document_variants=document:outline=/proof,/ML"

.PHONY: pdf regression jedit clean

# The build produces no document. The second command always writes output/document.pdf and
# output/outline.pdf from the build database, also if the session was up to date.
pdf:
	$(ISABELLE) build -d . -v $(SESSION)
	$(ISABELLE) document -d . -O output $(VARIANTS) $(SESSION)

regression:
	$(ISABELLE) build -d . -c -v $(SESSION)

jedit:
	$(ISABELLE) jedit -d . -l $(LOGIC) $(THEORIES)

clean:
	rm -rf output
