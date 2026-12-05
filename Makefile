ISABELLE ?= isabelle
SESSION  := AES
LOGIC    := CryptHOL
THEORIES := $(wildcard AES*.thy)
PDF      := output/document.pdf
OUTLINE  := output/outline.pdf
VARIANTS := -o "document_variants=document:outline=/proof,/ML"
DOCOPTS  := -o document=pdf -o document_output=output $(VARIANTS)

.PHONY: pdf regression jedit clean

pdf:
	$(ISABELLE) build -d . -v $(DOCOPTS) $(SESSION)
	test -f $(PDF) -a -f $(OUTLINE) || $(ISABELLE) document -d . -O output $(VARIANTS) $(SESSION)

regression:
	$(ISABELLE) build -d . -c -v $(SESSION)

jedit:
	$(ISABELLE) jedit -d . -l $(LOGIC) $(THEORIES)

clean:
	rm -rf output
