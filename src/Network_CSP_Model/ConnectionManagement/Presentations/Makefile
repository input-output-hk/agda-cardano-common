.DEFAULT_GOAL := pdf
.DELETE_ON_ERROR:

PRESENTATION_DIR := $(dir $(abspath $(lastword $(MAKEFILE_LIST))))
LIBRARY_ROOT := $(abspath $(PRESENTATION_DIR)/../..)
SOURCE ?= $(PRESENTATION_DIR)progress.tex
STEM := $(basename $(notdir $(SOURCE)))
BUILD_DIR ?= /tmp/cardano-network-csp-presentations/$(STEM)
OUTPUT_DIR ?= $(LIBRARY_ROOT)/output/pdf
PDF := $(OUTPUT_DIR)/connection-management-$(STEM).pdf
LATEXMK ?= latexmk
PDFINFO ?= pdfinfo

.PHONY: all pdf check clean help
all: pdf
pdf: $(PDF)

$(PDF): $(SOURCE) $(PRESENTATION_DIR)Makefile
	mkdir -p "$(BUILD_DIR)" "$(OUTPUT_DIR)"
	$(LATEXMK) -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir="$(BUILD_DIR)" "$(abspath $(SOURCE))"
	cp "$(BUILD_DIR)/$(STEM).pdf" "$@"

check: pdf
	$(PDFINFO) "$(PDF)"
	@grep -En '(^!|Overfull|Underfull|LaTeX Warning|Package .* Warning)' "$(BUILD_DIR)/$(STEM).log"; status=$$?; \
	if [ $$status -eq 0 ]; then \
		printf '%s\n' 'LaTeX diagnostics found; inspect the build log.'; \
		exit 1; \
	elif [ $$status -ne 1 ]; then \
		printf '%s\n' 'Build log $(BUILD_DIR)/$(STEM).log is not readable; rebuild with make -B check.' >&2; \
		exit 1; \
	fi

# Keep the delivered PDF and remove only LaTeX auxiliary files.
clean:
	$(LATEXMK) -c -outdir="$(BUILD_DIR)" "$(abspath $(SOURCE))"

help:
	@printf '%s\n' \
	  'make pdf    Build the current deck into output/pdf/.' \
	  'make check  Build and inspect PDF metadata and LaTeX diagnostics.' \
	  'make clean  Remove auxiliary files; keep the delivered PDF.' \
	  'Override SOURCE, BUILD_DIR, OUTPUT_DIR or LATEXMK as needed.'
