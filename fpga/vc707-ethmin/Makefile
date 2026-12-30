# Saved VC707 comp.ml dual-rail flow.
#
# The comp-ethmin sources, synthgui projects, and MMCM patch script are the
# saved temporary workspace under BASE.  The large-ROM generator is the
# repo-local tools/make_comp_ethmin.py.  Override path variables as a set when
# reproducing the flow elsewhere; the project JSON files also contain absolute
# paths.  No target programs the board.
#
# Typical use:
#   make comp-image       # OCaml 4.14.2 comp.ml -> hex images and comp.vm.img
#   make comp-rom         # images + netboot ROM -> 131072-word comp code RAM
#   make synth            # dual-rail Verilator synthesis
#   make pnr              # electrostatic place-and-route
#   make bit              # unpatched 50 MHz BIT
#   make mmcm30           # patch only the existing routed MMCM FASM
#   make bit-mmcm30       # BIT from the patched FASM, without re-P&R
#   make all              # complete saved flow, including both BITs

SHELL := /bin/bash
.NOTPARALLEL:

HERE := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
REPO := $(abspath $(HERE)/../..)
BASE ?= /Volumes/X10Pro/bytecode-dual-rail-work
WORK ?= $(BASE)/comp-ethmin
BUILD ?= $(WORK)/work
WORK_MMCM30 ?= $(WORK)/work-mmcm30
SRC ?= $(WORK)/src
IMG ?= $(BASE)/comp-image
RAW ?= $(BASE)/comp-raw
GEN ?= $(BASE)/progimage-gen
LOADER ?= $(BASE)/loader-image
NETBOOT_GEN ?= $(BASE)/netboot-gen
VM_IMG ?= $(BASE)/comp.vm.img
COMP_ML ?= $(REPO)/io/comp.ml
TOP ?= vc707_ethmin_vm
PROJECT ?= $(WORK)/project.json
PROJECT_MMCM30 ?= $(WORK)/project-mmcm30.json
FASM ?= $(BUILD)/$(TOP).fasm
FASM_MMCM30 ?= $(WORK_MMCM30)/$(TOP).fasm
COMP_ETHMIN_SCRIPT ?= $(REPO)/tools/make_comp_ethmin.py
PATCH_MMCM ?= $(WORK)/patch_mmcm.py
SYNTHGUI ?= /Users/jonathan/synthgui-macos/build/synthgui
OCAMLC ?= $(HOME)/.opam/4.14.2/bin/ocamlc
OCAMLRUN ?= $(dir $(OCAMLC))ocamlrun
PYTHON ?= python3
GNU_REALPATH_DIR ?= /tmp/bytecode-gnu-bin

.PHONY: all comp-image loader-image comp-rom synth pnr bit mmcm30 bit-mmcm30 help

all: comp-rom synth pnr bit mmcm30 bit-mmcm30

# Compile with the VM's primitive list, extract CODE and DATA, and pack the
# OCVM image.  This deliberately does not call the stock ROM generator here:
# comp.ml is larger than its 32768-word single-RAMB36 limit.
comp-image:
	@set -e; \
	mkdir -p "$(RAW)" "$(IMG)" "$(GEN)"; \
	cp "$(COMP_ML)" "$(RAW)/comp.ml"; \
	{ "$(OCAMLRUN)" -p; printf 'vm_io_read\nvm_io_write\n'; } > "$(RAW)/vm.prims"; \
	(cd "$(RAW)" && "$(OCAMLC)" -nopervasives -use-prims vm.prims comp.ml -o comp); \
	$(PYTHON) "$(REPO)/tools/check_prims.py" "$(RAW)/comp" "$(REPO)/ocaml4142_vm_rtl.sv"; \
	$(PYTHON) "$(REPO)/tools/bc2hex.py" "$(RAW)/comp" "$(IMG)/program.hex"; \
	if [ ! -x "$(GEN)/bc2image" ] || [ "$(REPO)/tools/bc2image.ml" -nt "$(GEN)/bc2image" ]; then \
		(cd "$(GEN)" && "$(OCAMLC)" -o bc2image "$(REPO)/tools/bc2image.ml"); \
	fi; \
	"$(GEN)/bc2image" "$(RAW)/comp" "$(IMG)"; \
	PATH="$(dir $(OCAMLC)):$$PATH" $(PYTHON) "$(REPO)/tools/mkvmimage.py" "$(IMG)" "$(VM_IMG)"

# netboot is below the stock ROM limit, so the normal progimage flow is usable.
loader-image:
	@mkdir -p "$(LOADER)" "$(NETBOOT_GEN)"
	@PATH="$(GNU_REALPATH_DIR):$$PATH" GEN="$(NETBOOT_GEN)" OCAMLC="$(OCAMLC)" OCAMLRUN="$(OCAMLRUN)" \
		"$(REPO)/tools/progimage.sh" "$(REPO)/io/netboot.ml" "$(LOADER)"

# Generate the four 32K x1 code-RAM blocks (131072 words total), the comp data
# ROM, and the netboot fallback ROMs.  The helper checks the code-RAM capacity
# and records the resulting geometry and image hashes.
comp-rom: comp-image loader-image
	$(PYTHON) "$(COMP_ETHMIN_SCRIPT)" --image "$(IMG)" --loader "$(LOADER)" --src "$(SRC)" --repo "$(REPO)"

synth: comp-rom
	@mkdir -p "$(BUILD)"
	QT_QPA_PLATFORM=offscreen "$(SYNTHGUI)" --project "$(PROJECT)" --run synth --screenshot "$(BUILD)/synth.png" --view chip

pnr: synth
	@mkdir -p "$(BUILD)"
	QT_QPA_PLATFORM=offscreen "$(SYNTHGUI)" --project "$(PROJECT)" --run pnr --screenshot "$(BUILD)/pnr.png" --view chip

bit: pnr
	@mkdir -p "$(BUILD)"
	QT_QPA_PLATFORM=offscreen "$(SYNTHGUI)" --project "$(PROJECT)" --run bit --screenshot "$(BUILD)/bit.png" --view chip

# Deliberately independent of pnr: this is the MMCM-only patch flow.  The
# script verifies that exactly the two expected fields were changed.  CLK_HZ
# remains 50000000 in the RTL; use 76800 baud, 8N1 with the patched image.
mmcm30:
	@mkdir -p "$(WORK_MMCM30)"
	$(PYTHON) "$(PATCH_MMCM)" "$(FASM)" "$(FASM_MMCM30)"

bit-mmcm30: mmcm30
	@mkdir -p "$(WORK_MMCM30)"
	QT_QPA_PLATFORM=offscreen "$(SYNTHGUI)" --project "$(PROJECT_MMCM30)" --run bit --screenshot "$(WORK_MMCM30)/bit.png" --view chip

help:
	@printf '%s\n' \
		'make comp-image    compile comp.ml with OCaml 4.14.2 and make images' \
		'make loader-image  make the netboot resident ROM images' \
		'make comp-rom      generate the 131072-word comp code RAM and data ROM' \
		'make synth         run dual-rail Verilator synthesis' \
		'make pnr           run electrostatic place-and-route' \
		'make bit           generate the unpatched 50 MHz BIT' \
		'make mmcm30        patch only the existing routed MMCM FASM' \
		'make bit-mmcm30    generate the patched BIT without re-P&R' \
		'make all           run the complete saved flow'
