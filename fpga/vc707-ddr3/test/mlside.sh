set -e
# the head of the loader (its externals and its UART), then ddr3.ml, then a call
N=$1; D=$2
{ sed -n '/^external ( = )/,/^external io_write/p' $N; echo 'let uart = 0x1005'; sed -n '/^let uart_putc c/,/^  io_write uart (48/p' $N; cat $D; echo 'external fin : unit -> unit = "vm_done"  let () = ddr3_init (); fin ()'; } > cal_ml.ml
ocamlfind ocamlc -version >/dev/null 2>&1 || true
ocamlc -version; g++ -O2 -fPIC -DOCAML -I$(ocamlc -where) -c side.cpp -o side_ml.o
{ ocamlrun -p; printf 'vm_io_read\nvm_io_write\nvm_done\n'; } > prims
ocamlc -nopervasives -use-prims prims cal_ml.ml -o cal_ml.bc 2>&1 | head -20
ocamlc -custom -nopervasives cal_ml.ml side_ml.o -cclib -lstdc++ -o cal_ml
