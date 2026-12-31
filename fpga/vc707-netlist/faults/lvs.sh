# lvs.sh fasm outdir
DB=/tmp/xbt/.deps/prjxray-db; L=/tmp/xbt/fasm2netlist/build; mkdir -p $2; cd /tmp/mut
$L/tileverilog --fasm $1 --db $DB/virtex7 --device xc7vx485t --xdc /tmp/f12/fpga/vc707-svs/vc707_flat.xdc --part xc7vx485tffg1761-2 --out $2/fabric.v --model-out $2/tm.v > $2/ext.log 2>&1 || { echo EXTRACT-FAIL; tail -2 $2/ext.log; exit 3; }
$L/lvs_equiv --gold mini.json --gold-top mini --gate $2/fabric.v --gate-top fabric --placement mini_pl.json --gold-json mini.json --db $DB/virtex7 --device xc7vx485t --quiet --jobs 1 > $2/lvs.log 2>&1; echo "rc $? $(grep -E 'proved,' $2/lvs.log)"
