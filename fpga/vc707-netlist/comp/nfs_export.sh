#!/bin/bash
# nfs_export.sh <comp.ml> : run with sudo on the machine that is to be the board's file server.
# Makes the export of docs/NFS_README.md (NFS version 3 over UDP, read and write, for 192.168.1.0/24), puts comp.ml in it, and says what to type at the board.
# Linux: /srv/nfs/vc707.  macOS: /Users/Shared/vc707, as / is read-only there.  Files already in the directory are kept; comp.ml is replaced.
set -euo pipefail
SRC=${1:?usage: sudo bash nfs_export.sh comp.ml}; [ -f "$SRC" ] || { echo "no such file: $SRC"; exit 1; }
[ "$(id -u)" = 0 ] || { echo "run this with sudo"; exit 1; }
keep() { if [ -f "$1" ] && [ ! -f "$1.before-vc707" ]; then cp -p "$1" "$1.before-vc707"; fi; }
if [ "$(uname)" = Darwin ]; then
  D=/Users/Shared/vc707; mkdir -p "$D"; touch /etc/exports; keep /etc/exports
  grep -q "^$D " /etc/exports || echo "$D -maproot=root -network 192.168.1.0 -mask 255.255.255.0" >> /etc/exports
  nfsd checkexports; nfsd enable || true; nfsd start 2>/dev/null || true; nfsd update || true
  IP=$(ifconfig | awk '/inet 192\.168\.1\./ {print $2; exit}'); SERVER="$IP:$D"; SUM="shasum -a 256"
else
  D=/srv/nfs/vc707; mkdir -p "$D"
  if ! command -v exportfs > /dev/null; then
    if command -v apt-get > /dev/null; then apt-get install -y nfs-kernel-server; elif command -v dnf > /dev/null; then dnf install -y nfs-utils; else echo "install the NFS server package, then run this again"; exit 1; fi
  fi
  if ! grep -qsE "^$D[[:space:]]" /etc/exports /etc/exports.d/*.exports; then
    mkdir -p /etc/exports.d; echo "$D 192.168.1.0/24(rw,sync,no_subtree_check,no_root_squash)" > /etc/exports.d/vc707.exports
  fi
  command -v nfsconf > /dev/null || { echo "no nfsconf here: put udp=y and vers3=y under [nfsd] in /etc/nfs.conf, then run this again"; grep -qsE '^[[:space:]]*udp[[:space:]]*=[[:space:]]*(y|1)' /etc/nfs.conf || exit 1; }
  if command -v nfsconf > /dev/null; then keep /etc/nfs.conf; nfsconf --set nfsd udp y; nfsconf --set nfsd vers3 y; fi
  systemctl enable nfs-server; systemctl restart nfs-server; exportfs -ra
  IP=$(ip -4 -o addr | awk '{split($4, a, "/")} a[1] ~ /^192\.168\.1\./ {print a[1]; exit}'); SERVER=$IP; SUM=sha256sum
  if command -v ufw > /dev/null && ufw status | grep -q '^Status: active'; then echo "NOTE: the ufw firewall is on.  If the board gets no answer: sudo ufw allow from 192.168.1.0/24"; fi
  if command -v firewall-cmd > /dev/null && firewall-cmd --state > /dev/null 2>&1; then echo "NOTE: firewalld is on.  If the board gets no answer, let nfs3, mountd and rpc-bind through."; fi
fi
cp "$SRC" "$D/comp.ml"; chmod 644 "$D/comp.ml"; sleep 1
R=$(rpcinfo -p localhost); ok=1
for s in "100003 3" "100005 3"; do echo "$R" | awk -v p="${s% *}" -v v="${s#* }" '$1 == p && $2 == v && $3 == "udp" {f = 1} END {exit !f}' || { echo "PROBLEM: program $s is not served over UDP, and the board has nothing else"; ok=0; }; done
[ -n "$IP" ] || { echo "PROBLEM: this machine has no address on 192.168.1.x"; ok=0; }
$SUM "$D/comp.ml"; [ $ok = 1 ] || exit 1
cat <<T

Ready.  At the board's prompt:

    nfs_server "$SERVER" "/nfs"
    #image /nfs/stage2.img /nfs/comp.ml

and afterwards here:   $SUM $D/stage2.img
It should be           e6586be0bd44041e237f38cfd784c97b63696f9449ecd5b84dcb97257d74aab4
T
