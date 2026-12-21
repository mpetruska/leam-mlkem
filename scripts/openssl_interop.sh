#!/usr/bin/env bash
# Cross-check the Lean implementations against OpenSSL (version 3.5 or later).
#
# ML-KEM, for each parameter set and several random seeds:
#   1. OpenSSL and Lean derive a key pair from the same 64-byte seed d ‖ z;
#      the encapsulation and decapsulation keys must be identical.
#   2. OpenSSL encapsulates; Lean must decapsulate to the same shared secret.
#   3. Lean encapsulates; OpenSSL must decapsulate to the same shared secret.
#   4. A tampered ciphertext must give the same implicit-rejection key in both.
#
# ECDH, for X25519, P-256 and P-384: OpenSSL generates two key pairs; Lean must
# derive the same public key from the private key, and the same shared secret.
#
# The TLS hybrid groups of RFC 10024 (X25519MLKEM768, SecP256r1MLKEM768,
# SecP384r1MLKEM1024): OpenSSL's command line cannot export hybrid keys, so its
# ML-KEM and ECDH play one side of the exchange, put together as RFC 10024 says,
# and Lean's hybrid code plays the other side, in both directions:
#   5. Lean client, OpenSSL server: Lean decapsulates the server's share.
#   6. OpenSSL client, Lean server: OpenSSL recovers Lean's shared secret.
#
# Usage: scripts/openssl_interop.sh [rounds-per-scheme]   (default 3)
set -euo pipefail

cd "$(dirname "$0")/.."
ROUNDS="${1:-3}"

if ! openssl list -kem-algorithms 2>/dev/null | grep -q 'ML-KEM-768'; then
  echo "error: this OpenSSL ($(openssl version)) has no ML-KEM support; version 3.5+ is needed" >&2
  exit 2
fi

lake build mlkem >/dev/null
MLKEM=.lake/build/bin/mlkem

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# Binary file -> hex on stdout, and hex on stdin -> binary file.
tohex()   { od -An -v -tx1 "$1" | tr -d ' \n'; }
fromhex() { perl -e 'local $/; $_ = <STDIN>; s/\s+//g; print pack("H*", $_)' > "$1"; }

# Extract a labelled hex block (e.g. "ek:") from `openssl pkey -text` output.
section() { awk -v L="$1:" '$0 == L { f = 1; next } /^[^ ]/ { f = 0 } f { gsub(/[ :]/, ""); printf "%s", $0 }'; }

# Pick the value of a "name hex" line from the output of the mlkem tool.
field() { awk -v L="$1" '$1 == L { print $2 }'; }

# The DER prefix of a SubjectPublicKeyInfo for raw public keys of some type and
# length, taken from OpenSSL's encoding of a throwaway key of that type (a PEM
# private key on stdin): prefix_of <raw length>.
prefix_of() {
  local der
  der="$(openssl pkey -pubout -outform DER | od -An -v -tx1 | tr -d ' \n')"
  echo "${der:0:$(( ${#der} - 2 * $1 ))}"
}

# Write a raw public key (hex) as a DER SubjectPublicKeyInfo file: pubkey <prefix> <hex> <file>.
pubkey() { fromhex "$3" <<<"$1$2"; }

failures=0
check() {
  if [ "$2" = "$3" ] && [ -n "$2" ]; then
    echo "  ok    $1"
  else
    echo "  FAIL  $1"
    failures=$((failures + 1))
  fi
}

echo "Using $(openssl version)"
for ps in 512 768 1024; do
  for round in $(seq 1 "$ROUNDS"); do
    echo "ML-KEM-$ps, round $round"
    seed="$(openssl rand -hex 64)"

    # 1. Key generation from the same seed.
    openssl genpkey -algorithm "ML-KEM-$ps" -pkeyopt "hexseed:$seed" -out "$WORK/key.pem"
    openssl pkey -in "$WORK/key.pem" -pubout -out "$WORK/pub.pem"
    text="$(openssl pkey -in "$WORK/key.pem" -text -noout)"
    lean="$("$MLKEM" keygen "$ps" "$seed")"
    ek="$(field ek <<<"$lean")"
    dk="$(field dk <<<"$lean")"
    check "keygen(seed): ek identical" "$ek" "$(section ek <<<"$text")"
    check "keygen(seed): dk identical" "$dk" "$(section dk <<<"$text")"

    # 2. OpenSSL encapsulates, Lean decapsulates.
    openssl pkeyutl -encap -inkey "$WORK/pub.pem" -pubin -out "$WORK/ct.bin" -secret "$WORK/ss.bin"
    K="$("$MLKEM" decaps "$ps" "$dk" "$(tohex "$WORK/ct.bin")" | field K)"
    check "OpenSSL encaps -> Lean decaps" "$K" "$(tohex "$WORK/ss.bin")"

    # 3. Lean encapsulates, OpenSSL decapsulates.
    out="$("$MLKEM" encaps "$ps" "$ek")"
    field c <<<"$out" | fromhex "$WORK/ct2.bin"
    openssl pkeyutl -decap -inkey "$WORK/key.pem" -in "$WORK/ct2.bin" -secret "$WORK/ss2.bin"
    check "Lean encaps -> OpenSSL decaps" "$(field K <<<"$out")" "$(tohex "$WORK/ss2.bin")"

    # 4. Implicit rejection: flip the low bit of the first ciphertext byte.
    bad="$(tohex "$WORK/ct.bin" | perl -pe 's/^(..)/sprintf("%02x", hex($1) ^ 1)/e')"
    fromhex "$WORK/bad.bin" <<<"$bad"
    openssl pkeyutl -decap -inkey "$WORK/key.pem" -in "$WORK/bad.bin" -secret "$WORK/ss3.bin"
    K="$("$MLKEM" decaps "$ps" "$dk" "$bad" | field K)"
    check "tampered ciphertext: same rejection key" "$K" "$(tohex "$WORK/ss3.bin")"
    if [ "$K" = "$(tohex "$WORK/ss.bin")" ]; then
      echo "  FAIL  tampered ciphertext still gave the real shared secret"
      failures=$((failures + 1))
    fi
  done
done

# For each curve (as `mlkem ecdh` names it): a fresh OpenSSL key pair in a PEM file,
# and the length in bytes of a raw public key.
genkey() {
  case "$1" in
    X25519) openssl genpkey -algorithm X25519 -out "$2" ;;
    P-256)  openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out "$2" ;;
    P-384)  openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-384 -out "$2" ;;
  esac
}
publen() { case "$1" in X25519) echo 32 ;; P-256) echo 65 ;; P-384) echo 97 ;; esac; }
ec_prefix() { genkey "$1" /dev/stdout | prefix_of "$(publen "$1")"; }

for curve in X25519 P-256 P-384; do
  for round in $(seq 1 "$ROUNDS"); do
    echo "ECDH $curve, round $round"
    genkey "$curve" "$WORK/a.pem"
    genkey "$curve" "$WORK/b.pem"
    openssl pkey -in "$WORK/b.pem" -pubout -out "$WORK/b_pub.pem"
    a_text="$(openssl pkey -in "$WORK/a.pem" -text -noout)"
    b_text="$(openssl pkey -in "$WORK/b.pem" -text -noout)"
    out="$("$MLKEM" ecdh "$curve" "$(section priv <<<"$a_text")" "$(section pub <<<"$b_text")")"
    check "public key from the private key" "$(field pk <<<"$out")" "$(section pub <<<"$a_text")"
    openssl pkeyutl -derive -inkey "$WORK/a.pem" -peerkey "$WORK/b_pub.pem" -out "$WORK/ss.bin"
    check "shared secret" "$(field ss <<<"$out")" "$(tohex "$WORK/ss.bin")"
  done
done

# Group name, its ML-KEM parameter set, its curve, and whether ML-KEM comes first.
for spec in "X25519MLKEM768 768 X25519 yes" "SecP256r1MLKEM768 768 P-256 no" \
            "SecP384r1MLKEM1024 1024 P-384 no"; do
  read -r group ps curve kem_first <<<"$spec"
  eklen=$(( 2 * $( [ "$ps" = 768 ] && echo 1184 || echo 1568 ) ))   # in hex digits
  ctlen=$(( 2 * $( [ "$ps" = 768 ] && echo 1088 || echo 1568 ) ))
  kem_prefix="$(openssl genpkey -algorithm "ML-KEM-$ps" | prefix_of $(( eklen / 2 )))"
  ec_prefix="$(ec_prefix "$curve")"
  # join <kem part> <ecdh part>, and split <hex> <kem length> -> "kem ecdh", in the group's order.
  join()  { if [ "$kem_first" = yes ]; then echo "$1$2"; else echo "$2$1"; fi; }
  split() { if [ "$kem_first" = yes ]; then echo "${1:0:$2} ${1:$2}"; else echo "${1:${#1}-$2} ${1:0:${#1}-$2}"; fi; }
  for round in $(seq 1 "$ROUNDS"); do
    echo "$group, round $round"

    # 5. Lean client, OpenSSL server.
    lean="$("$MLKEM" keygen "$group")"
    read -r ek_kem ek_ec <<<"$(split "$(field ek <<<"$lean")" "$eklen")"
    pubkey "$kem_prefix" "$ek_kem" "$WORK/kem_pub.der"
    openssl pkeyutl -encap -inkey "$WORK/kem_pub.der" -keyform DER -pubin -out "$WORK/ct.bin" -secret "$WORK/ss_kem.bin"
    genkey "$curve" "$WORK/eph.pem"
    pubkey "$ec_prefix" "$ek_ec" "$WORK/client_ec.der"
    openssl pkeyutl -derive -inkey "$WORK/eph.pem" -peerkey "$WORK/client_ec.der" -peerform DER -out "$WORK/ss_ec.bin"
    eph_pub="$(openssl pkey -in "$WORK/eph.pem" -text -noout | section pub)"
    server_share="$(join "$(tohex "$WORK/ct.bin")" "$eph_pub")"
    K="$("$MLKEM" decaps "$group" "$(field dk <<<"$lean")" "$server_share" | field K)"
    check "Lean client, OpenSSL server: same shared secret" "$K" \
      "$(join "$(tohex "$WORK/ss_kem.bin")" "$(tohex "$WORK/ss_ec.bin")")"

    # 6. OpenSSL client, Lean server.
    openssl genpkey -algorithm "ML-KEM-$ps" -out "$WORK/kem.pem"
    genkey "$curve" "$WORK/client.pem"
    client_share="$(join "$(openssl pkey -in "$WORK/kem.pem" -text -noout | section ek)" \
                         "$(openssl pkey -in "$WORK/client.pem" -text -noout | section pub)")"
    out="$("$MLKEM" encaps "$group" "$client_share")"
    read -r ct_kem server_ec <<<"$(split "$(field c <<<"$out")" "$ctlen")"
    fromhex "$WORK/ct2.bin" <<<"$ct_kem"
    openssl pkeyutl -decap -inkey "$WORK/kem.pem" -in "$WORK/ct2.bin" -secret "$WORK/ss_kem2.bin"
    pubkey "$ec_prefix" "$server_ec" "$WORK/server_ec.der"
    openssl pkeyutl -derive -inkey "$WORK/client.pem" -peerkey "$WORK/server_ec.der" -peerform DER -out "$WORK/ss_ec2.bin"
    check "OpenSSL client, Lean server: same shared secret" "$(field K <<<"$out")" \
      "$(join "$(tohex "$WORK/ss_kem2.bin")" "$(tohex "$WORK/ss_ec2.bin")")"
  done
done

if [ "$failures" -eq 0 ]; then
  echo "All interoperability checks passed."
else
  echo "$failures interoperability check(s) FAILED."
  exit 1
fi
