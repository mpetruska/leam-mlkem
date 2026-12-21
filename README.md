# ML-KEM in Lean 4: a textbook implementation of FIPS 203 and its relatives

A readable implementation of **ML-KEM** (the Module-Lattice-Based Key-Encapsulation
Mechanism standardized in [NIST FIPS 203](https://doi.org/10.6028/NIST.FIPS.203)),
written in plain Lean 4 with no dependencies beyond the core library. Around it
are the schemes it is used with or grew out of:

| Scheme | Specified in |
|---|---|
| ML-KEM-512, ML-KEM-768, ML-KEM-1024 | [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203) |
| Kyber512, Kyber768, Kyber1024: the original CRYSTALS-Kyber, as submitted to round 3 of the NIST competition (not compatible with ML-KEM) | [Kyber specification v3.02](https://pq-crystals.org/kyber/data/kyber-specification-round3-20210804.pdf) |
| X25519MLKEM768, SecP256r1MLKEM768, SecP384r1MLKEM1024: the hybrid key exchanges of TLS 1.3 | [RFC 10024](https://www.rfc-editor.org/rfc/rfc10024) |
| X25519Kyber768Draft00, SecP256r1Kyber768Draft00: their obsolete predecessors, built on round-3 Kyber | [draft-tls-westerbaan-xyber768d00](https://datatracker.ietf.org/doc/draft-tls-westerbaan-xyber768d00/), [draft-kwiatkowski-tls-ecdhe-kyber](https://datatracker.ietf.org/doc/draft-kwiatkowski-tls-ecdhe-kyber/) |
| X-Wing: a general-purpose hybrid of ML-KEM-768 and X25519 | [draft-connolly-cfrg-xwing-kem-11](https://datatracker.ietf.org/doc/draft-connolly-cfrg-xwing-kem/11/) |

Everything they need is implemented from scratch too: SHA-3 and SHAKE (FIPS 202),
X25519 (RFC 7748), and elliptic-curve Diffie–Hellman on NIST P-256 and P-384
(SEC 1).

Each algorithm is a Lean function with the same structure as the standard's
pseudocode, and the trailing comments carry its line numbers. Despite the textbook
style, the output is **byte-for-byte identical to the standards**. It is checked
against NIST's ACVP vectors and known-answer files, the test vectors of the RFCs
and drafts, and OpenSSL 3.5.

> **Not for production use.** This code is written for clarity. It is not
> constant-time, does not zeroize secrets, and has not been audited.

## Quick start

Requires [elan](https://github.com/leanprover/elan). The pinned toolchain
(`lean-toolchain`, Lean 4.37.1) is installed automatically.

```sh
lake build                      # library + `mlkem` executable
lake test                       # run the test suite (1071 checks, a few seconds)
lake exe mlkem demo             # key generation, encapsulation, decapsulation with every scheme
scripts/openssl_interop.sh      # optional: cross-check against OpenSSL ≥ 3.5
```

The same tasks are available through `make` (run `make` alone for the full list):

| Command | What it does |
|---|---|
| `make build_mlkem` / `clean_mlkem` | Build (or clean) the library and the `mlkem` executable. |
| `make check_mlkem` | Clean rebuild that also fails if any file under `MLKEM/` is not compiled (i.e. not imported). |
| `make run_demo` | `lake exe mlkem demo` |
| `make build_tests` / `clean_tests` | Build and run the test suite (`lake test`), or clean it. |
| `make check_tests` | Clean rebuild of the test suite that fails if any file under `Tests/` is not compiled. |
| `make gen_acvp_vectors [PER_GROUP=N]` | Regenerate `test/vectors/` from NIST ACVP (default 10 cases per group). |
| `make interop_openssl [ROUNDS=N]` | Run the OpenSSL cross-check (default 3 rounds per scheme). |
| `make build_all` / `clean_all` / `check_all` | All of the above build, clean or check targets. |

Command-line tool:

```
mlkem list                                       # every scheme, with its sizes
mlkem demo
mlkem keygen <scheme> [<seed hex>]
mlkem encaps <scheme> <ek hex> [<randomness hex>]
mlkem decaps <scheme> <dk hex> <c hex>
mlkem ecdh <X25519|P-256|P-384> <private key hex> [<peer public key hex>]
```

`<scheme>` is a name from `mlkem list` (`512`, `768` and `1024` are short for
ML-KEM). Without the optional seed or randomness, fresh randomness is used. For
ML-KEM and Kyber the seed is `d ‖ z` (64 bytes) and the randomness `m` (32 bytes).

As a library:

```lean
import MLKEM
open MLKEM

def roundTrip : IO Unit := do
  let (ek, dk) ← keyGen mlkem768                       -- Algorithm 19
  let (K, c)   ← encaps mlkem768 ek                    -- Algorithm 20 (checks ek first)
  let K'       ← IO.ofExcept (decaps mlkem768 dk c)    -- Algorithm 21 (checks dk and c first)
  IO.println s!"shared secrets match: {K == K'}"

def anyScheme : IO Unit := do
  let s := Scheme.ofGroup Hybrid.x25519MLKEM768        -- or Scheme.find? "X-Wing", ...
  let (ek, dk) ← s.keyGen                              -- ek is the TLS client share
  let (K, c)   ← s.encaps ek                           -- c is the server share
  let K'       ← IO.ofExcept (s.decaps dk c)
  IO.println s!"{s.name}: {K.size}-byte secrets match: {K == K'}"
```

The deterministic `keyGenInternal`, `encapsInternal` and `decapsInternal` (Algorithms 16–18)
take their randomness as explicit arguments, which is what the known-answer tests use.
Every `Scheme` has the same in deterministic form: `keyGenDerand` and `encapsDerand`.

## Where each part of FIPS 203 lives

| FIPS 203 | Lean | File |
|---|---|---|
| §2.4, Table 2: `n`, `q`, parameter sets | `n`, `q`, `mlkem512`, `mlkem768`, `mlkem1024` | `MLKEM/Params.lean` |
| `Z_q` | `Zq` (= `Fin 3329`, modular arithmetic from core) | `MLKEM/Field.lean` |
| §4.1: `PRF_η`, `H`, `J`, `G`, `XOF` | `PRF`, `H`, `J`, `G`, `XOF.init/absorb/squeeze` | `MLKEM/Hash.lean` |
| FIPS 202: Keccak-f[1600], SHA3-256/512, SHAKE128/256 | `keccakF`, `sha3_256`, `sha3_512`, `shake128`, `shake256` | `MLKEM/Keccak.lean` |
| Alg. 3 `BitsToBytes`, Alg. 4 `BytesToBits` | `bitsToBytes`, `bytesToBits` | `MLKEM/Encode.lean` |
| eq. 4.7–4.8 `Compress_d`, `Decompress_d` | `compress`, `decompress` | `MLKEM/Encode.lean` |
| Alg. 5 `ByteEncode_d`, Alg. 6 `ByteDecode_d` | `byteEncode`, `byteDecode` | `MLKEM/Encode.lean` |
| Alg. 7 `SampleNTT`, Alg. 8 `SamplePolyCBD_η` | `sampleNTT`, `samplePolyCBD` | `MLKEM/Sample.lean` |
| `R_q`, `T_q` | `Poly` (= `Vector Zq 256`) | `MLKEM/Poly.lean` |
| Alg. 9 `NTT`, Alg. 10 `NTT⁻¹` | `ntt`, `nttInverse` | `MLKEM/NTT.lean` |
| Alg. 11 `MultiplyNTTs`, Alg. 12 `BaseCaseMultiply` | `multiplyNTTs`, `baseCaseMultiply` | `MLKEM/NTT.lean` |
| Alg. 13–15 `K-PKE.KeyGen/Encrypt/Decrypt` | `kpkeKeyGen`, `kpkeEncrypt`, `kpkeDecrypt` | `MLKEM/KPKE.lean` |
| Alg. 16–18 `ML-KEM.*_internal` | `keyGenInternal`, `encapsInternal`, `decapsInternal` | `MLKEM/KEM.lean` |
| Alg. 19–21 `ML-KEM.KeyGen/Encaps/Decaps` | `keyGen`, `encaps`, `decaps` | `MLKEM/KEM.lean` |
| §7.2, §7.3 input checks | `checkEncapsKey`, `checkDecapsKey`, `checkDecapsInputs` | `MLKEM/KEM.lean` |

Notation: Lean identifiers cannot carry accents, so `f̂`, `Â`, `t̂` are spelled `fHat`,
`AHat`, `tHat`, and `K̄` is `Kbar`. The comments keep the standard's notation.

## The other schemes

Round-3 Kyber shares almost everything with ML-KEM. Its public-key scheme is
K-PKE, except that key generation hashes `G(d)` rather than `G(d ‖ k)`. Its KEM
hashes the encapsulation randomness again and derives the shared secret as
`KDF(K̄ ‖ H(c))`. `MLKEM/Kyber.lean` sets out the differences in a table.

| Standard | Lean | File |
|---|---|---|
| Kyber, Alg. 4 `Kyber.CPAPKE.KeyGen` | `kpkeKeyGen (kyber := true)` | `MLKEM/KPKE.lean` |
| Kyber, Alg. 5–6 `Kyber.CPAPKE.Enc/Dec` | `kpkeEncrypt`, `kpkeDecrypt` (identical to K-PKE) | `MLKEM/KPKE.lean` |
| Kyber, Alg. 7–9 `Kyber.CCAKEM.KeyGen/Enc/Dec` | `Kyber.keyGenInternal`, `Kyber.encapsInternal`, `Kyber.decapsInternal` | `MLKEM/Kyber.lean` |
| RFC 7748 §5: X25519, Montgomery ladder | `X25519.x25519`, `X25519.ladder`, `X25519.decodeScalar25519`, … | `MLKEM/X25519.lean` |
| NIST SP 800-186: the P-256 and P-384 curves | `EC.p256`, `EC.p384`, `EC.Point.add/double/smul` | `MLKEM/EC.lean` |
| SEC 1 §2.3: point encoding; SP 800-56A: public-key validation | `EC.encodePoint`, `EC.decodePoint` | `MLKEM/EC.lean` |
| FIPS 186-5 App. A.2.1: key pairs; SEC 1 §3.3.1: ECDH | `EC.keyPairFromSeed`, `EC.sharedSecret` | `MLKEM/EC.lean` |
| RFC 10024 and the obsolete Kyber drafts | `Hybrid.Group` with `keyGen`, `encaps`, `decaps`; `Hybrid.allGroups` | `MLKEM/Hybrid.lean` |
| X-Wing §5 | `XWing.expandDecapsulationKey`, `combiner`, `encapsulateDerand`, `decapsulate` | `MLKEM/XWing.lean` |
| (every scheme behind one interface) | `Scheme`, `allSchemes`, `Scheme.find?` | `MLKEM/Scheme.lean` |

RFC 10024 fixes the hybrid groups' wire format, but not how private keys are
stored or derived from randomness. Here a group's private key is its two component
private keys, concatenated in the group's order. A P-256 or P-384 key pair is
derived from 8 more random bytes than the key's length, as FIPS 186-5 Appendix
A.2.1 does.

Not included: the "90s" variants of Kyber (AES and SHA-2), X448 and the groups
built on it, and the composite ML-KEM keys of the IETF LAMPS drafts.

## How it is checked

- **Compile-time facts** (`MLKEM/Facts.lean`) are proved by `decide` in the kernel:
  - `q` is prime and `q − 1 = 2⁸·13`;
  - `ζ = 17` is a primitive 256-th root of unity (`ζ¹²⁸ = −1`);
  - `128 · 3303 ≡ 1`;
  - the first zetas match Appendix A;
  - the key and ciphertext sizes match Table 3;
  - the P-256 and P-384 primes have their special forms, and the base points lie on their curves;
  - the hybrid groups and X-Wing have the sizes their documents state.
- **Unit tests** (`Tests/`):
  - **SHA-3/SHAKE:** compared against values from Python's `hashlib`, at and around every rate boundary.
  - **Encoding:**
    - `ByteDecode_d ∘ ByteEncode_d = id` for `d = 1…12`;
    - the compression error bound holds exhaustively over `Z_q`.
  - **NTT:**
    - both tables of Appendix A (`ζ^BitRev₇(i)` and `ζ^(2·BitRev₇(i)+1)`), all 128 entries each;
    - `NTT⁻¹ ∘ NTT = id`;
    - NTT multiplication agrees with schoolbook multiplication in `Z_q[X]/(X²⁵⁶+1)`.
  - **KEM:**
    - K-PKE and ML-KEM round trips for all parameter sets;
    - implicit rejection of tampered ciphertexts;
    - every input check.
  - **X25519:** the vectors of RFC 7748 (including 1,000 iterations), its decoding
    rules, and rejection of small-order points.
  - **P-256 and P-384:**
    - the vectors of RFC 5903;
    - the group law (`n·G = O`, `a·G + b·G = (a+b)·G`, …);
    - rejection of invalid points (including non-canonical coordinates) and private keys.
  - **Hybrid groups:** there are no official vectors, so the tests check:
    - the sizes and order of the parts stated by RFC 10024 and the drafts;
    - that each part equals what its component computes alone;
    - an exchange in each RFC 10024 group around the ECDH keys of RFC 7748 or RFC 5903,
      so that the ECDHE half of the secret is a known answer;
    - every rejection that RFC 10024 requires.
  - **X-Wing:** the three test vectors of draft-11, Appendix C.
  - **Every scheme** through the common `Scheme` interface: sizes, round trips and length checks.
- **NIST ACVP vectors** (`test/vectors/`): keyGen, encapsulation, decapsulation
  (including implicit rejection) and both key checks, for all three parameter sets.
  - They come from [usnistgov/ACVP-Server](https://github.com/usnistgov/ACVP-Server),
    pinned to a fixed commit.
  - Regenerate them with `lake exe fetch_acvp [--per-group N]` (needs `curl`);
    the fetcher is `scripts/FetchACVP.lean`.
- **NIST known-answer files for round-3 Kyber**: the tests regenerate all 100 test
  cases of each of `PQCkemKAT_{1632,2400,3168}.rsp`, using NIST's AES-based random
  generator. They then check two SHA-256 hashes:
  - the whole file, against the file in NIST's round-3 submission package;
  - the first test case, against the `nistkat-sha256` that the Kyber team published.

  AES-256, SHA-256 and the generator are written in Lean for the tests only
  (`Tests/AES.lean`, `Tests/SHA256.lean`, `Tests/NistDRBG.lean`).
- **OpenSSL interoperability** (`scripts/openssl_interop.sh`, needs OpenSSL ≥ 3.5):
  - ML-KEM:
    - from the same seed, both produce identical `ek` and `dk`;
    - encapsulation and decapsulation agree in both directions;
    - tampered ciphertexts give identical implicit-rejection keys.
  - X25519, P-256 and P-384: the same public keys and shared secrets.
  - The three RFC 10024 groups: OpenSSL's command line cannot export hybrid keys.
    Instead, its ML-KEM and ECDH play one side of each exchange and Lean the
    other, in both directions.

## Layout

```
MLKEM/          the implementation: one file per section of FIPS 203 (see table above),
                then Kyber, X25519, EC, Hybrid, XWing, and Scheme (all schemes)
MLKEM.lean      library root
Main.lean       the `mlkem` command-line tool
Tests/          test suite (`lake test`); Tests/Main.lean is the runner, *Vectors.lean hold
                test vectors, AES/SHA256/NistDRBG are test-only primitives
Tests.lean      imports every test module
test/vectors/   NIST ACVP known-answer vectors (subset)
scripts/        ACVP vector fetcher (FetchACVP.lean, `lake exe fetch_acvp`),
                OpenSSL interoperability check, compilation check
Makefile        build / clean / check / test / interop targets
```
