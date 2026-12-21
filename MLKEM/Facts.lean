import MLKEM.Params
import MLKEM.Field
import MLKEM.NTT
import MLKEM.Hybrid
import MLKEM.XWing

/-!
# Compile-time facts

Small facts about the constants, checked by Lean's kernel when this file is
compiled (`decide` evaluates the statement inside the kernel; no compiled code is
trusted). They document *why* the constants in FIPS 203 are what they are, and
that the curve parameters and hybrid sizes match their standards. If any of them
failed, the build would fail.
-/

namespace MLKEM.Facts

/-! ## The modulus -/

/-- `q = 3329` has no divisor `d` with `2 ≤ d ≤ 57` (and `58² > 3329`), so it is prime. -/
theorem q_prime : ∀ d ∈ List.range' 2 56, q % d ≠ 0 := by decide

theorem sqrt_bound : 58 * 58 > q := by decide

/-- `q − 1 = 2^8 · 13`: `Z_q*` contains 256-th roots of unity but no 512-th ones. -/
theorem q_sub_one : q - 1 = 2 ^ 8 * 13 := by decide

/-! ## The root of unity `ζ = 17` -/

/-- `ζ^128 = −1`, so `ζ` has order exactly 256: it is a primitive 256-th root of unity. -/
theorem zeta_pow_128 : (17 : Nat) ^ 128 % q = q - 1 := by decide

/-- `ζ^256 = 1`. -/
theorem zeta_pow_256 : (17 : Nat) ^ 256 % q = 1 := by decide

/-- `3303 = 128⁻¹ mod q`, the scaling constant of `NTT⁻¹` (Algorithm 10, line 14). -/
theorem inv128_spec : 128 * 3303 % q = 1 := by decide

/-- `BitRev₇` spot checks. -/
theorem bitRev7_values : bitRev7 1 = 64 ∧ bitRev7 2 = 32 ∧ bitRev7 127 = 127 ∧ bitRev7 96 = 3 := by decide

/-- The first zetas of FIPS 203, Appendix A: `ζ^BitRev₇(i) mod q` for `i = 1, 2, 3`. -/
theorem zetas_appendixA : (17 : Nat) ^ 64 % q = 1729 ∧ (17 : Nat) ^ 32 % q = 2580 ∧ (17 : Nat) ^ 96 % q = 3289 := by decide

/-! ## Key and ciphertext sizes (FIPS 203, Table 3) -/

theorem sizes_512 : mlkem512.ekLen = 800 ∧ mlkem512.dkLen = 1632 ∧ mlkem512.ctLen = 768 := by decide

theorem sizes_768 : mlkem768.ekLen = 1184 ∧ mlkem768.dkLen = 2400 ∧ mlkem768.ctLen = 1088 := by decide

theorem sizes_1024 : mlkem1024.ekLen = 1568 ∧ mlkem1024.dkLen = 3168 ∧ mlkem1024.ctLen = 1568 := by decide

/-! ## The elliptic curves (NIST SP 800-186)

The primes of P-256 and P-384 have the special forms that make them fast to
reduce by, and the base points satisfy the curve equations `y² = x³ − 3x + b`. -/

theorem p256_prime_form : EC.p256.p = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 := by decide

-- `2 ^ 384` is above the elaborator's default limit of 2^256 for evaluating powers.
set_option exponentiation.threshold 384 in
theorem p384_prime_form : EC.p384.p = 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 := by decide

theorem p256_base_point_on_curve : EC.p256.Gy ^ 2 % EC.p256.p = (EC.p256.Gx ^ 3 + (EC.p256.p - 3) * EC.p256.Gx + EC.p256.b) % EC.p256.p := by decide

theorem p384_base_point_on_curve : EC.p384.Gy ^ 2 % EC.p384.p = (EC.p384.Gx ^ 3 + (EC.p384.p - 3) * EC.p384.Gx + EC.p384.b) % EC.p384.p := by decide

/-! ## Hybrid sizes (RFC 10024 §4; draft-tls-westerbaan-xyber768d00 §3;
draft-kwiatkowski-tls-ecdhe-kyber §3.1; X-Wing §5.1)

Client share, server share and shared secret, in bytes. -/

theorem sizes_X25519MLKEM768 :
    Hybrid.x25519MLKEM768.clientShareLen = 1216 ∧
    Hybrid.x25519MLKEM768.serverShareLen = 1120 ∧
    Hybrid.x25519MLKEM768.sharedSecretLen = 64    := by decide

theorem sizes_SecP256r1MLKEM768 :
    Hybrid.secP256r1MLKEM768.clientShareLen = 1249 ∧
    Hybrid.secP256r1MLKEM768.serverShareLen = 1153 ∧
    Hybrid.secP256r1MLKEM768.sharedSecretLen = 64    := by decide

theorem sizes_SecP384r1MLKEM1024 :
    Hybrid.secP384r1MLKEM1024.clientShareLen = 1665 ∧
    Hybrid.secP384r1MLKEM1024.serverShareLen = 1665 ∧
    Hybrid.secP384r1MLKEM1024.sharedSecretLen = 80    := by decide

theorem sizes_X25519Kyber768Draft00 :
    Hybrid.x25519Kyber768Draft00.clientShareLen = 1216 ∧
    Hybrid.x25519Kyber768Draft00.serverShareLen = 1120 ∧
    Hybrid.x25519Kyber768Draft00.sharedSecretLen = 64    := by decide

/-- The draft states 1248 and 1152 bytes for the two shares, one less than its own
construction gives: a 65-byte uncompressed point and a 1184-byte key or 1088-byte
ciphertext (see `Hybrid.secP256r1Kyber768Draft00`). -/
theorem sizes_SecP256r1Kyber768Draft00 :
    Hybrid.secP256r1Kyber768Draft00.clientShareLen = 65 + 1184 ∧
    Hybrid.secP256r1Kyber768Draft00.serverShareLen = 65 + 1088 ∧
    Hybrid.secP256r1Kyber768Draft00.sharedSecretLen = 64         := by decide

theorem sizes_XWing : XWing.dkLen = 32 ∧ XWing.ekLen = 1184 + 32 ∧ XWing.ctLen = 1088 + 32 := by decide

end MLKEM.Facts
