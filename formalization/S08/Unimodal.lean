import S08.Basic
import Kiselev.Density

/-!
# Unimodality input for Theorem 3 (paper Section 2, Lemma 2)

`c_d^14 <= c_14^d` for `d != 13` and `c_d^12 <= c_12^d` for `d not in {13,14}`.
These are the integer-power forms of `gamma_d >= gamma_14` and `gamma_d >= gamma_12` (Lemma 2).  The analytic input is the
Lean-checked unimodality of `d |-> log c_d / d` from the repository (`Kiselev.Simplex.density_le_before_thirteen`,
`density_le_from_thirteen`); the remaining steps are exact rational comparisons.
-/

namespace S08
open Kiselev.Simplex

theorem cc_cast (d : ℕ) : ((cc d : ℚ) : ℝ) = simplexConstant d := by
  unfold cc simplexConstant; push_cast; ring

theorem pow_le_of_density {d e : ℕ} (hd : 0 < d) (he : 0 < e) (h : density d ≤ density e) :
    cc d ^ e ≤ cc e ^ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  unfold density logConstant at h
  rw [div_le_div_iff₀ hdR heR] at h
  have h2 : Real.log (simplexConstant d ^ e) ≤ Real.log (simplexConstant e ^ d) := by
    rw [Real.log_pow, Real.log_pow]; nlinarith
  have h3 := (Real.log_le_log_iff (pow_pos (simplexConstant_pos d) e) (pow_pos (simplexConstant_pos e) d)).1 h2
  rw [← cc_cast, ← cc_cast] at h3
  exact_mod_cast h3

theorem comb {A B C : ℚ} {d p q : ℕ} (hC : 0 ≤ C) (hp : 0 < p)
    (h1 : A ^ p ≤ B ^ d) (h2 : B ^ q ≤ C ^ p) (hA : 0 ≤ A) (hB : 0 ≤ B) : A ^ q ≤ C ^ d := by
  have e1 : (A ^ q) ^ p ≤ (C ^ d) ^ p := by
    calc (A ^ q) ^ p = (A ^ p) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (B ^ d) ^ q := pow_le_pow_left₀ (pow_nonneg hA _) h1 _
      _ = (B ^ q) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (C ^ p) ^ d := pow_le_pow_left₀ (pow_nonneg hB _) h2 _
      _ = (C ^ d) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact le_of_pow_le_pow_left₀ hp.ne' (pow_nonneg hC _) e1

theorem fa : cc 12 ^ 14 ≤ cc 14 ^ 12 := by decide +kernel
theorem fb : cc 15 ^ 12 ≤ cc 12 ^ 15 := by decide +kernel

theorem R1 {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 12) : cc d ^ 12 ≤ cc 12 ^ d :=
  pow_le_of_density h1 (by norm_num) (density_le_before_thirteen d 12 h1 h2 (by norm_num))

theorem R2 {d : ℕ} (h : 14 ≤ d) : cc d ^ 14 ≤ cc 14 ^ d :=
  pow_le_of_density (by omega) (by norm_num) (density_le_from_thirteen 14 d (by norm_num) h)

theorem R3 {d : ℕ} (h : 15 ≤ d) : cc d ^ 15 ≤ cc 15 ^ d :=
  pow_le_of_density (by omega) (by norm_num) (density_le_from_thirteen 15 d (by norm_num) (by omega))

/-- Lemma 2(i) in integer-power form: `c_d^14 <= c_14^d` for every `d >= 1`, `d != 13`. -/
theorem U1 {d : ℕ} (h1 : 1 ≤ d) (h13 : d ≠ 13) : cc d ^ 14 ≤ cc 14 ^ d := by
  rcases Nat.lt_or_ge d 13 with h | h
  · exact comb (cc_pos 14).le (by norm_num) (R1 h1 (by omega)) fa (cc_pos d).le (cc_pos 12).le
  · exact R2 (by omega)

/-- Lemma 2(ii) in integer-power form: `c_d^12 <= c_12^d` for every `d >= 1`, `d not in {13, 14}`. -/
theorem U2 {d : ℕ} (h1 : 1 ≤ d) (h13 : d ≠ 13) (h14 : d ≠ 14) : cc d ^ 12 ≤ cc 12 ^ d := by
  rcases Nat.lt_or_ge d 13 with h | h
  · exact R1 h1 (by omega)
  · exact comb (cc_pos 12).le (by norm_num) (R3 (d := d) (by omega)) fb (cc_pos d).le (cc_pos 15).le

end S08

#print axioms S08.U1
#print axioms S08.U2
