import S08.Big
import Kiselev.Optimization

/-!
# Second-order behaviour of the rate (extension, not in the paper v2): `n >= 100`

For `n >= 100` the optimal list is `Ogen n` (Towell's residue rule; Theorem 3 above proves it is the unique maximiser).
* `Ogen_period`   : `V (Ogen (n+13)) = c_13 * V (Ogen n)`            (period 13, Towell's "M_{n+13} = c_13 M_n").
* `V_Ogen_pow13`  : `V (Ogen n)^13 = c_13^n * rho_s`, `s = n mod 13`, with the explicit rational `rho_s`
                    (`(c14^13/c13^14)^s` if `s <= 8`, `(c12^13/c13^12)^(13-s)` if `s >= 9`).
* `rho_le_one`, `rho_ge` : `(0.9938)^13 <= rho_s <= 1`  (`rho_s = 1` exactly for `s = 0`, not asserted here).
* `ratio_bounds`  : in real form, `0.9938 * beta^n <= V (Ogen n) <= beta^n` with `beta = c_13^(1/13)` (Kiselev.Simplex.beta).
-/

namespace S08
open Multiset

def rho (s : ℕ) : ℚ := if s ≤ 8 then (cc 14 ^ 13 / cc 13 ^ 14) ^ s else (cc 12 ^ 13 / cc 13 ^ 12) ^ (13 - s)

theorem V_Ogen {n : ℕ} (hn : 100 ≤ n) :
    V (Ogen n) = if n % 13 ≤ 8 then cc 14 ^ (n % 13) * cc 13 ^ (n / 13 - n % 13)
      else cc 12 ^ (13 - n % 13) * cc 13 ^ (n / 13 + n % 13 - 12) := by
  unfold Ogen
  split_ifs <;> rw [V_A]

theorem Ogen_period {n : ℕ} (hn : 100 ≤ n) : V (Ogen (n + 13)) = cc 13 * V (Ogen n) := by
  rw [V_Ogen (by omega), V_Ogen hn]
  have h1 : (n + 13) % 13 = n % 13 := by omega
  have h2 : (n + 13) / 13 = n / 13 + 1 := by omega
  rw [h1, h2]
  split_ifs with h
  · have : n / 13 + 1 - n % 13 = (n / 13 - n % 13) + 1 := by omega
    rw [this]; ring
  · have : n / 13 + 1 + n % 13 - 12 = (n / 13 + n % 13 - 12) + 1 := by omega
    rw [this]; ring

theorem aux14 (k s n : ℕ) (h : n = 13 * k + 14 * s) :
    (cc 14 ^ s * cc 13 ^ k) ^ 13 = cc 13 ^ n * (cc 14 ^ 13 / cc 13 ^ 14) ^ s := by
  have h13 : cc 13 ≠ 0 := (cc_pos 13).ne'
  subst h
  rw [div_pow]
  field_simp
  ring

theorem aux12 (k t n : ℕ) (h : n = 13 * k + 12 * t) :
    (cc 12 ^ t * cc 13 ^ k) ^ 13 = cc 13 ^ n * (cc 12 ^ 13 / cc 13 ^ 12) ^ t := by
  have h13 : cc 13 ≠ 0 := (cc_pos 13).ne'
  subst h
  rw [div_pow]
  field_simp
  ring

theorem V_Ogen_pow13 {n : ℕ} (hn : 100 ≤ n) : V (Ogen n) ^ 13 = cc 13 ^ n * rho (n % 13) := by
  rw [V_Ogen hn]
  unfold rho
  split_ifs with h
  · exact aux14 _ _ n (by omega)
  · exact aux12 _ _ n (by omega)

theorem rho_le_one : ∀ s < 13, rho s ≤ 1 := by
  unfold rho; decide +kernel

theorem rho_ge : ∀ s < 13, ((9938 : ℚ) / 10000) ^ 13 ≤ rho s := by
  unfold rho; decide +kernel

theorem ratio_bounds {n : ℕ} (hn : 100 ≤ n) :
    (9938 : ℝ) / 10000 * Kiselev.Simplex.beta ^ n ≤ ((V (Ogen n) : ℚ) : ℝ) ∧
      ((V (Ogen n) : ℚ) : ℝ) ≤ Kiselev.Simplex.beta ^ n := by
  have hs : n % 13 < 13 := Nat.mod_lt _ (by norm_num)
  have hVpos : (0 : ℝ) < ((V (Ogen n) : ℚ) : ℝ) := by exact_mod_cast V_pos _
  have hb : (0 : ℝ) < Kiselev.Simplex.beta ^ n := by
    have := Kiselev.Simplex.beta_pos
    positivity
  have e : ((V (Ogen n) : ℚ) : ℝ) ^ 13 = (Kiselev.Simplex.beta ^ n) ^ 13 * ((rho (n % 13) : ℚ) : ℝ) := by
    have h1 := V_Ogen_pow13 hn
    have h2 : ((V (Ogen n) ^ 13 : ℚ) : ℝ) = ((cc 13 ^ n * rho (n % 13) : ℚ) : ℝ) := by rw [h1]
    push_cast at h2
    rw [h2, cc_cast, Kiselev.Simplex.constant_thirteen_eq_beta_pow]; ring
  constructor
  · have h3 := rho_ge _ hs
    have h3' := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at h3'
    apply le_of_pow_le_pow_left₀ (n := 13) (by norm_num) hVpos.le
    rw [e, mul_pow]
    have := mul_le_mul_of_nonneg_left h3' (pow_nonneg hb.le 13)
    linarith
  · have h3 := rho_le_one _ hs
    have h3' := (Rat.cast_le (K := ℝ)).2 h3
    push_cast at h3'
    apply le_of_pow_le_pow_left₀ (n := 13) (by norm_num) hb.le
    rw [e]
    have := mul_le_mul_of_nonneg_left h3' (pow_nonneg hb.le 13)
    linarith

end S08

#print axioms S08.Ogen_period
#print axioms S08.V_Ogen_pow13
#print axioms S08.rho_le_one
#print axioms S08.rho_ge
#print axioms S08.ratio_bounds
