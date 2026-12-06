import S08.X2
import S08.X3
import S08.Final

/-!
# Strong stability for every `n != 59`: `log (V(O_n)/V(P)) >= 8 kappa * D(P)`

`stab8_main` : for `n >= 2`, `n != 59`, `P` a multiset of positive integers with sum `n`: `P = Opt n` or `D >= 1` and `(Wq^8)^D <= (V(Opt n)/V(P))^59`.
`stab8_log`  : the logarithmic form with `8 kappa`.  Together with `S08.sharp_59` this shows that `n = 59` is the unique dimension where the
sharp constant is `kappa`: for every other `n` it is at least `8 kappa` (numerically `kappa*(72) = 9.06e-6 = 8.52 kappa` is the next smallest).
-/

namespace S08x
open S08

/-- Strong form of Theorem 3 for `n != 59`, rational form. -/
theorem stab8_main {n : ℕ} (h2 : 2 ≤ n) (h59 : n ≠ 59) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n) :
    Stab8 (Opt n) P := by
  apply reduce8 hP (Opt_pos h2) (by rw [hs, Opt_sum h2])
  intro A T hA hA0 hTs hT
  by_cases h : n ≤ 99
  · unfold Opt at hA
    rw [if_pos h] at hA
    exact fin_key8 h2 h h59 A T hA hA0 hTs hT
  · unfold Opt at hA
    rw [if_neg h] at hA
    exact big_key8 (by omega) A T hA hA0 hTs hT


theorem log_form8 (D : ℕ) (r : ℚ) (hr : 0 < r) (h : W8 ^ D ≤ r ^ 59) : 8 * kappa * (D : ℝ) ≤ Real.log (r : ℝ) := by
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hW : (0 : ℝ) < (Wq : ℝ) := lt_trans one_pos Wq_real_gt
  have e8 : (W8 : ℝ) = (Wq : ℝ) ^ 8 := by simp only [W8, Rat.cast_pow]
  have h' : (W8 : ℝ) ^ D ≤ (r : ℝ) ^ 59 := by exact_mod_cast h
  rw [e8] at h'
  have h'' := Real.log_le_log (pow_pos (pow_pos hW 8) _) h'
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at h''
  unfold kappa
  have e : 8 * (Real.log (Wq : ℝ) / 59) * (D : ℝ) = ((D : ℝ) * (8 * Real.log (Wq : ℝ))) / 59 := by ring
  rw [e, div_le_iff₀ (by norm_num)]
  push_cast at h''
  linarith

theorem stab8_log {n : ℕ} (h2 : 2 ≤ n) (h59 : n ≠ 59) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n) :
    P = Opt n ∨ (1 ≤ (P - Opt n).sum ∧
      8 * kappa * ((P - Opt n).sum : ℝ) ≤ Real.log ((V (Opt n) / V P : ℚ) : ℝ)) := by
  rcases stab8_main h2 h59 P hP hs with h | ⟨h1, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, log_form8 _ _ (div_pos (V_pos _) (V_pos _)) h⟩

/-- sanity check that the strong finite check is not vacuous: it fails at `n = 59`. -/
theorem nCheck8_59_false : nCheck8 59 = false := by decide +kernel

end S08x

#print axioms S08x.nCheck8_59_false
#print axioms S08x.stab8_main
#print axioms S08x.stab8_log
