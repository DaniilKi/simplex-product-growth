import S08.Big
import S08.FinCheck
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem 3 (stability, paper Section 3), Lean version

* `Opt n` : the optimal list: the literal table `Ofin n` for `2 <= n <= 99`, the residue rule `Ogen n` for `n >= 100`.
* `stab_main` : for every `n >= 2` and every multiset `P` of positive integers with sum `n`:
  `P = Opt n` or `D(P) >= 1` and `W^D(P) <= (V(Opt n)/V(P))^59`  (rational form of  `log V(O)/V(P) >= kappa * D`).
* `stab_log` : the real-logarithm form with `kappa = log W / 59` (`W = c11 c12^4/(c14 c15^3)`).
* `opt_unique` : `V P < V (Opt n)` for `P != Opt n`: in particular `Opt n` is the unique maximiser (so `M_n = V (Opt n)`),
  which reproves Towell's classification (for lists with arbitrary positive parts) for every `n >= 2`.
* `sharp_59` : equality for `n = 59`, `O = (11,12,12,12,12)`, `P = (14,15,15,15)`.
* `kappa_ge` : `kappa >= 1.06e-6`; `stab_eps` : the corollary `log V(O)/V(P) <= eps  ->  D <= eps / kappa`.

Trust boundary.  `V P` is the product of `c_d = (d+1) d^d/d!` over the multiset `P` (paper Section 0); the geometric meaning
(normalised projection-body volume of a product of simplices, imported from the OpenAI manuscript and this repository's
`Kiselev.Geometry.SimplexProduct`) is not modelled in this file.  The literal data `Ofin` and `tabsFin` are re-checked by the
kernel (`decide +kernel`), not trusted.  No `native_decide`, no `sorry`, no new axiom.
-/

namespace S08

def Opt (n : ℕ) : Multiset ℕ :=
  if n ≤ 99 then ((Ofin.getD n [] : List ℕ) : Multiset ℕ) else Ogen n

theorem Opt_sum {n : ℕ} (h2 : 2 ≤ n) : (Opt n).sum = n := by
  unfold Opt
  split_ifs with h
  · rw [Multiset.sum_coe]; exact Ofin_sum h2 h
  · exact Ogen_sum (by omega)

theorem Opt_pos {n : ℕ} (h2 : 2 ≤ n) : ∀ x ∈ Opt n, 1 ≤ x := by
  intro x hx
  unfold Opt at hx
  split_ifs at hx with h
  · exact Ofin_pos h2 h x (by simpa using hx)
  · exact Ogen_pos n x hx

/-- Theorem 3, rational form. -/
theorem stab_main {n : ℕ} (h2 : 2 ≤ n) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n) :
    Stab (Opt n) P := by
  apply reduce hP (Opt_pos h2) (by rw [hs, Opt_sum h2])
  intro A T hA hA0 hTs hT
  by_cases h : n ≤ 99
  · unfold Opt at hA
    rw [if_pos h] at hA
    exact fin_key h2 h A T hA hA0 hTs hT
  · unfold Opt at hA
    rw [if_neg h] at hA
    exact big_key (by omega) A T hA hA0 hTs hT

theorem one_lt_Wq : 1 < Wq := by decide +kernel

/-- Uniqueness of the optimiser: `V P < V (Opt n)` for every other `P`. -/
theorem opt_unique {n : ℕ} (h2 : 2 ≤ n) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n)
    (hne : P ≠ Opt n) : V P < V (Opt n) := by
  rcases stab_main h2 P hP hs with h | ⟨h1, h⟩
  · exact absurd h hne
  · have hW := one_lt_Wq
    have h3 : 1 < Wq ^ (P - Opt n).sum := one_lt_pow₀ hW (by omega)
    have h4 : 1 < (V (Opt n) / V P) ^ 59 := lt_of_lt_of_le h3 h
    have h5 : 1 < V (Opt n) / V P := by
      by_contra hc
      push_neg at hc
      have := pow_le_one₀ (div_nonneg (V_pos _).le (V_pos _).le) hc (n := 59)
      linarith
    rwa [lt_div_iff₀ (V_pos P), one_mul] at h5

noncomputable def kappa : ℝ := Real.log (Wq : ℝ) / 59

theorem Wq_real_gt : (1 : ℝ) < (Wq : ℝ) := by exact_mod_cast one_lt_Wq

theorem kappa_pos : 0 < kappa := by
  unfold kappa
  have := Real.log_pos Wq_real_gt
  positivity

theorem kappa_ge : (106 : ℝ) / 10 ^ 8 ≤ kappa := by
  unfold kappa
  have h1 := Real.one_sub_inv_le_log_of_pos (lt_trans one_pos Wq_real_gt)
  have h2 : (106 : ℚ) / 10 ^ 8 * 59 ≤ 1 - Wq⁻¹ := by decide +kernel
  have h3 := (Rat.cast_le (K := ℝ)).2 h2
  push_cast at h3
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- Theorem 3, logarithmic form: `log (V(O)/V(P)) >= kappa * D(P)`. -/
theorem stab_log {n : ℕ} (h2 : 2 ≤ n) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n) :
    P = Opt n ∨ (1 ≤ (P - Opt n).sum ∧
      kappa * ((P - Opt n).sum : ℝ) ≤ Real.log ((V (Opt n) / V P : ℚ) : ℝ)) := by
  rcases stab_main h2 P hP hs with h | ⟨h1, h⟩
  · exact Or.inl h
  · right
    refine ⟨h1, ?_⟩
    have hr : (0 : ℝ) < ((V (Opt n) / V P : ℚ) : ℝ) := by
      have : (0 : ℚ) < V (Opt n) / V P := div_pos (V_pos _) (V_pos _)
      exact_mod_cast this
    have hW : (0 : ℝ) < (Wq : ℝ) := lt_trans one_pos Wq_real_gt
    have h' : (Wq : ℝ) ^ (P - Opt n).sum ≤ ((V (Opt n) / V P : ℚ) : ℝ) ^ 59 := by exact_mod_cast h
    have h'' := Real.log_le_log (pow_pos hW _) h'
    rw [Real.log_pow, Real.log_pow] at h''
    unfold kappa
    push_cast at h'' ⊢
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith

/-- Corollary: if `log V(O)/V(P) <= eps` then `D(P) <= eps / kappa`. -/
theorem stab_eps {n : ℕ} (h2 : 2 ≤ n) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n) {ε : ℝ}
    (hε : Real.log ((V (Opt n) / V P : ℚ) : ℝ) ≤ ε) : ((P - Opt n).sum : ℝ) ≤ ε / kappa := by
  rcases stab_log h2 P hP hs with h | ⟨_, h⟩
  · have : P - Opt n = 0 := by rw [h]; simp
    rw [this]
    have h0 : (0 : ℝ) ≤ ε := by
      rw [h] at hε
      simpa using hε
    simp only [Multiset.sum_zero, Nat.cast_zero]
    exact div_nonneg h0 kappa_pos.le
  · rw [le_div_iff₀ kappa_pos]
    linarith

/-! ### Sharpness at `n = 59` -/

theorem Opt_59 : Opt 59 = ({11, 12, 12, 12, 12} : Multiset ℕ) := by
  unfold Opt
  rw [if_pos (by norm_num)]
  decide +kernel

theorem sharp_59 :
    (({14, 15, 15, 15} : Multiset ℕ).sum = 59) ∧ (({14, 15, 15, 15} : Multiset ℕ) - Opt 59).sum = 59 ∧
    (V (Opt 59) / V ({14, 15, 15, 15} : Multiset ℕ)) ^ 59 = Wq ^ 59 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · rw [Opt_59]; decide +kernel
  · rw [Opt_59]
    unfold Wq
    simp [V]
    ring

end S08

#print axioms S08.stab_main
#print axioms S08.opt_unique
#print axioms S08.stab_log
#print axioms S08.stab_eps
#print axioms S08.kappa_ge
#print axioms S08.sharp_59
