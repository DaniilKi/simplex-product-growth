import S08.DP
import Mathlib.Tactic.IntervalCases

/-!
# Theorem 3, case n >= 100: the analytic cases (a), (b), (c)

All numerical input is an exact rational comparison checked by `decide +kernel`.
Each case lemma has the shape "if `T` is a multiset of positive integers avoiding the listed values and
`T.sum` equals the sum of `A`, then `Wq ^ (T.sum) <= (V A / V T) ^ 59`".
`Wq = c11 c12^4/(c14 c15^3)`, so `Wq^(1/59) = exp(kappa)`.
-/

namespace S08

/-! ### the rational comparisons -/

/-- case (a): exponent form of `gamma_13 = 0 < gamma_14`-type loss: `Wq^182 c14^767 <= c13^826`. -/
theorem Ka : Wq ^ 182 * cc 14 ^ 767 ≤ cc 13 ^ 826 := by decide +kernel
theorem Kb1 : Wq ^ 168 * cc 12 ^ 826 ≤ cc 14 ^ 708 := by decide +kernel
theorem Kb2 : Wq ^ 156 * cc 12 ^ 767 ≤ cc 13 ^ 708 := by decide +kernel
theorem Kc0 : cc 12 ^ 826 ≤ Wq ^ 168 * cc 14 ^ 708 := by decide +kernel
theorem Kc1 : (Wq ^ 168 * cc 14 ^ 708) ^ 1 * (Wq ^ 182 * cc 14 ^ 767) ^ 12 ≤ (cc 12 ^ 826) ^ 1 * (cc 13 ^ 826) ^ 12 := by
  decide +kernel
theorem Kc2 : (Wq ^ 168 * cc 14 ^ 708) ^ 2 * (Wq ^ 182 * cc 14 ^ 767) ^ 10 ≤ (cc 12 ^ 826) ^ 2 * (cc 13 ^ 826) ^ 10 := by
  decide +kernel
theorem Kc3 : (Wq ^ 168 * cc 14 ^ 708) ^ 3 * (Wq ^ 182 * cc 14 ^ 767) ^ 8 ≤ (cc 12 ^ 826) ^ 3 * (cc 13 ^ 826) ^ 8 := by
  decide +kernel
theorem Kc4 : (Wq ^ 168 * cc 14 ^ 708) ^ 4 * (Wq ^ 182 * cc 14 ^ 767) ^ 6 ≤ (cc 12 ^ 826) ^ 4 * (cc 13 ^ 826) ^ 6 := by
  decide +kernel

/-! ### a monotonicity lemma used in case (c) -/

theorem lin_ineq {p r p' r' : ℚ} (hr : 0 < r) (hr' : 0 < r') (h1 : r ≤ p) (hp' : 0 < p') (h2 : p' ≤ r')
    {a v0 u v : ℕ} (hu : u ≤ a) (hv : v0 ≤ v) (hc : p ^ a * p' ^ v0 ≤ r ^ a * r' ^ v0) :
    p ^ u * p' ^ v ≤ r ^ u * r' ^ v := by
  have hx : 1 ≤ p / r := by rw [le_div_iff₀ hr]; linarith
  have hy0 : 0 ≤ p' / r' := div_nonneg hp'.le hr'.le
  have hy : p' / r' ≤ 1 := by rw [div_le_one hr']; exact h2
  have e1 : (p / r) ^ u ≤ (p / r) ^ a := pow_le_pow_right₀ hx hu
  have e2 : (p' / r') ^ v ≤ (p' / r') ^ v0 := pow_le_pow_of_le_one hy0 hy hv
  have hpos : 0 < r ^ a * r' ^ v0 := by positivity
  have e3 : (p / r) ^ a * (p' / r') ^ v0 ≤ 1 := by
    rw [div_pow, div_pow, div_mul_div_comm, div_le_one hpos]; exact hc
  have e4 : (p / r) ^ u * (p' / r') ^ v ≤ 1 := by
    calc (p / r) ^ u * (p' / r') ^ v ≤ (p / r) ^ a * (p' / r') ^ v0 :=
          mul_le_mul e1 e2 (pow_nonneg hy0 _) (by positivity)
      _ ≤ 1 := e3
  have hpos2 : 0 < r ^ u * r' ^ v := by positivity
  rw [div_pow, div_pow, div_mul_div_comm, div_le_one hpos2] at e4
  exact e4

/-! ### the case lemmas -/

theorem V_replicate (k x : ℕ) : V (Multiset.replicate k x) = cc x ^ k := by
  simp [V, Multiset.map_replicate, Multiset.prod_replicate]

/-- Case (a): `A = 13^v`, `v >= 1`, `T` has no 13. -/
theorem caseA {v : ℕ} (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13) (hm : T.sum = 13 * v) :
    Wq ^ (13 * v) ≤ (cc 13 ^ v / V T) ^ 59 := by
  have hX : 0 < cc 13 ^ v := pow_pos (cc_pos 13) _
  refine final_of_tail (e := 14) (c := cc 14) (by norm_num) T hX (cc_pos 14).le ?_ Wq_pos ?_
  · have := VT14 T hT; rwa [hm] at this
  · have h : (Wq ^ 182 * cc 14 ^ 767) ^ v ≤ (cc 13 ^ 826) ^ v := pow_le_pow_left₀ (by have := Wq_pos; have := cc_pos 14; positivity) Ka v
    calc Wq ^ (14 * (13 * v)) * cc 14 ^ (59 * (13 * v)) = (Wq ^ 182 * cc 14 ^ 767) ^ v := by ring
      _ ≤ (cc 13 ^ 826) ^ v := h
      _ = (cc 13 ^ v) ^ (59 * 14) := by ring

/-- Case (b): `A = 14^u 13^v`, `T` has neither 13 nor 14. -/
theorem caseB {u v : ℕ} (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13 ∧ x ≠ 14) (hm : T.sum = 14 * u + 13 * v) :
    Wq ^ (14 * u + 13 * v) ≤ ((cc 14 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  have hX : 0 < cc 14 ^ u * cc 13 ^ v := mul_pos (pow_pos (cc_pos 14) _) (pow_pos (cc_pos 13) _)
  have hW := Wq_pos
  refine final_of_tail (e := 12) (c := cc 12) (by norm_num) T hX (cc_pos 12).le ?_ Wq_pos ?_
  · have := VT12 T hT; rwa [hm] at this
  · have h1 : (Wq ^ 168 * cc 12 ^ 826) ^ u ≤ (cc 14 ^ 708) ^ u :=
      pow_le_pow_left₀ (by have := cc_pos 12; positivity) Kb1 u
    have h2 : (Wq ^ 156 * cc 12 ^ 767) ^ v ≤ (cc 13 ^ 708) ^ v :=
      pow_le_pow_left₀ (by have := cc_pos 12; positivity) Kb2 v
    calc Wq ^ (12 * (14 * u + 13 * v)) * cc 12 ^ (59 * (14 * u + 13 * v))
        = (Wq ^ 168 * cc 12 ^ 826) ^ u * (Wq ^ 156 * cc 12 ^ 767) ^ v := by ring
      _ ≤ (cc 14 ^ 708) ^ u * (cc 13 ^ 708) ^ v :=
          mul_le_mul h1 h2 (by have := cc_pos 12; positivity) (by have := cc_pos 14; positivity)
      _ = (cc 14 ^ u * cc 13 ^ v) ^ (59 * 12) := by ring

/-- Case (c): `A = 12^u 13^v` with `1 <= u <= a <= 4` and `v >= 14 - 2a`; `T` has no 13. -/
theorem caseC {a u v : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hu : u ≤ a) (hv : 14 - 2 * a ≤ v)
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13) (hm : T.sum = 12 * u + 13 * v) :
    Wq ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  have hX : 0 < cc 12 ^ u * cc 13 ^ v := mul_pos (pow_pos (cc_pos 12) _) (pow_pos (cc_pos 13) _)
  have hW := Wq_pos
  have h12 := cc_pos 12
  have h13 := cc_pos 13
  have h14 := cc_pos 14
  have hc : (Wq ^ 168 * cc 14 ^ 708) ^ a * (Wq ^ 182 * cc 14 ^ 767) ^ (14 - 2 * a)
      ≤ (cc 12 ^ 826) ^ a * (cc 13 ^ 826) ^ (14 - 2 * a) := by
    interval_cases a
    · exact Kc1
    · exact Kc2
    · exact Kc3
    · exact Kc4
  have key := lin_ineq (p := Wq ^ 168 * cc 14 ^ 708) (r := cc 12 ^ 826) (p' := Wq ^ 182 * cc 14 ^ 767)
    (r' := cc 13 ^ 826) (by positivity) (by positivity) Kc0 (by positivity) Ka hu hv hc
  refine final_of_tail (e := 14) (c := cc 14) (by norm_num) T hX (cc_pos 14).le ?_ Wq_pos ?_
  · have := VT14 T hT; rwa [hm] at this
  · calc Wq ^ (14 * (12 * u + 13 * v)) * cc 14 ^ (59 * (12 * u + 13 * v))
        = (Wq ^ 168 * cc 14 ^ 708) ^ u * (Wq ^ 182 * cc 14 ^ 767) ^ v := by ring
      _ ≤ (cc 12 ^ 826) ^ u * (cc 13 ^ 826) ^ v := key
      _ = (cc 12 ^ u * cc 13 ^ v) ^ (59 * 14) := by ring

end S08

#print axioms S08.caseA
#print axioms S08.caseB
#print axioms S08.caseC
