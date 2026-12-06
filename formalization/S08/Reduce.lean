import S08.DP

/-!
# Reduction of Theorem 3 to sub-multisets (paper Section 3, "Cancellation", eq. (1), and the first line of the proof)

`Stab O P` says: `P = O`, or `D(P) = sum (P - O) >= 1` and `W^D <= (V(O)/V(P))^59` with `W = c11 c12^4/(c14 c15^3)`.
(`W^(1/59) = exp(kappa)`, so this is `log V(O)/V(P) >= kappa * D`, in rational form: no logarithm needed.)
`reduce` shows `Stab O P` follows from the inequality for the pair (sub-multiset `A` of `O`, list `T` of the same sum with no entry
value in common with `A`), which is exactly the statement the paper proves case by case.
-/

namespace S08

def Stab (O P : Multiset ℕ) : Prop := P = O ∨ (1 ≤ (P - O).sum ∧ Wq ^ (P - O).sum ≤ (V O / V P) ^ 59)

theorem reduce {O P : Multiset ℕ} (hP : ∀ x ∈ P, 1 ≤ x) (hO : ∀ x ∈ O, 1 ≤ x) (hs : P.sum = O.sum)
    (key : ∀ A T : Multiset ℕ, A ≤ O → A ≠ 0 → T.sum = A.sum → (∀ x ∈ T, 1 ≤ x ∧ x ∉ A) →
      Wq ^ A.sum ≤ (V A / V T) ^ 59) : Stab O P := by
  have hsum : (P - O).sum = (O - P).sum := sum_cancel P O hs
  by_cases hA : O - P = 0
  · left
    have h1 : (P - O).sum = 0 := by rw [hsum, hA]; simp
    have hT : P - O = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      have := (Multiset.sum_eq_zero_iff.1 h1) x hx
      have h2 := hP x (Multiset.mem_of_le (Multiset.sub_le_self P O) hx)
      omega
    have e1 := P_decomp P O
    have e2 := O_decomp P O
    rw [hT, hA] at *
    simp at e1 e2
    exact e1.trans e2.symm
  · right
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hA
    have hxO : 1 ≤ x := hO x (Multiset.mem_of_le (Multiset.sub_le_self O P) hx)
    have hpos : 1 ≤ (O - P).sum := le_trans hxO (Multiset.le_sum_of_mem hx)
    have hT : ∀ y ∈ P - O, 1 ≤ y ∧ y ∉ O - P := fun y hy =>
      ⟨hP y (Multiset.mem_of_le (Multiset.sub_le_self P O) hy), disjoint_cancel P O hy⟩
    have hk := key (O - P) (P - O) (Multiset.sub_le_self O P) hA hsum hT
    refine ⟨by rw [hsum]; exact hpos, ?_⟩
    have hc := V_cancel P O
    have hVT := V_pos (P - O)
    have hVP := V_pos P
    have : V O / V P = V (O - P) / V (P - O) := by
      rw [div_eq_div_iff hVP.ne' hVT.ne']
      rw [mul_comm (V (O - P))]
      exact hc
    rw [this, hsum]
    exact hk

end S08
