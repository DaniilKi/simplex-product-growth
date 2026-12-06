import S08.Big
import S08.FinCheck

/-!
# Strong form of Theorem 3 (extension): the constant `8 kappa` for every `n != 59`

`W8 = Wq^8`, i.e. `kappa' = 8 kappa = (8/59) log(c11 c12^4/(c14 c15^3))`.  Same proof as `S08.Final`, with `Wq` replaced by `W8`
(every comparison is re-evaluated by the kernel); for `n = 59` the inequality is false (sharpness of `kappa`), so `n = 59` is excluded.
Reused unchanged from `S08`: the definitions, `table_sound`, `VT14`, `VT12`, `lin_ineq`, the literal tables and their kernel checks.
-/

namespace S08x
open S08

def W8 : ℚ := Wq ^ 8

theorem W8_pos : 0 < W8 := pow_pos Wq_pos 8

/-- Conversion used in every case: from `V T^e <= c^m` and a bound `W8^(e m) c^(59 m) <= X^(59 e)` to the claim. -/
theorem final_of_tail8 {e m : ℕ} {c X : ℚ} (he : 0 < e) (T : Multiset ℕ) (hX : 0 < X) (_hc : 0 ≤ c)
    (hT : V T ^ e ≤ c ^ m) (hW8 : 0 < W8)
    (key : W8 ^ (e * m) * c ^ (59 * m) ≤ X ^ (59 * e)) : W8 ^ m ≤ (X / V T) ^ 59 := by
  have hV := V_pos T
  have h1 : (W8 ^ m * V T ^ 59) ^ e ≤ (X ^ 59) ^ e := by
    calc (W8 ^ m * V T ^ 59) ^ e = W8 ^ (e * m) * (V T ^ e) ^ 59 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ W8 ^ (e * m) * (c ^ m) ^ 59 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW8.le _)
          exact pow_le_pow_left₀ (pow_nonneg hV.le _) hT _
      _ = W8 ^ (e * m) * c ^ (59 * m) := by rw [← pow_mul]; ring_nf
      _ ≤ X ^ (59 * e) := key
      _ = (X ^ 59) ^ e := by rw [← pow_mul]
  have h2 : W8 ^ m * V T ^ 59 ≤ X ^ 59 :=
    le_of_pow_le_pow_left₀ he.ne' (pow_nonneg hX.le _) h1
  rw [div_pow, le_div_iff₀ (pow_pos hV _)]
  exact h2

/-- Variant with a table bound `V T <= U`. -/
theorem final_of_table8 {m : ℕ} {U X : ℚ} (T : Multiset ℕ) (_hX : 0 < X)
    (hT : V T ≤ U) (hW8 : 0 < W8) (key : W8 ^ m * U ^ 59 ≤ X ^ 59) : W8 ^ m ≤ (X / V T) ^ 59 := by
  have hV := V_pos T
  have h2 : W8 ^ m * V T ^ 59 ≤ X ^ 59 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV.le hT _) (pow_nonneg hW8.le _)).trans key
  rw [div_pow, le_div_iff₀ (pow_pos hV _)]
  exact h2


def Stab8 (O P : Multiset ℕ) : Prop := P = O ∨ (1 ≤ (P - O).sum ∧ W8 ^ (P - O).sum ≤ (V O / V P) ^ 59)

theorem reduce8 {O P : Multiset ℕ} (hP : ∀ x ∈ P, 1 ≤ x) (hO : ∀ x ∈ O, 1 ≤ x) (hs : P.sum = O.sum)
    (key : ∀ A T : Multiset ℕ, A ≤ O → A ≠ 0 → T.sum = A.sum → (∀ x ∈ T, 1 ≤ x ∧ x ∉ A) →
      W8 ^ A.sum ≤ (V A / V T) ^ 59) : Stab8 O P := by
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


end S08x
