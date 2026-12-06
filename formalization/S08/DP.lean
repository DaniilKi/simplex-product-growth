import S08.Unimodal

/-!
# A verified dynamic-programming upper bound (paper Section 3, "B_F(m)")

`buildTab F M` is a *candidate* table `U(0..M)`; `table_sound` says that *any* table passing the finite check
`U 0 >= 1` and `c_d * U(m-d) <= U(m)` (for `1 <= d <= m <= M`, `d notin F`) bounds the product of every list of positive
integers avoiding `F`.  The builder is only a program that proposes the table; soundness does not depend on it.
Also the tail bounds `V(T)^14 <= c_14^{sum T}` (no 13) and `V(T)^12 <= c_12^{sum T}` (no 13, no 14) from Lemma 2.
-/

namespace S08

def stepTab (F : List ℕ) (tab : List ℚ) : List ℚ :=
  tab ++ [ (List.range tab.length).foldl
    (fun acc i =>
      if (i + 1) ∈ F then acc
      else if acc < cc (i + 1) * tab.getD (tab.length - (i + 1)) 0
        then cc (i + 1) * tab.getD (tab.length - (i + 1)) 0 else acc) 0 ]

/-- candidate table with entries `U 0, ..., U M` -/
def buildTab (F : List ℕ) (M : ℕ) : List ℚ :=
  (List.range M).foldl (fun t _ => stepTab F t) [1]

/-- the finite certificate to be checked by `decide +kernel` -/
abbrev TabOK (F : List ℕ) (M : ℕ) (tab : List ℚ) : Prop :=
  1 ≤ tab.getD 0 0 ∧
  ∀ m < M + 1, ∀ d < m + 1, 1 ≤ d → d ∉ F → cc d * tab.getD (m - d) 0 ≤ tab.getD m 0

theorem table_sound (F : List ℕ) (M : ℕ) (tab : List ℚ) (h : TabOK F M tab) :
    ∀ T : Multiset ℕ, (∀ x ∈ T, 1 ≤ x ∧ x ∉ F) → T.sum ≤ M → V T ≤ tab.getD T.sum 0 := by
  obtain ⟨h0, hstep⟩ := h
  intro T
  induction T using Multiset.induction_on with
  | empty => intro _ _; simpa using h0
  | cons x T ih =>
    intro hT hs
    rw [Multiset.sum_cons] at hs ⊢
    have hx := hT x (Multiset.mem_cons_self x T)
    have hT' : ∀ y ∈ T, 1 ≤ y ∧ y ∉ F := fun y hy => hT y (Multiset.mem_cons_of_mem hy)
    have ih' := ih hT' (by omega)
    have hstep' := hstep (x + T.sum) (by omega) x (by omega) hx.1 hx.2
    rw [V_cons]
    have : x + T.sum - x = T.sum := by omega
    rw [this] at hstep'
    calc cc x * V T ≤ cc x * tab.getD T.sum 0 := mul_le_mul_of_nonneg_left ih' (cc_pos x).le
      _ ≤ tab.getD (x + T.sum) 0 := hstep'

/-! ### tail bounds from Lemma 2 -/

theorem VT14 (T : Multiset ℕ) (h : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13) : V T ^ 14 ≤ cc 14 ^ T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    have hx := h x (Multiset.mem_cons_self x T)
    have ih' := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rw [V_cons, Multiset.sum_cons, mul_pow, pow_add]
    exact mul_le_mul (U1 hx.1 hx.2) ih' (pow_nonneg (V_pos T).le _) (pow_nonneg (cc_pos 14).le _)

theorem VT12 (T : Multiset ℕ) (h : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13 ∧ x ≠ 14) : V T ^ 12 ≤ cc 12 ^ T.sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    have hx := h x (Multiset.mem_cons_self x T)
    have ih' := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rw [V_cons, Multiset.sum_cons, mul_pow, pow_add]
    exact mul_le_mul (U2 hx.1 hx.2.1 hx.2.2) ih' (pow_nonneg (V_pos T).le _) (pow_nonneg (cc_pos 12).le _)

/-- Conversion used in every case: from `V T^e <= c^m` and a bound `Wq^(e m) c^(59 m) <= X^(59 e)` to the claim. -/
theorem final_of_tail {e m : ℕ} {c X : ℚ} (he : 0 < e) (T : Multiset ℕ) (hX : 0 < X) (_hc : 0 ≤ c)
    (hT : V T ^ e ≤ c ^ m) (hWq : 0 < Wq)
    (key : Wq ^ (e * m) * c ^ (59 * m) ≤ X ^ (59 * e)) : Wq ^ m ≤ (X / V T) ^ 59 := by
  have hV := V_pos T
  have h1 : (Wq ^ m * V T ^ 59) ^ e ≤ (X ^ 59) ^ e := by
    calc (Wq ^ m * V T ^ 59) ^ e = Wq ^ (e * m) * (V T ^ e) ^ 59 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ Wq ^ (e * m) * (c ^ m) ^ 59 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hWq.le _)
          exact pow_le_pow_left₀ (pow_nonneg hV.le _) hT _
      _ = Wq ^ (e * m) * c ^ (59 * m) := by rw [← pow_mul]; ring_nf
      _ ≤ X ^ (59 * e) := key
      _ = (X ^ 59) ^ e := by rw [← pow_mul]
  have h2 : Wq ^ m * V T ^ 59 ≤ X ^ 59 :=
    le_of_pow_le_pow_left₀ he.ne' (pow_nonneg hX.le _) h1
  rw [div_pow, le_div_iff₀ (pow_pos hV _)]
  exact h2

/-- Variant with a table bound `V T <= U`. -/
theorem final_of_table {m : ℕ} {U X : ℚ} (T : Multiset ℕ) (_hX : 0 < X)
    (hT : V T ≤ U) (hWq : 0 < Wq) (key : Wq ^ m * U ^ 59 ≤ X ^ 59) : Wq ^ m ≤ (X / V T) ^ 59 := by
  have hV := V_pos T
  have h2 : Wq ^ m * V T ^ 59 ≤ X ^ 59 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV.le hT _) (pow_nonneg hWq.le _)).trans key
  rw [div_pow, le_div_iff₀ (pow_pos hV _)]
  exact h2

theorem Wq_pos : 0 < Wq := by
  unfold Wq
  exact div_pos (mul_pos (cc_pos 11) (pow_pos (cc_pos 12) 4)) (mul_pos (cc_pos 14) (pow_pos (cc_pos 15) 3))

end S08

#print axioms S08.table_sound
#print axioms S08.final_of_tail
