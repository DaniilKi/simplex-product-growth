import S08.Big

/-!
# Theorem 3' (per-residue constants), part 1: the proof of Theorem 3 with generic constants

`S08.Final`, `S08.Big`, `S08.CaseD` prove, for `n >= 100`, `Wq ^ A.sum <= (V A / V T) ^ 59`.  Here the same case analysis
(cases (a), (b), (c), (d) of Section 3) is done for an arbitrary rational `R > 0` and an arbitrary exponent `E`: the
statement is `R ^ A.sum <= (V A / V T) ^ E` (that is `log(V A / V T) >= (log R / E) * A.sum`), and the numerical
facts needed are *hypotheses* (the comparisons `Ka, Kb1, Kb2, Kc0, Kc_a` and the case (d) table checks `d1c, d2c, d3c`),
which `Res2.lean` verifies by the kernel for the seven residue constants of Theorem 3'.  Definitions reused from
`S08`: `cc`, `V`, `Ogen`, the tables `tab14, tab12, tab1213`, `table_sound`, `VT14`, `VT12`, `lin_ineq`, `decomp2`.

Trust boundary as in `Basic.lean`: `V` is the rational product of the `c_d`; no geometry is modelled.
-/

namespace S08r
open S08 Multiset

/-- `R^m <= (X / V T)^E` from `V T^e <= c^m` and `R^(e m) c^(E m) <= X^(E e)`. -/
theorem final_of_tail_g {E e m : ℕ} {c X R : ℚ} (he : 0 < e) (T : Multiset ℕ) (hX : 0 < X)
    (hT : V T ^ e ≤ c ^ m) (hR : 0 < R)
    (key : R ^ (e * m) * c ^ (E * m) ≤ X ^ (E * e)) : R ^ m ≤ (X / V T) ^ E := by
  have hV := V_pos T
  have h1 : (R ^ m * V T ^ E) ^ e ≤ (X ^ E) ^ e := by
    calc (R ^ m * V T ^ E) ^ e = R ^ (e * m) * (V T ^ e) ^ E := by ring
      _ ≤ R ^ (e * m) * (c ^ m) ^ E := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hR.le _)
          exact pow_le_pow_left₀ (pow_nonneg hV.le _) hT _
      _ = R ^ (e * m) * c ^ (E * m) := by ring
      _ ≤ X ^ (E * e) := key
      _ = (X ^ E) ^ e := by ring
  have h2 : R ^ m * V T ^ E ≤ X ^ E :=
    le_of_pow_le_pow_left₀ he.ne' (pow_nonneg hX.le _) h1
  rw [div_pow, le_div_iff₀ (pow_pos hV _)]
  exact h2

/-- Variant with a table bound `V T <= U`. -/
theorem final_of_table_g {E m : ℕ} {U X R : ℚ} (T : Multiset ℕ)
    (hT : V T ≤ U) (hR : 0 < R) (key : R ^ m * U ^ E ≤ X ^ E) : R ^ m ≤ (X / V T) ^ E := by
  have hV := V_pos T
  have h2 : R ^ m * V T ^ E ≤ X ^ E :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV.le hT _) (pow_nonneg hR.le _)).trans key
  rw [div_pow, le_div_iff₀ (pow_pos hV _)]
  exact h2

/-! ### Reduction (cancellation), generic constants -/

def StabG (R : ℚ) (E : ℕ) (O P : Multiset ℕ) : Prop :=
  P = O ∨ (1 ≤ (P - O).sum ∧ R ^ (P - O).sum ≤ (V O / V P) ^ E)

theorem reduce_g {R : ℚ} {E : ℕ} {O P : Multiset ℕ} (hP : ∀ x ∈ P, 1 ≤ x) (hO : ∀ x ∈ O, 1 ≤ x) (hs : P.sum = O.sum)
    (key : ∀ A T : Multiset ℕ, A ≤ O → A ≠ 0 → T.sum = A.sum → (∀ x ∈ T, 1 ≤ x ∧ x ∉ A) →
      R ^ A.sum ≤ (V A / V T) ^ E) : StabG R E O P := by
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

/-! ### Cases (a), (b), (c) with generic constants -/

/-- Case (a): `A = 13^v`, `T` has no 13. Needs `R^182 c14^(13E) <= c13^(14E)`. -/
theorem caseA_g {R : ℚ} {E v : ℕ} (hR : 0 < R)
    (Ka : R ^ 182 * cc 14 ^ (13 * E) ≤ cc 13 ^ (14 * E))
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13) (hm : T.sum = 13 * v) :
    R ^ (13 * v) ≤ (cc 13 ^ v / V T) ^ E := by
  have hX : 0 < cc 13 ^ v := pow_pos (cc_pos 13) _
  refine final_of_tail_g (e := 14) (c := cc 14) (by norm_num) T hX ?_ hR ?_
  · have := VT14 T hT; rwa [hm] at this
  · have h : (R ^ 182 * cc 14 ^ (13 * E)) ^ v ≤ (cc 13 ^ (14 * E)) ^ v :=
      pow_le_pow_left₀ (by have := cc_pos 14; positivity) Ka v
    calc R ^ (14 * (13 * v)) * cc 14 ^ (E * (13 * v)) = (R ^ 182 * cc 14 ^ (13 * E)) ^ v := by ring
      _ ≤ (cc 13 ^ (14 * E)) ^ v := h
      _ = (cc 13 ^ v) ^ (E * 14) := by ring

/-- Case (b): `A = 14^u 13^v`, `T` has neither 13 nor 14. -/
theorem caseB_g {R : ℚ} {E u v : ℕ} (hR : 0 < R)
    (Kb1 : R ^ 168 * cc 12 ^ (14 * E) ≤ cc 14 ^ (12 * E))
    (Kb2 : R ^ 156 * cc 12 ^ (13 * E) ≤ cc 13 ^ (12 * E))
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13 ∧ x ≠ 14) (hm : T.sum = 14 * u + 13 * v) :
    R ^ (14 * u + 13 * v) ≤ ((cc 14 ^ u * cc 13 ^ v) / V T) ^ E := by
  have hX : 0 < cc 14 ^ u * cc 13 ^ v := mul_pos (pow_pos (cc_pos 14) _) (pow_pos (cc_pos 13) _)
  refine final_of_tail_g (e := 12) (c := cc 12) (by norm_num) T hX ?_ hR ?_
  · have := VT12 T hT; rwa [hm] at this
  · have h1 : (R ^ 168 * cc 12 ^ (14 * E)) ^ u ≤ (cc 14 ^ (12 * E)) ^ u :=
      pow_le_pow_left₀ (by have := cc_pos 12; positivity) Kb1 u
    have h2 : (R ^ 156 * cc 12 ^ (13 * E)) ^ v ≤ (cc 13 ^ (12 * E)) ^ v :=
      pow_le_pow_left₀ (by have := cc_pos 12; positivity) Kb2 v
    calc R ^ (12 * (14 * u + 13 * v)) * cc 12 ^ (E * (14 * u + 13 * v))
        = (R ^ 168 * cc 12 ^ (14 * E)) ^ u * (R ^ 156 * cc 12 ^ (13 * E)) ^ v := by ring
      _ ≤ (cc 14 ^ (12 * E)) ^ u * (cc 13 ^ (12 * E)) ^ v :=
          mul_le_mul h1 h2 (by have := cc_pos 12; positivity) (by have := cc_pos 14; positivity)
      _ = (cc 14 ^ u * cc 13 ^ v) ^ (E * 12) := by ring

/-- Case (c): `A = 12^u 13^v`, `1 <= u <= a`, `v >= 14 - 2a`; `T` has no 13. -/
theorem caseC_g {R : ℚ} {E a u v : ℕ} (hR : 0 < R) (hu : u ≤ a) (hv : 14 - 2 * a ≤ v)
    (Ka : R ^ 182 * cc 14 ^ (13 * E) ≤ cc 13 ^ (14 * E))
    (Kc0 : cc 12 ^ (14 * E) ≤ R ^ 168 * cc 14 ^ (12 * E))
    (hc : (R ^ 168 * cc 14 ^ (12 * E)) ^ a * (R ^ 182 * cc 14 ^ (13 * E)) ^ (14 - 2 * a)
      ≤ (cc 12 ^ (14 * E)) ^ a * (cc 13 ^ (14 * E)) ^ (14 - 2 * a))
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13) (hm : T.sum = 12 * u + 13 * v) :
    R ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ E := by
  have hX : 0 < cc 12 ^ u * cc 13 ^ v := mul_pos (pow_pos (cc_pos 12) _) (pow_pos (cc_pos 13) _)
  have h12 := cc_pos 12
  have h13 := cc_pos 13
  have h14 := cc_pos 14
  have key := lin_ineq (p := R ^ 168 * cc 14 ^ (12 * E)) (r := cc 12 ^ (14 * E)) (p' := R ^ 182 * cc 14 ^ (13 * E))
    (r' := cc 13 ^ (14 * E)) (by positivity) (by positivity) Kc0 (by positivity) Ka hu hv hc
  refine final_of_tail_g (e := 14) (c := cc 14) (by norm_num) T hX ?_ hR ?_
  · have := VT14 T hT; rwa [hm] at this
  · calc R ^ (14 * (12 * u + 13 * v)) * cc 14 ^ (E * (12 * u + 13 * v))
        = (R ^ 168 * cc 14 ^ (12 * E)) ^ u * (R ^ 182 * cc 14 ^ (13 * E)) ^ v := by ring
      _ ≤ (cc 12 ^ (14 * E)) ^ u * (cc 13 ^ (14 * E)) ^ v := key
      _ = (cc 12 ^ u * cc 13 ^ v) ^ (E * 14) := by ring

/-! ### Case (d): finite families, checked against the literal DP tables -/

def d1c (R : ℚ) (E a : ℕ) : Bool := (List.range (a + 1)).all fun u =>
  decide (u = 0) || decide (R ^ (14 * u) * (tab14.getD (14 * u) 0) ^ E ≤ (cc 14 ^ u) ^ E)
def d2c (R : ℚ) (E a : ℕ) : Bool := (List.range (a + 1)).all fun u =>
  decide (u = 0) || decide (R ^ (12 * u) * (tab12.getD (12 * u) 0) ^ E ≤ (cc 12 ^ u) ^ E)
def d3c (R : ℚ) (E a : ℕ) : Bool := (List.range (a + 1)).all fun u => (List.range 14).all fun v =>
  decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * a) ||
    decide (R ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ E ≤ (cc 12 ^ u * cc 13 ^ v) ^ E)

theorem caseD1_g {R : ℚ} {E a u : ℕ} (hR : 0 < R) (hc : d1c R E a = true) (hu1 : 1 ≤ u) (hua : u ≤ a) (ha8 : a ≤ 8)
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 14) (hm : T.sum = 14 * u) :
    R ^ (14 * u) ≤ (cc 14 ^ u / V T) ^ E := by
  have hb := table_sound [14] 112 tab14 tab14_ok T
    (fun x hx => ⟨(hT x hx).1, by simpa using (hT x hx).2⟩) (by omega)
  rw [hm] at hb
  have h := all_range hc (u := u) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact final_of_table_g T hb hR h

theorem caseD2_g {R : ℚ} {E a u : ℕ} (hR : 0 < R) (hc : d2c R E a = true) (hu1 : 1 ≤ u) (hua : u ≤ a) (ha4 : a ≤ 4)
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 12) (hm : T.sum = 12 * u) :
    R ^ (12 * u) ≤ (cc 12 ^ u / V T) ^ E := by
  have hb := table_sound [12] 48 tab12 tab12_ok T
    (fun x hx => ⟨(hT x hx).1, by simpa using (hT x hx).2⟩) (by omega)
  rw [hm] at hb
  have h := all_range hc (u := u) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact final_of_table_g T hb hR h

theorem caseD3_g {R : ℚ} {E a u v : ℕ} (hR : 0 < R) (hc : d3c R E a = true) (hu1 : 1 ≤ u) (hua : u ≤ a) (ha4 : a ≤ 4)
    (hv1 : 1 ≤ v) (hv : v + 2 * a < 14)
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 12 ∧ x ≠ 13)
    (hm : T.sum = 12 * u + 13 * v) :
    R ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ E := by
  have hb := table_sound [12, 13] 155 tab1213 tab1213_ok T
    (fun x hx => ⟨(hT x hx).1, by
      have := hT x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega⟩) (by omega)
  rw [hm] at hb
  have h := all_range (u := u) (p := fun u => (List.range 14).all fun v =>
    decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * a) ||
      decide (R ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ E ≤ (cc 12 ^ u * cc 13 ^ v) ^ E))
    hc (by omega)
  have h2 := all_range (p := fun v =>
    decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * a) ||
      decide (R ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ E ≤ (cc 12 ^ u * cc 13 ^ v) ^ E))
    h (u := v) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ((h | h) | h) | h
  · omega
  · omega
  · omega
  · exact final_of_table_g T hb hR h

/-! ### Assembly for one residue class -/

theorem core14_g {R : ℚ} {E a u v : ℕ} (hR : 0 < R) (ha8 : a ≤ 8) (hu : u ≤ a) (hne : 1 ≤ u ∨ 1 ≤ v)
    (Ka : R ^ 182 * cc 14 ^ (13 * E) ≤ cc 13 ^ (14 * E))
    (Kb1 : R ^ 168 * cc 12 ^ (14 * E) ≤ cc 14 ^ (12 * E))
    (Kb2 : R ^ 156 * cc 12 ^ (13 * E) ≤ cc 13 ^ (12 * E))
    (hd1 : d1c R E a = true) (T : Multiset ℕ)
    (hT : ∀ x ∈ T, 1 ≤ x ∧ (u ≠ 0 → x ≠ 14) ∧ (v ≠ 0 → x ≠ 13)) (hm : T.sum = 14 * u + 13 * v) :
    R ^ (14 * u + 13 * v) ≤ ((cc 14 ^ u * cc 13 ^ v) / V T) ^ E := by
  by_cases hu0 : u = 0
  · subst hu0
    have hv : 1 ≤ v := by omega
    have := caseA_g (v := v) hR Ka T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 (by omega)⟩) (by omega)
    simpa using this
  · by_cases hv0 : v = 0
    · subst hv0
      have := caseD1_g (u := u) hR hd1 (by omega) hu ha8 T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0⟩) (by omega)
      simpa using this
    · exact caseB_g hR Kb1 Kb2 T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 hv0, (hT x hx).2.1 hu0⟩) hm

theorem core12_g {R : ℚ} {E a u v : ℕ} (hR : 0 < R) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hu : u ≤ a) (hne : 1 ≤ u ∨ 1 ≤ v)
    (Ka : R ^ 182 * cc 14 ^ (13 * E) ≤ cc 13 ^ (14 * E))
    (Kc0 : cc 12 ^ (14 * E) ≤ R ^ 168 * cc 14 ^ (12 * E))
    (hc : (R ^ 168 * cc 14 ^ (12 * E)) ^ a * (R ^ 182 * cc 14 ^ (13 * E)) ^ (14 - 2 * a)
      ≤ (cc 12 ^ (14 * E)) ^ a * (cc 13 ^ (14 * E)) ^ (14 - 2 * a))
    (hd2 : d2c R E a = true) (hd3 : d3c R E a = true) (T : Multiset ℕ)
    (hT : ∀ x ∈ T, 1 ≤ x ∧ (u ≠ 0 → x ≠ 12) ∧ (v ≠ 0 → x ≠ 13)) (hm : T.sum = 12 * u + 13 * v) :
    R ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ E := by
  by_cases hu0 : u = 0
  · subst hu0
    have hv : 1 ≤ v := by omega
    have := caseA_g (v := v) hR Ka T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 (by omega)⟩) (by omega)
    simpa using this
  · by_cases hv0 : v = 0
    · subst hv0
      have := caseD2_g (u := u) hR hd2 (by omega) hu ha4 T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0⟩) (by omega)
      simpa using this
    · by_cases hv14 : 14 - 2 * a ≤ v
      · exact caseC_g hR hu hv14 Ka Kc0 hc T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 hv0⟩) hm
      · exact caseD3_g hR hd3 (by omega) hu ha4 (by omega) (by omega) T
          (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0, (hT x hx).2.2 hv0⟩) hm

/-- `n >= 100`, residue `s = n mod 13 <= 8`: all sub-multisets of `Ogen n = 14^s 13^(q-s)`. -/
theorem big14_g {R : ℚ} {E n : ℕ} (hR : 0 < R) (hn : 100 ≤ n) (hs8 : n % 13 ≤ 8)
    (Ka : R ^ 182 * cc 14 ^ (13 * E) ≤ cc 13 ^ (14 * E))
    (Kb1 : R ^ 168 * cc 12 ^ (14 * E) ≤ cc 14 ^ (12 * E))
    (Kb2 : R ^ 156 * cc 12 ^ (13 * E) ≤ cc 13 ^ (12 * E))
    (hd1 : d1c R E (n % 13) = true) (A T : Multiset ℕ) (hA : A ≤ Ogen n) (hA0 : A ≠ 0)
    (hs : T.sum = A.sum) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ∉ A) : R ^ A.sum ≤ (V A / V T) ^ E := by
  have hO : Ogen n = replicate (n % 13) 14 + replicate (n / 13 - n % 13) 13 := by
    unfold Ogen; rw [if_pos hs8]
  rw [hO] at hA
  obtain ⟨u, v, hu, hv, hAeq⟩ := decomp2 (b := 14) (c := 13) (by norm_num) rfl hA
  have hne : 1 ≤ u ∨ 1 ≤ v := by
    by_contra hc
    apply hA0
    have : u = 0 := by omega
    have : v = 0 := by omega
    subst_vars; simp
  rw [hAeq] at hs hT ⊢
  rw [sum_A, V_A] at *
  exact core14_g hR hs8 hu hne Ka Kb1 Kb2 hd1 T (fun x hx => ⟨(hT x hx).1, fun hu0 hx14 => (hT x hx).2 (mem_A.2 (Or.inl ⟨hu0, hx14⟩)),
    fun hv0 hx13 => (hT x hx).2 (mem_A.2 (Or.inr ⟨hv0, hx13⟩))⟩) hs

/-- `n >= 100`, residue `s = n mod 13 >= 9`: all sub-multisets of `Ogen n = 12^(13-s) 13^(q+s-12)`. -/
theorem big12_g {R : ℚ} {E n : ℕ} (hR : 0 < R) (hn : 100 ≤ n) (hs9 : 9 ≤ n % 13)
    (Ka : R ^ 182 * cc 14 ^ (13 * E) ≤ cc 13 ^ (14 * E))
    (Kc0 : cc 12 ^ (14 * E) ≤ R ^ 168 * cc 14 ^ (12 * E))
    (hc : (R ^ 168 * cc 14 ^ (12 * E)) ^ (13 - n % 13) * (R ^ 182 * cc 14 ^ (13 * E)) ^ (14 - 2 * (13 - n % 13))
      ≤ (cc 12 ^ (14 * E)) ^ (13 - n % 13) * (cc 13 ^ (14 * E)) ^ (14 - 2 * (13 - n % 13)))
    (hd2 : d2c R E (13 - n % 13) = true) (hd3 : d3c R E (13 - n % 13) = true)
    (A T : Multiset ℕ) (hA : A ≤ Ogen n) (hA0 : A ≠ 0)
    (hs : T.sum = A.sum) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ∉ A) : R ^ A.sum ≤ (V A / V T) ^ E := by
  have hO : Ogen n = replicate (13 - n % 13) 12 + replicate (n / 13 + n % 13 - 12) 13 := by
    unfold Ogen; rw [if_neg (by omega)]
  rw [hO] at hA
  obtain ⟨u, v, hu, hv, hAeq⟩ := decomp2 (b := 12) (c := 13) (by norm_num) rfl hA
  have hne : 1 ≤ u ∨ 1 ≤ v := by
    by_contra hc'
    apply hA0
    have : u = 0 := by omega
    have : v = 0 := by omega
    subst_vars; simp
  rw [hAeq] at hs hT ⊢
  rw [sum_A, V_A] at *
  exact core12_g hR (a := 13 - n % 13) (by omega) (by omega) hu hne Ka Kc0 hc hd2 hd3 T
    (fun x hx => ⟨(hT x hx).1, fun hu0 hx12 => (hT x hx).2 (mem_A.2 (Or.inl ⟨hu0, hx12⟩)),
      fun hv0 hx13 => (hT x hx).2 (mem_A.2 (Or.inr ⟨hv0, hx13⟩))⟩) hs

end S08r
