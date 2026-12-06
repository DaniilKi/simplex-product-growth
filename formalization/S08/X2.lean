import S08.X1

/-!
# Strong Theorem 3, case n >= 100 (constant `8 kappa`): cases (a)-(d) and assembly
Same as `S08.Cases`, `S08.CaseD`, `S08.Big` with `Wq` replaced by `W8 = Wq^8`; all kernel comparisons re-checked.
-/

namespace S08x
open S08
open Multiset

/-- case (a): exponent form of `gamma_13 = 0 < gamma_14`-type loss: `W8^182 c14^767 <= c13^826`. -/
theorem Ka8 : W8 ^ 182 * cc 14 ^ 767 ≤ cc 13 ^ 826 := by decide +kernel
theorem Kb18 : W8 ^ 168 * cc 12 ^ 826 ≤ cc 14 ^ 708 := by decide +kernel
theorem Kb28 : W8 ^ 156 * cc 12 ^ 767 ≤ cc 13 ^ 708 := by decide +kernel
theorem Kc08 : cc 12 ^ 826 ≤ W8 ^ 168 * cc 14 ^ 708 := by decide +kernel
theorem Kc18 : (W8 ^ 168 * cc 14 ^ 708) ^ 1 * (W8 ^ 182 * cc 14 ^ 767) ^ 12 ≤ (cc 12 ^ 826) ^ 1 * (cc 13 ^ 826) ^ 12 := by
  decide +kernel
theorem Kc28 : (W8 ^ 168 * cc 14 ^ 708) ^ 2 * (W8 ^ 182 * cc 14 ^ 767) ^ 10 ≤ (cc 12 ^ 826) ^ 2 * (cc 13 ^ 826) ^ 10 := by
  decide +kernel
theorem Kc38 : (W8 ^ 168 * cc 14 ^ 708) ^ 3 * (W8 ^ 182 * cc 14 ^ 767) ^ 8 ≤ (cc 12 ^ 826) ^ 3 * (cc 13 ^ 826) ^ 8 := by
  decide +kernel
theorem Kc48 : (W8 ^ 168 * cc 14 ^ 708) ^ 4 * (W8 ^ 182 * cc 14 ^ 767) ^ 6 ≤ (cc 12 ^ 826) ^ 4 * (cc 13 ^ 826) ^ 6 := by
  decide +kernel

/-! ### the case lemmas -/


/-- Case (a): `A = 13^v`, `v >= 1`, `T` has no 13. -/
theorem caseA8 {v : ℕ} (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13) (hm : T.sum = 13 * v) :
    W8 ^ (13 * v) ≤ (cc 13 ^ v / V T) ^ 59 := by
  have hX : 0 < cc 13 ^ v := pow_pos (cc_pos 13) _
  refine final_of_tail8 (e := 14) (c := cc 14) (by norm_num) T hX (cc_pos 14).le ?_ W8_pos ?_
  · have := VT14 T hT; rwa [hm] at this
  · have h : (W8 ^ 182 * cc 14 ^ 767) ^ v ≤ (cc 13 ^ 826) ^ v := pow_le_pow_left₀ (by have := W8_pos; have := cc_pos 14; positivity) Ka8 v
    calc W8 ^ (14 * (13 * v)) * cc 14 ^ (59 * (13 * v)) = (W8 ^ 182 * cc 14 ^ 767) ^ v := by ring
      _ ≤ (cc 13 ^ 826) ^ v := h
      _ = (cc 13 ^ v) ^ (59 * 14) := by ring

/-- Case (b): `A = 14^u 13^v`, `T` has neither 13 nor 14. -/
theorem caseB8 {u v : ℕ} (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13 ∧ x ≠ 14) (hm : T.sum = 14 * u + 13 * v) :
    W8 ^ (14 * u + 13 * v) ≤ ((cc 14 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  have hX : 0 < cc 14 ^ u * cc 13 ^ v := mul_pos (pow_pos (cc_pos 14) _) (pow_pos (cc_pos 13) _)
  have hW := W8_pos
  refine final_of_tail8 (e := 12) (c := cc 12) (by norm_num) T hX (cc_pos 12).le ?_ W8_pos ?_
  · have := VT12 T hT; rwa [hm] at this
  · have h1 : (W8 ^ 168 * cc 12 ^ 826) ^ u ≤ (cc 14 ^ 708) ^ u :=
      pow_le_pow_left₀ (by have := cc_pos 12; positivity) Kb18 u
    have h2 : (W8 ^ 156 * cc 12 ^ 767) ^ v ≤ (cc 13 ^ 708) ^ v :=
      pow_le_pow_left₀ (by have := cc_pos 12; positivity) Kb28 v
    calc W8 ^ (12 * (14 * u + 13 * v)) * cc 12 ^ (59 * (14 * u + 13 * v))
        = (W8 ^ 168 * cc 12 ^ 826) ^ u * (W8 ^ 156 * cc 12 ^ 767) ^ v := by ring
      _ ≤ (cc 14 ^ 708) ^ u * (cc 13 ^ 708) ^ v :=
          mul_le_mul h1 h2 (by have := cc_pos 12; positivity) (by have := cc_pos 14; positivity)
      _ = (cc 14 ^ u * cc 13 ^ v) ^ (59 * 12) := by ring

/-- Case (c): `A = 12^u 13^v` with `1 <= u <= a <= 4` and `v >= 14 - 2a`; `T` has no 13. -/
theorem caseC8 {a u v : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hu : u ≤ a) (hv : 14 - 2 * a ≤ v)
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 13) (hm : T.sum = 12 * u + 13 * v) :
    W8 ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  have hX : 0 < cc 12 ^ u * cc 13 ^ v := mul_pos (pow_pos (cc_pos 12) _) (pow_pos (cc_pos 13) _)
  have hW := W8_pos
  have h12 := cc_pos 12
  have h13 := cc_pos 13
  have h14 := cc_pos 14
  have hc : (W8 ^ 168 * cc 14 ^ 708) ^ a * (W8 ^ 182 * cc 14 ^ 767) ^ (14 - 2 * a)
      ≤ (cc 12 ^ 826) ^ a * (cc 13 ^ 826) ^ (14 - 2 * a) := by
    interval_cases a
    · exact Kc18
    · exact Kc28
    · exact Kc38
    · exact Kc48
  have key := lin_ineq (p := W8 ^ 168 * cc 14 ^ 708) (r := cc 12 ^ 826) (p' := W8 ^ 182 * cc 14 ^ 767)
    (r' := cc 13 ^ 826) (by positivity) (by positivity) Kc08 (by positivity) Ka8 hu hv hc
  refine final_of_tail8 (e := 14) (c := cc 14) (by norm_num) T hX (cc_pos 14).le ?_ W8_pos ?_
  · have := VT14 T hT; rwa [hm] at this
  · calc W8 ^ (14 * (12 * u + 13 * v)) * cc 14 ^ (59 * (12 * u + 13 * v))
        = (W8 ^ 168 * cc 14 ^ 708) ^ u * (W8 ^ 182 * cc 14 ^ 767) ^ v := by ring
      _ ≤ (cc 12 ^ 826) ^ u * (cc 13 ^ 826) ^ v := key
      _ = (cc 12 ^ u * cc 13 ^ v) ^ (59 * 14) := by ring

def d1Check8 : Bool := (List.range 9).all fun u =>
  decide (u = 0) || decide (W8 ^ (14 * u) * (tab14.getD (14 * u) 0) ^ 59 ≤ (cc 14 ^ u) ^ 59)
def d2Check8 : Bool := (List.range 5).all fun u =>
  decide (u = 0) || decide (W8 ^ (12 * u) * (tab12.getD (12 * u) 0) ^ 59 ≤ (cc 12 ^ u) ^ 59)
def d3Check8 : Bool := (List.range 5).all fun u => (List.range 14).all fun v =>
  decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * u) ||
    decide (W8 ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ 59 ≤ (cc 12 ^ u * cc 13 ^ v) ^ 59)

theorem d1Check_true8 : d1Check8 = true := by decide +kernel
theorem d2Check_true8 : d2Check8 = true := by decide +kernel
theorem d3Check_true8 : d3Check8 = true := by decide +kernel

theorem caseD18 {u : ℕ} (hu1 : 1 ≤ u) (hu8 : u ≤ 8) (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 14)
    (hm : T.sum = 14 * u) : W8 ^ (14 * u) ≤ (cc 14 ^ u / V T) ^ 59 := by
  have hb := table_sound [14] 112 tab14 tab14_ok T
    (fun x hx => ⟨(hT x hx).1, by simpa using (hT x hx).2⟩) (by omega)
  rw [hm] at hb
  have h := all_range d1Check_true8 (u := u) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact final_of_table8 T (pow_pos (cc_pos 14) _) hb W8_pos h

theorem caseD28 {u : ℕ} (hu1 : 1 ≤ u) (hu4 : u ≤ 4) (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 12)
    (hm : T.sum = 12 * u) : W8 ^ (12 * u) ≤ (cc 12 ^ u / V T) ^ 59 := by
  have hb := table_sound [12] 48 tab12 tab12_ok T
    (fun x hx => ⟨(hT x hx).1, by simpa using (hT x hx).2⟩) (by omega)
  rw [hm] at hb
  have h := all_range d2Check_true8 (u := u) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact final_of_table8 T (pow_pos (cc_pos 12) _) hb W8_pos h

theorem caseD38 {u v : ℕ} (hu1 : 1 ≤ u) (hu4 : u ≤ 4) (hv1 : 1 ≤ v) (hv : v + 2 * u < 14)
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 12 ∧ x ≠ 13)
    (hm : T.sum = 12 * u + 13 * v) : W8 ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  have hb := table_sound [12, 13] 155 tab1213 tab1213_ok T
    (fun x hx => ⟨(hT x hx).1, by
      have := hT x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega⟩) (by omega)
  rw [hm] at hb
  have h := all_range (u := u) (p := fun u => (List.range 14).all fun v =>
    decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * u) ||
      decide (W8 ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ 59 ≤ (cc 12 ^ u * cc 13 ^ v) ^ 59))
    d3Check_true8 (by omega)
  have h2 := all_range (p := fun v =>
    decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * u) ||
      decide (W8 ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ 59 ≤ (cc 12 ^ u * cc 13 ^ v) ^ 59))
    h (u := v) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ((h | h) | h) | h
  · omega
  · omega
  · omega
  · exact final_of_table8 T (mul_pos (pow_pos (cc_pos 12) _) (pow_pos (cc_pos 13) _)) hb W8_pos h

/-- `b = 14`: `A = 14^u 13^v` with `u <= 8`. -/
theorem core148 {u v : ℕ} (hu : u ≤ 8) (hne : 1 ≤ u ∨ 1 ≤ v) (T : Multiset ℕ)
    (hT : ∀ x ∈ T, 1 ≤ x ∧ (u ≠ 0 → x ≠ 14) ∧ (v ≠ 0 → x ≠ 13)) (hm : T.sum = 14 * u + 13 * v) :
    W8 ^ (14 * u + 13 * v) ≤ ((cc 14 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  by_cases hu0 : u = 0
  · subst hu0
    have hv : 1 ≤ v := by omega
    have := caseA8 (v := v) T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 (by omega)⟩) (by omega)
    simpa using this
  · by_cases hv0 : v = 0
    · subst hv0
      have := caseD18 (u := u) (by omega) hu T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0⟩) (by omega)
      simpa using this
    · exact caseB8 T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 hv0, (hT x hx).2.1 hu0⟩) hm

/-- `b = 12`: `A = 12^u 13^v` with `u <= a`, `a = 13 - s in {1,..,4}`. -/
theorem core128 {a u v : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hu : u ≤ a) (hne : 1 ≤ u ∨ 1 ≤ v) (T : Multiset ℕ)
    (hT : ∀ x ∈ T, 1 ≤ x ∧ (u ≠ 0 → x ≠ 12) ∧ (v ≠ 0 → x ≠ 13)) (hm : T.sum = 12 * u + 13 * v) :
    W8 ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  by_cases hu0 : u = 0
  · subst hu0
    have hv : 1 ≤ v := by omega
    have := caseA8 (v := v) T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 (by omega)⟩) (by omega)
    simpa using this
  · by_cases hv0 : v = 0
    · subst hv0
      have := caseD28 (u := u) (by omega) (by omega) T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0⟩) (by omega)
      simpa using this
    · by_cases hv14 : 14 - 2 * a ≤ v
      · exact caseC8 ha1 ha4 hu hv14 T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 hv0⟩) hm
      · exact caseD38 (by omega) (by omega) (by omega) (by omega) T
          (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0, (hT x hx).2.2 hv0⟩) hm

theorem big_key8 {n : ℕ} (hn : 100 ≤ n) (A T : Multiset ℕ) (hA : A ≤ Ogen n) (hA0 : A ≠ 0)
    (hs : T.sum = A.sum) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ∉ A) : W8 ^ A.sum ≤ (V A / V T) ^ 59 := by
  unfold Ogen at hA
  split_ifs at hA with h
  · obtain ⟨u, v, hu, hv, hAeq⟩ := decomp2 (b := 14) (c := 13) (by norm_num) rfl hA
    have hne : 1 ≤ u ∨ 1 ≤ v := by
      by_contra hc
      apply hA0
      have : u = 0 := by omega
      have : v = 0 := by omega
      subst_vars; simp
    rw [hAeq] at hs hT ⊢
    rw [sum_A, V_A] at *
    exact core148 (by omega) hne T (fun x hx => ⟨(hT x hx).1, fun hu0 hx14 => (hT x hx).2 (mem_A.2 (Or.inl ⟨hu0, hx14⟩)),
      fun hv0 hx13 => (hT x hx).2 (mem_A.2 (Or.inr ⟨hv0, hx13⟩))⟩) hs
  · obtain ⟨u, v, hu, hv, hAeq⟩ := decomp2 (b := 12) (c := 13) (by norm_num) rfl hA
    have hne : 1 ≤ u ∨ 1 ≤ v := by
      by_contra hc
      apply hA0
      have : u = 0 := by omega
      have : v = 0 := by omega
      subst_vars; simp
    rw [hAeq] at hs hT ⊢
    rw [sum_A, V_A] at *
    exact core128 (a := 13 - n % 13) (by omega) (by omega) hu hne T (fun x hx => ⟨(hT x hx).1, fun hu0 hx14 => (hT x hx).2 (mem_A.2 (Or.inl ⟨hu0, hx14⟩)),
      fun hv0 hx13 => (hT x hx).2 (mem_A.2 (Or.inr ⟨hv0, hx13⟩))⟩) hs


end S08x

#print axioms S08x.big_key8
