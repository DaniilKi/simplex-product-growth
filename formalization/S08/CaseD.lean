import S08.Check
import S08.Cases

/-!
# Theorem 3, case n >= 100, case (d): the finite family

`A = b^u` with `T` avoiding `b` (`b in {12,14}`), and `A = 12^u 13^v` with `T` avoiding `12` and `13`.
The tables `tab14, tab12, tab1213` are literals (see `Tabs.lean`); they are re-verified here by the kernel
(`tabOK_of_check`), then `table_sound` bounds `V T`.
-/

namespace S08

theorem tab14_ok : TabOK [14] 112 tab14 := tabOK_of_check (by decide +kernel)
theorem tab12_ok : TabOK [12] 48 tab12 := tabOK_of_check (by decide +kernel)
theorem tab1213_ok : TabOK [12, 13] 155 tab1213 := tabOK_of_check (by decide +kernel)

theorem all_range {N : ℕ} {p : ℕ → Bool} (h : (List.range N).all p = true) {u : ℕ} (hu : u < N) : p u = true := by
  have := List.all_eq_true.1 h u (List.mem_range.2 hu)
  exact this

def d1Check : Bool := (List.range 9).all fun u =>
  decide (u = 0) || decide (Wq ^ (14 * u) * (tab14.getD (14 * u) 0) ^ 59 ≤ (cc 14 ^ u) ^ 59)
def d2Check : Bool := (List.range 5).all fun u =>
  decide (u = 0) || decide (Wq ^ (12 * u) * (tab12.getD (12 * u) 0) ^ 59 ≤ (cc 12 ^ u) ^ 59)
def d3Check : Bool := (List.range 5).all fun u => (List.range 14).all fun v =>
  decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * u) ||
    decide (Wq ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ 59 ≤ (cc 12 ^ u * cc 13 ^ v) ^ 59)

theorem d1Check_true : d1Check = true := by decide +kernel
theorem d2Check_true : d2Check = true := by decide +kernel
theorem d3Check_true : d3Check = true := by decide +kernel

theorem caseD1 {u : ℕ} (hu1 : 1 ≤ u) (hu8 : u ≤ 8) (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 14)
    (hm : T.sum = 14 * u) : Wq ^ (14 * u) ≤ (cc 14 ^ u / V T) ^ 59 := by
  have hb := table_sound [14] 112 tab14 tab14_ok T
    (fun x hx => ⟨(hT x hx).1, by simpa using (hT x hx).2⟩) (by omega)
  rw [hm] at hb
  have h := all_range d1Check_true (u := u) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact final_of_table T (pow_pos (cc_pos 14) _) hb Wq_pos h

theorem caseD2 {u : ℕ} (hu1 : 1 ≤ u) (hu4 : u ≤ 4) (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 12)
    (hm : T.sum = 12 * u) : Wq ^ (12 * u) ≤ (cc 12 ^ u / V T) ^ 59 := by
  have hb := table_sound [12] 48 tab12 tab12_ok T
    (fun x hx => ⟨(hT x hx).1, by simpa using (hT x hx).2⟩) (by omega)
  rw [hm] at hb
  have h := all_range d2Check_true (u := u) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · exact final_of_table T (pow_pos (cc_pos 12) _) hb Wq_pos h

theorem caseD3 {u v : ℕ} (hu1 : 1 ≤ u) (hu4 : u ≤ 4) (hv1 : 1 ≤ v) (hv : v + 2 * u < 14)
    (T : Multiset ℕ) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ≠ 12 ∧ x ≠ 13)
    (hm : T.sum = 12 * u + 13 * v) : Wq ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  have hb := table_sound [12, 13] 155 tab1213 tab1213_ok T
    (fun x hx => ⟨(hT x hx).1, by
      have := hT x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega⟩) (by omega)
  rw [hm] at hb
  have h := all_range (u := u) (p := fun u => (List.range 14).all fun v =>
    decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * u) ||
      decide (Wq ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ 59 ≤ (cc 12 ^ u * cc 13 ^ v) ^ 59))
    d3Check_true (by omega)
  have h2 := all_range (p := fun v =>
    decide (u = 0) || decide (v = 0) || decide (14 ≤ v + 2 * u) ||
      decide (Wq ^ (12 * u + 13 * v) * (tab1213.getD (12 * u + 13 * v) 0) ^ 59 ≤ (cc 12 ^ u * cc 13 ^ v) ^ 59))
    h (u := v) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ((h | h) | h) | h
  · omega
  · omega
  · omega
  · exact final_of_table T (mul_pos (pow_pos (cc_pos 12) _) (pow_pos (cc_pos 13) _)) hb Wq_pos h

end S08

#print axioms S08.caseD1
#print axioms S08.caseD2
#print axioms S08.caseD3
