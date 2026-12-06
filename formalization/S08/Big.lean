import S08.CaseD
import S08.Reduce

/-!
# Theorem 3, case n >= 100: assembly of the cases (a)-(d)

`Ogen n` is the residue-rule list of the paper (Section 3): `s = n mod 13`, `q = n / 13`;
`14^s 13^(q-s)` if `s <= 8`, and `12^(13-s) 13^(q+s-12)` if `s >= 9`.
`big_key` is the inequality of the proof of Theorem 3 for every sub-multiset `A` of `Ogen n`
and every `T` of the same sum avoiding the values of `A`.
-/

namespace S08

open Multiset

def Ogen (n : ℕ) : Multiset ℕ :=
  if n % 13 ≤ 8 then replicate (n % 13) 14 + replicate (n / 13 - n % 13) 13
  else replicate (13 - n % 13) 12 + replicate (n / 13 + n % 13 - 12) 13

theorem Ogen_sum {n : ℕ} (hn : 100 ≤ n) : (Ogen n).sum = n := by
  unfold Ogen
  split_ifs with h
  · simp [Multiset.sum_replicate]; omega
  · simp [Multiset.sum_replicate]; omega

theorem Ogen_pos (n : ℕ) : ∀ x ∈ Ogen n, 1 ≤ x := by
  intro x hx
  unfold Ogen at hx
  split_ifs at hx <;> simp [Multiset.mem_replicate] at hx <;> omega

theorem decomp2 {b c : ℕ} (hbc : b ≠ c) {A O : Multiset ℕ} {s h : ℕ} (hO : O = replicate s b + replicate h c)
    (hA : A ≤ O) : ∃ u v, u ≤ s ∧ v ≤ h ∧ A = replicate u b + replicate v c := by
  have hcb : c ≠ b := hbc.symm
  have hOb : count b O = s := by rw [hO]; simp [Multiset.count_replicate, hbc, hcb]
  have hOc : count c O = h := by rw [hO]; simp [Multiset.count_replicate, hbc, hcb]
  refine ⟨count b A, count c A, ?_, ?_, ?_⟩
  · have := Multiset.count_le_of_le b hA
    omega
  · have := Multiset.count_le_of_le c hA
    omega
  · ext x
    by_cases hxb : x = b
    · rw [hxb]; simp [Multiset.count_replicate, hbc, hcb]
    · by_cases hxc : x = c
      · rw [hxc]; simp [Multiset.count_replicate, hbc, hcb]
      · have hx : count x O = 0 := by
          rw [hO]; simp [Multiset.count_replicate, hxb, hxc, Ne.symm hxb, Ne.symm hxc]
        have := Multiset.count_le_of_le x hA
        have h0 : count x A = 0 := by omega
        rw [h0]; simp [Multiset.count_replicate, hxb, hxc, Ne.symm hxb, Ne.symm hxc]

theorem mem_A {b c u v x : ℕ} : x ∈ (replicate u b + replicate v c : Multiset ℕ) ↔ (u ≠ 0 ∧ x = b) ∨ (v ≠ 0 ∧ x = c) := by
  simp [Multiset.mem_replicate, eq_comm]

theorem sum_A (b c u v : ℕ) : (replicate u b + replicate v c : Multiset ℕ).sum = b * u + c * v := by
  simp [Multiset.sum_replicate]; ring

theorem V_A (b c u v : ℕ) : V (replicate u b + replicate v c : Multiset ℕ) = cc b ^ u * cc c ^ v := by
  rw [V_add, V_replicate, V_replicate]

/-- `b = 14`: `A = 14^u 13^v` with `u <= 8`. -/
theorem core14 {u v : ℕ} (hu : u ≤ 8) (hne : 1 ≤ u ∨ 1 ≤ v) (T : Multiset ℕ)
    (hT : ∀ x ∈ T, 1 ≤ x ∧ (u ≠ 0 → x ≠ 14) ∧ (v ≠ 0 → x ≠ 13)) (hm : T.sum = 14 * u + 13 * v) :
    Wq ^ (14 * u + 13 * v) ≤ ((cc 14 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  by_cases hu0 : u = 0
  · subst hu0
    have hv : 1 ≤ v := by omega
    have := caseA (v := v) T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 (by omega)⟩) (by omega)
    simpa using this
  · by_cases hv0 : v = 0
    · subst hv0
      have := caseD1 (u := u) (by omega) hu T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0⟩) (by omega)
      simpa using this
    · exact caseB T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 hv0, (hT x hx).2.1 hu0⟩) hm

/-- `b = 12`: `A = 12^u 13^v` with `u <= a`, `a = 13 - s in {1,..,4}`. -/
theorem core12 {a u v : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hu : u ≤ a) (hne : 1 ≤ u ∨ 1 ≤ v) (T : Multiset ℕ)
    (hT : ∀ x ∈ T, 1 ≤ x ∧ (u ≠ 0 → x ≠ 12) ∧ (v ≠ 0 → x ≠ 13)) (hm : T.sum = 12 * u + 13 * v) :
    Wq ^ (12 * u + 13 * v) ≤ ((cc 12 ^ u * cc 13 ^ v) / V T) ^ 59 := by
  by_cases hu0 : u = 0
  · subst hu0
    have hv : 1 ≤ v := by omega
    have := caseA (v := v) T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 (by omega)⟩) (by omega)
    simpa using this
  · by_cases hv0 : v = 0
    · subst hv0
      have := caseD2 (u := u) (by omega) (by omega) T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0⟩) (by omega)
      simpa using this
    · by_cases hv14 : 14 - 2 * a ≤ v
      · exact caseC ha1 ha4 hu hv14 T (fun x hx => ⟨(hT x hx).1, (hT x hx).2.2 hv0⟩) hm
      · exact caseD3 (by omega) (by omega) (by omega) (by omega) T
          (fun x hx => ⟨(hT x hx).1, (hT x hx).2.1 hu0, (hT x hx).2.2 hv0⟩) hm

theorem big_key {n : ℕ} (hn : 100 ≤ n) (A T : Multiset ℕ) (hA : A ≤ Ogen n) (hA0 : A ≠ 0)
    (hs : T.sum = A.sum) (hT : ∀ x ∈ T, 1 ≤ x ∧ x ∉ A) : Wq ^ A.sum ≤ (V A / V T) ^ 59 := by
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
    exact core14 (by omega) hne T (fun x hx => ⟨(hT x hx).1, fun hu0 hx14 => (hT x hx).2 (mem_A.2 (Or.inl ⟨hu0, hx14⟩)),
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
    exact core12 (a := 13 - n % 13) (by omega) (by omega) hu hne T (fun x hx => ⟨(hT x hx).1, fun hu0 hx14 => (hT x hx).2 (mem_A.2 (Or.inl ⟨hu0, hx14⟩)),
      fun hv0 hx13 => (hT x hx).2 (mem_A.2 (Or.inr ⟨hv0, hx13⟩))⟩) hs

end S08

#print axioms S08.big_key
