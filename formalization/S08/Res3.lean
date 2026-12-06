import S08.Res2

/-!
# Theorem 3' (per-residue constants), part 3: attainment

The constant `kappa_s` of `Res2.lean` is attained: for `n >= 100`, `s = n mod 13`, whenever `Ogen n` contains the source `A_s` of the
exchange of the table of Section 3 (`s <= 6`: needs `q - s >= 14`; `s = 7, 8`: always; `s >= 9`: needs `q >= s`), the list
`P = (Ogen n - A_s) + T_s` has sum `n`, `D(P) = E_s` and `(V(Ogen n)/V(P))^E_s = R_s^D(P)` exactly
(so `log(V(Ogen n)/V P) = kappa_s * D(P)`).  Here `q = n / 13`.
-/

namespace S08r
open S08 Multiset

def srcS (s : ℕ) : Multiset ℕ :=
  if s ≤ 6 then replicate 14 13
  else if s = 7 then replicate 7 14
  else if s = 8 then replicate 8 14
  else replicate (13 - s) 12 + replicate (14 - 2 * (13 - s)) 13

def tgtS (s : ℕ) : Multiset ℕ :=
  if s ≤ 6 then replicate 13 14
  else if s = 7 then replicate 6 12 + replicate 2 13
  else if s = 8 then replicate 5 12 + replicate 4 13
  else replicate s 14

theorem exch_facts : ∀ s < 13, V (srcS s) / V (tgtS s) = Rs s ∧ (srcS s).sum = Es s ∧ (tgtS s).sum = Es s ∧
    (∀ x ∈ tgtS s, 1 ≤ x ∧ x ∉ srcS s) := by decide +kernel

/-- a legal rival obtained by exchanging `A ≤ O` for `T` (with `T` avoiding the values of `A`) -/
theorem exchange {O A T : Multiset ℕ} (hA : A ≤ O) (hT : ∀ x ∈ T, x ∉ A) :
    ((O - A) + T) - O = T ∧ V O / V ((O - A) + T) = V A / V T := by
  constructor
  · ext x
    simp only [Multiset.count_sub, Multiset.count_add]
    have hAO := Multiset.count_le_of_le x hA
    have h0 : Multiset.count x A = 0 ∨ Multiset.count x T = 0 := by
      by_cases hx : x ∈ T
      · left; exact Multiset.count_eq_zero.2 (hT x hx)
      · right; exact Multiset.count_eq_zero.2 hx
    omega
  · have hO : V O = V (O - A) * V A := by
      rw [← V_add, Multiset.sub_add_cancel hA]
    rw [hO, V_add]
    have h1 := V_pos (O - A)
    have h2 := V_pos T
    have h3 := V_pos A
    field_simp

theorem src_le {n : ℕ} (hq6 : n % 13 ≤ 6 → 14 ≤ n / 13 - n % 13) (hq9 : 9 ≤ n % 13 → n % 13 ≤ n / 13) :
    srcS (n % 13) ≤ Ogen n := by
  by_cases h6 : n % 13 ≤ 6
  · have := hq6 h6
    have h8 : n % 13 ≤ 8 := by omega
    rw [Multiset.le_iff_count]
    intro a
    unfold srcS Ogen
    simp only [h6, h8, if_true, Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  · by_cases h7 : n % 13 = 7
    · have e1 : srcS (n % 13) = replicate 7 14 := by
        rw [h7]; unfold srcS; simp
      have e2 : Ogen n = replicate 7 14 + replicate (n / 13 - 7) 13 := by
        unfold Ogen; rw [if_pos (by omega), h7]
      rw [e1, e2]
      exact Multiset.le_add_right _ _
    · by_cases h8 : n % 13 = 8
      · have e1 : srcS (n % 13) = replicate 8 14 := by
          rw [h8]; unfold srcS; simp
        have e2 : Ogen n = replicate 8 14 + replicate (n / 13 - 8) 13 := by
          unfold Ogen; rw [if_pos (by omega), h8]
        rw [e1, e2]
        exact Multiset.le_add_right _ _
      · have h9 : 9 ≤ n % 13 := by omega
        have := hq9 h9
        have h8' : ¬ n % 13 ≤ 8 := by omega
        rw [Multiset.le_iff_count]
        intro a
        unfold srcS Ogen
        simp only [h6, h7, h8, h8', if_true, if_false, Multiset.count_add, Multiset.count_replicate]
        split_ifs <;> omega

theorem attained {n : ℕ} (hn : 100 ≤ n) (hA : srcS (n % 13) ≤ Ogen n) :
    ∃ P : Multiset ℕ, (∀ x ∈ P, 1 ≤ x) ∧ P.sum = n ∧ (P - Ogen n).sum = Es (n % 13) ∧
      (V (Ogen n) / V P) ^ Es (n % 13) = Rs (n % 13) ^ (P - Ogen n).sum := by
  have hs13 : n % 13 < 13 := Nat.mod_lt _ (by norm_num)
  obtain ⟨hV, hsA, hsT, hT⟩ := exch_facts (n % 13) hs13
  have hex := exchange hA (fun x hx => (hT x hx).2)
  refine ⟨(Ogen n - srcS (n % 13)) + tgtS (n % 13), ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    · exact Ogen_pos n x (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
    · exact (hT x h).1
  · have h1 := congrArg Multiset.sum (Multiset.sub_add_cancel hA)
    rw [Multiset.sum_add] at h1
    have hOs := Ogen_sum hn
    rw [Multiset.sum_add]
    omega
  · rw [hex.1]; exact hsT
  · rw [hex.1, hsT, hex.2, hV]

end S08r

#print axioms S08r.exch_facts
#print axioms S08r.exchange
#print axioms S08r.src_le
#print axioms S08r.attained
