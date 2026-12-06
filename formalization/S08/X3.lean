import S08.X1

/-!
# Strong Theorem 3, case 2 <= n <= 99, n != 59 (constant `8 kappa`)
Same as `S08.FinCheck` with `Wq` replaced by `W8 = Wq^8`; `n = 59` is skipped (there the strong inequality is false).
-/

namespace S08x
open S08

def subCheck8 (S : List ℕ) : Bool :=
  match tabFor S.dedup with
  | none => false
  | some (M, tab) => decide (S.sum ≤ M) && decide (W8 ^ S.sum * (tab.getD S.sum 0) ^ 59 ≤ ((S.map cc).prod) ^ 59)

def nCheck8 (n : ℕ) : Bool :=
  decide ((Ofin.getD n []).sum = n) && (Ofin.getD n []).all (fun x => decide (1 ≤ x)) &&
    (Ofin.getD n []).sublists.all (fun S => S.isEmpty || subCheck8 S)

def finAll8 : Bool := (List.range 98).all fun i => decide (i + 2 = 59) || nCheck8 (i + 2)

theorem finAll_true8 : finAll8 = true := by decide +kernel

theorem nCheck_true8 {n : ℕ} (h2 : 2 ≤ n) (h99 : n ≤ 99) (h59 : n ≠ 59) : nCheck8 n = true := by
  have := List.all_eq_true.1 finAll_true8 (n - 2) (List.mem_range.2 (by omega))
  have e : n - 2 + 2 = n := by omega
  rw [e] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · exact absurd h h59
  · exact h

theorem fin_key8 {n : ℕ} (h2 : 2 ≤ n) (h99 : n ≤ 99) (h59 : n ≠ 59) (A T : Multiset ℕ)
    (hA : A ≤ ((Ofin.getD n [] : List ℕ) : Multiset ℕ)) (hA0 : A ≠ 0) (hs : T.sum = A.sum)
    (hT : ∀ x ∈ T, 1 ≤ x ∧ x ∉ A) : W8 ^ A.sum ≤ (V A / V T) ^ 59 := by
  have hn := nCheck_true8 h2 h99 h59
  simp only [nCheck8, Bool.and_eq_true, List.all_eq_true] at hn
  have hsub := hn.2
  obtain ⟨S0, hS0⟩ : ∃ S0 : List ℕ, A = (S0 : Multiset ℕ) := Quotient.inductionOn A fun l => ⟨l, rfl⟩
  rw [hS0] at hA
  obtain ⟨S, hperm, hsl⟩ := Multiset.coe_le.1 hA
  have heq : (S0 : Multiset ℕ) = (S : Multiset ℕ) := Multiset.coe_eq_coe.2 hperm.symm
  have hAS : A = (S : Multiset ℕ) := hS0.trans heq
  have hS := hsub S (List.mem_sublists.2 hsl)
  have hne : S.isEmpty = false := by
    cases S with
    | nil => exfalso; apply hA0; simpa using hAS
    | cons a l => rfl
  simp only [hne, Bool.false_or] at hS
  have hS' := hS
  unfold subCheck8 at hS'
  cases ht : tabFor S.dedup with
  | none => simp [ht] at hS'
  | some p =>
    obtain ⟨M, tab⟩ := p
    simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at hS'
    obtain ⟨hM, hineq⟩ := hS'
    have hok := tabFor_sound ht
    rw [hAS] at hT hs ⊢
    rw [Multiset.sum_coe] at hs ⊢
    have hTb := table_sound S.dedup M tab hok T
      (fun x hx => ⟨(hT x hx).1, by
        intro hmem
        apply (hT x hx).2
        simpa using hmem⟩) (by omega)
    rw [hs] at hTb
    have hVA : V (S : Multiset ℕ) = (S.map cc).prod := by simp [V]
    rw [hVA]
    exact final_of_table8 T (X := (S.map cc).prod) (m := S.sum) (U := tab.getD S.sum 0)
      (by rw [← hVA]; exact V_pos _) hTb W8_pos hineq

end S08x

#print axioms S08x.fin_key8
