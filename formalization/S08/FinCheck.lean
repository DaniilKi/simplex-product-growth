import S08.FinTabs
import S08.Reduce

/-!
# Theorem 3, case 2 <= n <= 99 (finite part)

For each `n` the candidate optimiser is `Ofin n` (literal list).  `nCheck n` verifies, for every sub-list `S` (non-empty) of it, the
inequality `W^(sum S) * B_F(sum S)^59 <= V(S)^59`, with `F` the support of `S` and `B_F` the verified DP bound (`table_sound`).
The kernel evaluates `finAll`; `fin_key` turns it into the statement used by `reduce`.
-/

namespace S08

def subCheck (S : List ℕ) : Bool :=
  match tabFor S.dedup with
  | none => false
  | some (M, tab) => decide (S.sum ≤ M) && decide (Wq ^ S.sum * (tab.getD S.sum 0) ^ 59 ≤ ((S.map cc).prod) ^ 59)

def nCheck (n : ℕ) : Bool :=
  decide ((Ofin.getD n []).sum = n) && (Ofin.getD n []).all (fun x => decide (1 ≤ x)) &&
    (Ofin.getD n []).sublists.all (fun S => S.isEmpty || subCheck S)

def finAll : Bool := (List.range 98).all fun i => nCheck (i + 2)

theorem finAll_true : finAll = true := by decide +kernel

theorem nCheck_true {n : ℕ} (h2 : 2 ≤ n) (h99 : n ≤ 99) : nCheck n = true := by
  have := List.all_eq_true.1 finAll_true (n - 2) (List.mem_range.2 (by omega))
  have e : n - 2 + 2 = n := by omega
  rwa [e] at this

theorem Ofin_sum {n : ℕ} (h2 : 2 ≤ n) (h99 : n ≤ 99) : (Ofin.getD n []).sum = n := by
  have := nCheck_true h2 h99
  simp only [nCheck, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1

theorem Ofin_pos {n : ℕ} (h2 : 2 ≤ n) (h99 : n ≤ 99) : ∀ x ∈ Ofin.getD n [], 1 ≤ x := by
  have := nCheck_true h2 h99
  simp only [nCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at this
  exact this.1.2

theorem fin_key {n : ℕ} (h2 : 2 ≤ n) (h99 : n ≤ 99) (A T : Multiset ℕ)
    (hA : A ≤ ((Ofin.getD n [] : List ℕ) : Multiset ℕ)) (hA0 : A ≠ 0) (hs : T.sum = A.sum)
    (hT : ∀ x ∈ T, 1 ≤ x ∧ x ∉ A) : Wq ^ A.sum ≤ (V A / V T) ^ 59 := by
  have hn := nCheck_true h2 h99
  simp only [nCheck, Bool.and_eq_true, List.all_eq_true] at hn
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
  unfold subCheck at hS'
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
    exact final_of_table T (X := (S.map cc).prod) (m := S.sum) (U := tab.getD S.sum 0)
      (by rw [← hVA]; exact V_pos _) hTb Wq_pos hineq

end S08

#print axioms S08.fin_key
#print axioms S08.Ofin_sum
