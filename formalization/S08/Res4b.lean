import S08.Res4a

/-!
# The floor/ceiling rule for every `n >= 2`, part 2: `n >= 100` and the theorem

The repository note `docs/fixed-dimension.md` states: for every `n`, the optimal list is obtained by comparing only the balanced
partitions with `k = floor(n/13)` and `k = ceil(n/13)` factors (`k >= 1`) and taking the one with the larger value `V`.
Here `bal n k` is the balanced list of `k` parts (`k - n % k` parts `n / k` and `n % k` parts `n / k + 1`) and
`ruleList n` is the winner of that comparison.  `rule_eq` : `Opt n = ruleList n` for every `n >= 2`, where `Opt n` is the
unique maximiser of `Final.lean` (`opt_unique`).  So the rule is *proved* for all `n >= 2` relative to the trust boundary of
`Basic.lean`, by `n <= 99` kernel evaluation (the table `Ofin`) and an arithmetic argument for `n >= 100`.
This is a corollary of Theorem 3's Lean proof, not an independent proof of the note's route (the hand rebuild of that route is in
`../FLOOR_CEIL_PROOF.md`).
-/

namespace S08f
open S08 Multiset

theorem bal_sum {n k : ℕ} (hk : 0 < k) : (bal n k).sum = n := by
  have h1 := Nat.mod_lt n hk
  have h2 := Nat.div_add_mod n k
  unfold bal
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
  generalize n / k = m at *
  generalize n % k = j at *
  obtain ⟨t, ht⟩ : ∃ t, k = j + t := ⟨k - j, by omega⟩
  have e : k - j = t := by omega
  rw [e]
  subst ht
  nlinarith

theorem bal_card {n k : ℕ} (hk : 0 < k) : Multiset.card (bal n k) = k := by
  have h1 := Nat.mod_lt n hk
  unfold bal
  simp only [Multiset.card_add, Multiset.card_replicate]
  omega

theorem bal_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : ∀ x ∈ bal n k, 1 ≤ x := by
  have h : 1 ≤ n / k := Nat.div_pos hkn hk
  intro x hx
  unfold bal at hx
  rcases Multiset.mem_add.1 hx with h' | h'
  · rw [Multiset.eq_of_mem_replicate h']; exact h
  · rw [Multiset.eq_of_mem_replicate h']; omega

/-- for `n >= 100` and `n % 13 <= 8` the optimiser is the balanced list with `floor(n/13)` parts -/
theorem Ogen_low {n : ℕ} (hn : 100 ≤ n) (hs : n % 13 ≤ 8) : Ogen n = bal n (n / 13) := by
  have hq : 8 ≤ n / 13 := by omega
  by_cases hsq : n % 13 < n / 13
  · have hdiv : n / (n / 13) = 13 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hmod : n % (n / 13) = n % 13 := by
      have := Nat.mod_add_div n (n / 13)
      rw [hdiv] at this
      omega
    unfold bal Ogen
    rw [if_pos hs, hdiv, hmod, add_comm]
  · have h112 : n = 112 := by omega
    subst h112
    decide +kernel

/-- for `n >= 100` and `n % 13 >= 9` the optimiser is the balanced list with `ceil(n/13)` parts -/
theorem Ogen_high {n : ℕ} (hn : 100 ≤ n) (hs : 9 ≤ n % 13) : Ogen n = bal n (n / 13 + 1) := by
  have hdiv : n / (n / 13 + 1) = 12 := by
    apply Nat.div_eq_of_lt_le <;> omega
  have hmod : n % (n / 13 + 1) = n / 13 + n % 13 - 12 := by
    have := Nat.mod_add_div n (n / 13 + 1)
    rw [hdiv] at this
    omega
  unfold bal Ogen
  rw [if_neg (by omega), hdiv, hmod]
  have e1 : n / 13 + 1 - (n / 13 + n % 13 - 12) = 13 - n % 13 := by omega
  rw [e1]

theorem rule_eq {n : ℕ} (h2 : 2 ≤ n) : Opt n = ruleList n := by
  by_cases hn : n ≤ 99
  · exact small_check n (by omega) h2
  · have hn' : 100 ≤ n := by omega
    have hOpt : Opt n = Ogen n := by unfold Opt; rw [if_neg hn]
    have hq0 : n / 13 ≠ 0 := by omega
    have lt_of_ne : ∀ k : ℕ, 0 < k → k ≤ n → bal n k ≠ Opt n → V (bal n k) < V (Opt n) := fun k hk hkn hne =>
      opt_unique h2 (bal n k) (bal_pos hk hkn) (bal_sum hk) hne
    unfold ruleList
    rw [if_neg hq0]
    by_cases hs : n % 13 ≤ 8
    · have hO : Opt n = bal n (n / 13) := by rw [hOpt]; exact Ogen_low hn' hs
      by_cases hs0 : n % 13 = 0
      · have : (n + 12) / 13 = n / 13 := by omega
        rw [this, if_neg (lt_irrefl _), ← hO]
      · have hc : (n + 12) / 13 = n / 13 + 1 := by omega
        rw [hc]
        have hne : bal n (n / 13 + 1) ≠ Opt n := by
          intro h
          have := congrArg Multiset.card h
          rw [bal_card (by omega), hO, bal_card (by omega)] at this
          omega
        have hlt := lt_of_ne (n / 13 + 1) (by omega) (by omega) hne
        have hnl : ¬ V (bal n (n / 13)) < V (bal n (n / 13 + 1)) := by
          rw [← hO]; exact not_lt.2 hlt.le
        rw [if_neg hnl]
        exact hO
    · have hs9 : 9 ≤ n % 13 := by omega
      have hO : Opt n = bal n (n / 13 + 1) := by rw [hOpt]; exact Ogen_high hn' hs9
      have hc : (n + 12) / 13 = n / 13 + 1 := by omega
      rw [hc]
      have hne : bal n (n / 13) ≠ Opt n := by
        intro h
        have := congrArg Multiset.card h
        rw [bal_card (by omega), hO, bal_card (by omega)] at this
        omega
      have hlt := lt_of_ne _ (by omega) (by omega) hne
      rw [hO] at hlt
      rw [if_pos hlt]
      exact hO

/-- The rule's list is the unique maximiser. -/
theorem rule_unique_max {n : ℕ} (h2 : 2 ≤ n) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n)
    (hne : P ≠ ruleList n) : V P < V (ruleList n) := by
  rw [← rule_eq h2] at hne ⊢
  exact opt_unique h2 P hP hs hne

end S08f

#print axioms S08f.rule_eq
#print axioms S08f.rule_unique_max
#print axioms S08f.small_check
