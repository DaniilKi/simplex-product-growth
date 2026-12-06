import S08.Final

/-!
# The floor/ceiling rule for every `n >= 2`, part 1: definitions and the finite check `n <= 99`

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

def bal (n k : ℕ) : Multiset ℕ := replicate (k - n % k) (n / k) + replicate (n % k) (n / k + 1)

def ruleList (n : ℕ) : Multiset ℕ :=
  if n / 13 = 0 then bal n ((n + 12) / 13)
  else if V (bal n (n / 13)) < V (bal n ((n + 12) / 13)) then bal n ((n + 12) / 13) else bal n (n / 13)

theorem small_check : ∀ m < 100, 2 ≤ m → Opt m = ruleList m := by decide +kernel


end S08f

#print axioms S08f.small_check
