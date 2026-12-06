import S08.Res1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem 3' (per-residue constants), part 2: the seven constants and the theorem

For `n = 13 q + s >= 100` the paper's Theorem 3' gives the constant `kappa_s = log(R_s)/E_s`, where `R_s = V(source)/V(target)` and
`E_s = D` of the exchange of the table of Section 3 (superscripts are multiplicities):

| s    | source -> target      | E_s |
|------|-----------------------|-----|
| 0-6  | 13^14 -> 14^13        | 182 |
| 7    | 14^7 -> 12^6 13^2     | 98  |
| 8    | 14^8 -> 12^5 13^4     | 112 |
| 9    | 12^4 13^6 -> 14^9     | 126 |
| 10   | 12^3 13^8 -> 14^10    | 140 |
| 11   | 12^2 13^10 -> 14^11   | 154 |
| 12   | 12^1 13^12 -> 14^12   | 168 |

`thm3prime` (rational form): for every `n >= 100` and every list `P` of positive integers with sum `n`,
`P = Ogen n` or `D(P) >= 1` and `R_s ^ D(P) <= (V(Ogen n)/V(P)) ^ E_s`, `s = n mod 13`.
`thm3prime_log`: the same with `kappa_s = log R_s / E_s`.  The decimals of the paper's table are NOT Lean statements here
(only `kappa_s = log R_s / E_s` with the rational `R_s` below).  `Ogen n` is the optimal list for `n >= 100` by `S08.opt_unique`
(`Final.lean`), which is not re-proved here.

All numerical facts are evaluated by the kernel (`decide +kernel`), no `native_decide`.
-/

namespace S08r
open S08 Multiset

def Rs (s : ℕ) : ℚ :=
  if s ≤ 6 then cc 13 ^ 14 / cc 14 ^ 13
  else if s = 7 then cc 14 ^ 7 / (cc 12 ^ 6 * cc 13 ^ 2)
  else if s = 8 then cc 14 ^ 8 / (cc 12 ^ 5 * cc 13 ^ 4)
  else cc 12 ^ (13 - s) * cc 13 ^ (14 - 2 * (13 - s)) / cc 14 ^ s

def Es (s : ℕ) : ℕ :=
  if s ≤ 6 then 182 else if s = 7 then 98 else if s = 8 then 112
  else 12 * (13 - s) + 13 * (14 - 2 * (13 - s))

theorem Rs_pos (s : ℕ) : 0 < Rs s := by
  have h11 := cc_pos 11
  have h12 := cc_pos 12
  have h13 := cc_pos 13
  have h14 := cc_pos 14
  unfold Rs
  split_ifs <;> positivity

/-- all kernel comparisons for residue `s` -/
def chk (s : ℕ) : Bool :=
  if s ≤ 8 then
    decide (Rs s ^ 182 * cc 14 ^ (13 * Es s) ≤ cc 13 ^ (14 * Es s)) &&
    decide (Rs s ^ 168 * cc 12 ^ (14 * Es s) ≤ cc 14 ^ (12 * Es s)) &&
    decide (Rs s ^ 156 * cc 12 ^ (13 * Es s) ≤ cc 13 ^ (12 * Es s)) &&
    d1c (Rs s) (Es s) s
  else
    decide (Rs s ^ 182 * cc 14 ^ (13 * Es s) ≤ cc 13 ^ (14 * Es s)) &&
    decide (cc 12 ^ (14 * Es s) ≤ Rs s ^ 168 * cc 14 ^ (12 * Es s)) &&
    decide ((Rs s ^ 168 * cc 14 ^ (12 * Es s)) ^ (13 - s) * (Rs s ^ 182 * cc 14 ^ (13 * Es s)) ^ (14 - 2 * (13 - s))
      ≤ (cc 12 ^ (14 * Es s)) ^ (13 - s) * (cc 13 ^ (14 * Es s)) ^ (14 - 2 * (13 - s))) &&
    d2c (Rs s) (Es s) (13 - s) && d3c (Rs s) (Es s) (13 - s)

theorem chk_all : (List.range 13).all chk = true := by decide +kernel

theorem thm3prime {n : ℕ} (hn : 100 ≤ n) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n) :
    StabG (Rs (n % 13)) (Es (n % 13)) (Ogen n) P := by
  apply reduce_g hP (Ogen_pos n) (by rw [hs, Ogen_sum hn])
  intro A T hA hA0 hTs hT
  have hs13 : n % 13 < 13 := Nat.mod_lt _ (by norm_num)
  have hchk := List.all_eq_true.1 chk_all (n % 13) (List.mem_range.2 hs13)
  have hR := Rs_pos (n % 13)
  by_cases h8 : n % 13 ≤ 8
  · simp only [chk, if_pos h8, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨Ka, Kb1⟩, Kb2⟩, hd1⟩ := hchk
    exact big14_g hR hn h8 Ka Kb1 Kb2 hd1 A T hA hA0 hTs hT
  · have h9 : 9 ≤ n % 13 := by omega
    simp only [chk, if_neg h8, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨Ka, Kc0⟩, hc⟩, hd2⟩, hd3⟩ := hchk
    exact big12_g hR hn h9 Ka Kc0 hc hd2 hd3 A T hA hA0 hTs hT

/-- `kappa_s = log R_s / E_s` -/
noncomputable def kappaS (s : ℕ) : ℝ := Real.log (Rs s : ℝ) / (Es s : ℝ)

theorem Es_pos (s : ℕ) : 0 < Es s := by
  unfold Es
  split_ifs <;> omega

/-- Theorem 3', logarithmic form. -/
theorem thm3prime_log {n : ℕ} (hn : 100 ≤ n) (P : Multiset ℕ) (hP : ∀ x ∈ P, 1 ≤ x) (hs : P.sum = n) :
    P = Ogen n ∨ (1 ≤ (P - Ogen n).sum ∧
      kappaS (n % 13) * ((P - Ogen n).sum : ℝ) ≤ Real.log ((V (Ogen n) / V P : ℚ) : ℝ)) := by
  rcases thm3prime hn P hP hs with h | ⟨h1, h⟩
  · exact Or.inl h
  · right
    refine ⟨h1, ?_⟩
    have hr : (0 : ℝ) < ((V (Ogen n) / V P : ℚ) : ℝ) := by
      have : (0 : ℚ) < V (Ogen n) / V P := div_pos (V_pos _) (V_pos _)
      exact_mod_cast this
    have hW : (0 : ℝ) < (Rs (n % 13) : ℝ) := by exact_mod_cast Rs_pos (n % 13)
    have h' : (Rs (n % 13) : ℝ) ^ (P - Ogen n).sum ≤ ((V (Ogen n) / V P : ℚ) : ℝ) ^ (Es (n % 13)) := by
      exact_mod_cast h
    have h'' := Real.log_le_log (pow_pos hW _) h'
    rw [Real.log_pow, Real.log_pow] at h''
    have hE : (0 : ℝ) < (Es (n % 13) : ℝ) := by exact_mod_cast Es_pos (n % 13)
    unfold kappaS
    rw [div_mul_eq_mul_div, div_le_iff₀ hE]
    linarith

end S08r

#print axioms S08r.thm3prime
#print axioms S08r.thm3prime_log
