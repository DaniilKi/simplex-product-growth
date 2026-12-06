import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Paper 08 (products of simplices), Lean companion: definitions and cancellation

Trust boundary.  `cc d = (d+1) d^d / d!` is the simplex constant `c_d` of the paper (a rational number).
`V P` is the product of `c_d` over a finite multiset of positive integers, i.e. the normalized
projection-body volume of a product of simplices of those dimensions *as computed by the paper's
formula*; the geometric statement `R_n(K) = V` is NOT modelled here (it is the imported OpenAI product rule,
and the repository's own Lean `Kiselev.Geometry.SimplexProduct.normalizedProjectionVolume_eq_product`).
Everything below is pure arithmetic about these rational numbers.
-/

namespace S08

/-- `c_d = (d+1) d^d / d!` (paper, Section 0 and Section 1). -/
def cc (d : ℕ) : ℚ := (((d + 1) * d ^ d : ℕ) : ℚ) / ((d.factorial : ℕ) : ℚ)

theorem cc_pos (d : ℕ) : 0 < cc d := by
  cases d with
  | zero => norm_num [cc]
  | succ d =>
    have h1 : (0 : ℚ) < (((d + 1 + 1) * (d + 1) ^ (d + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    have h2 : (0 : ℚ) < (((d + 1).factorial : ℕ) : ℚ) := by exact_mod_cast Nat.factorial_pos _
    exact div_pos h1 h2

/-- Product of the constants over a multiset of dimensions (the paper's `V(P)`). -/
def V (P : Multiset ℕ) : ℚ := (P.map cc).prod

@[simp] theorem V_zero : V 0 = 1 := by simp [V]
@[simp] theorem V_cons (a : ℕ) (P : Multiset ℕ) : V (a ::ₘ P) = cc a * V P := by simp [V]
theorem V_add (P Q : Multiset ℕ) : V (P + Q) = V P * V Q := by simp [V, Multiset.map_add, Multiset.prod_add]

theorem V_pos (P : Multiset ℕ) : 0 < V P := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih => rw [V_cons]; exact mul_pos (cc_pos a) ih

/-- The ratio `W = c11 c12^4 / (c14 c15^3)` whose 59th root is `exp(kappa)`. -/
def Wq : ℚ := cc 11 * cc 12 ^ 4 / (cc 14 * cc 15 ^ 3)

/-! ### Cancellation, equation (1) of the paper -/

section cancel
variable (P O : Multiset ℕ)

theorem P_decomp : P = (P - O) + (P ∩ O) := by
  have := Multiset.sub_add_inter P O
  exact this.symm

theorem O_decomp : O = (O - P) + (P ∩ O) := by
  rw [Multiset.inter_comm]
  exact (Multiset.sub_add_inter O P).symm

theorem V_cancel : V O * V (P - O) = V P * V (O - P) := by
  have hP : V P = V (P - O) * V (P ∩ O) := by
    rw [← V_add, ← P_decomp]
  have hO : V O = V (O - P) * V (P ∩ O) := by
    rw [← V_add, ← O_decomp]
  rw [hO, hP]; ring

theorem sum_cancel (h : P.sum = O.sum) : (P - O).sum = (O - P).sum := by
  have h1 := congrArg Multiset.sum (P_decomp P O)
  have h2 := congrArg Multiset.sum (O_decomp P O)
  rw [Multiset.sum_add] at h1 h2
  omega

theorem disjoint_cancel {x : ℕ} (hx : x ∈ P - O) : x ∉ O - P := by
  intro hy
  have h1 := Multiset.count_pos.2 hx
  have h2 := Multiset.count_pos.2 hy
  rw [Multiset.count_sub] at h1 h2
  omega

theorem sub_le_left : P - O ≤ P := Multiset.sub_le_self P O

end cancel

end S08
