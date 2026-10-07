import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The numerical simplex constant is defined independently of any maximizing claim.
This file is initially an uncompiled source candidate. Build and axiom audit status
are recorded separately in evidence/ and notes/formalization-coverage.md.
-/

namespace Kiselev.Simplex

noncomputable def simplexConstant (d : ℕ) : ℝ :=
  (d + 1) * (d : ℝ) ^ d / (d.factorial : ℝ)

noncomputable def logConstant (d : ℕ) : ℝ := Real.log (simplexConstant d)

noncomputable def density (d : ℕ) : ℝ := logConstant d / (d : ℝ)

noncomputable def beta : ℝ := (simplexConstant 13) ^ ((1 : ℝ) / 13)

theorem simplexConstant_pos (d : ℕ) : 0 < simplexConstant d := by
  cases d with
  | zero => norm_num [simplexConstant]
  | succ d =>
      have hf : 0 < ((d + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (d + 1)
      unfold simplexConstant
      positivity

theorem thirteen_beats_twelve :
    simplexConstant 12 ^ 13 < simplexConstant 13 ^ 12 := by
  norm_num [simplexConstant, Nat.factorial]

theorem thirteen_beats_fourteen :
    simplexConstant 14 ^ 13 < simplexConstant 13 ^ 14 := by
  norm_num [simplexConstant, Nat.factorial]

theorem original_twenty_ratio :
    simplexConstant 10 ^ 2 / simplexConstant 20 =
      (22355476 : ℝ) / 22020096 := by
  norm_num [simplexConstant, Nat.factorial]

end Kiselev.Simplex
