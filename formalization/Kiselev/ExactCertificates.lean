import Kiselev.SimplexConstants

namespace Kiselev.Simplex

set_option maxRecDepth 4096 in
theorem fourteen_residue_exchange :
    simplexConstant 13 ^ 2 * simplexConstant 12 ^ 13 < simplexConstant 14 ^ 13 := by
  norm_num [simplexConstant, Nat.factorial]

set_option maxRecDepth 4096 in
theorem twelve_residue_exchange :
    simplexConstant 14 ^ 26 < simplexConstant 12 ^ 13 * simplexConstant 13 ^ 16 := by
  norm_num [simplexConstant, Nat.factorial]

theorem residue_eight_comparison :
    simplexConstant 12 ^ 5 * simplexConstant 13 ^ 4 < simplexConstant 14 ^ 8 := by
  norm_num [simplexConstant, Nat.factorial]

theorem residue_nine_comparison :
    simplexConstant 14 ^ 9 < simplexConstant 12 ^ 4 * simplexConstant 13 ^ 6 := by
  norm_num [simplexConstant, Nat.factorial]

theorem fourteen_beats_twelve_root :
    simplexConstant 12 ^ 14 < simplexConstant 14 ^ 12 := by
  norm_num [simplexConstant, Nat.factorial]

theorem twenty_product_strict : simplexConstant 20 < simplexConstant 10 ^ 2 := by
  have h : (1 : ℝ) < simplexConstant 10 ^ 2 / simplexConstant 20 := by
    rw [original_twenty_ratio]
    norm_num
  simpa only [one_mul] using (lt_div_iff₀ (simplexConstant_pos 20)).mp h

end Kiselev.Simplex

#print axioms Kiselev.Simplex.fourteen_residue_exchange
#print axioms Kiselev.Simplex.twelve_residue_exchange
#print axioms Kiselev.Simplex.residue_eight_comparison
#print axioms Kiselev.Simplex.residue_nine_comparison
#print axioms Kiselev.Simplex.fourteen_beats_twelve_root
#print axioms Kiselev.Simplex.twenty_product_strict
