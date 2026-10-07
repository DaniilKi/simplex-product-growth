import Kiselev.Optimization
import Kiselev.GeometricBridge

namespace Kiselev.Geometry.SimplexProduct

open OAI.Paper092
open scoped Pointwise

theorem normalizedProjectionVolume_le_beta_pow {n : ℕ} (P : SimplexProduct n) :
    normalizedProjectionVolume P.body ≤ Kiselev.Simplex.beta ^ n := by
  rw [P.normalizedProjectionVolume_eq_product]
  simpa only [Kiselev.Simplex.dimensionProduct, P.dimensions_sum] using
    Kiselev.Simplex.dimensionProduct_le_beta_pow P.dimensions P.dimensions_pos

theorem normalizedProjectionVolume_eq_beta_pow_iff {n : ℕ} (P : SimplexProduct n) :
    normalizedProjectionVolume P.body = Kiselev.Simplex.beta ^ n ↔
      ∀ d ∈ P.dimensions, d = 13 := by
  rw [P.normalizedProjectionVolume_eq_product]
  simpa only [Kiselev.Simplex.dimensionProduct, P.dimensions_sum] using
    Kiselev.Simplex.dimensionProduct_eq_beta_pow_iff P.dimensions P.dimensions_pos

theorem affine_image_normalizedProjectionVolume_le_beta_pow {n : ℕ}
    (P : SimplexProduct n) (L : Euclidean n ≃ₗ[ℝ] Euclidean n) (v : Euclidean n) :
    normalizedProjectionVolume (v +ᵥ (L '' P.body)) ≤ Kiselev.Simplex.beta ^ n := by
  rw [P.affine_image_normalizedProjectionVolume_eq_product]
  simpa only [Kiselev.Simplex.dimensionProduct, P.dimensions_sum] using
    Kiselev.Simplex.dimensionProduct_le_beta_pow P.dimensions P.dimensions_pos

theorem affine_image_normalizedProjectionVolume_eq_beta_pow_iff {n : ℕ}
    (P : SimplexProduct n) (L : Euclidean n ≃ₗ[ℝ] Euclidean n) (v : Euclidean n) :
    normalizedProjectionVolume (v +ᵥ (L '' P.body)) = Kiselev.Simplex.beta ^ n ↔
      ∀ d ∈ P.dimensions, d = 13 := by
  rw [P.affine_image_normalizedProjectionVolume_eq_product]
  simpa only [Kiselev.Simplex.dimensionProduct, P.dimensions_sum] using
    Kiselev.Simplex.dimensionProduct_eq_beta_pow_iff P.dimensions P.dimensions_pos

end Kiselev.Geometry.SimplexProduct

namespace Kiselev.Geometry

theorem standardSimplex_thirteen_attains_bound :
    OAI.Paper092.normalizedProjectionVolume (OAI.Paper092.standardSimplex 13) =
      Kiselev.Simplex.beta ^ 13 := by
  rw [OAI.Paper092.standardSimplex_normalizedProjectionVolume 13 (by decide)]
  exact Kiselev.Simplex.constant_thirteen_eq_beta_pow

end Kiselev.Geometry

#print axioms Kiselev.Geometry.SimplexProduct.normalizedProjectionVolume_le_beta_pow
#print axioms Kiselev.Geometry.SimplexProduct.normalizedProjectionVolume_eq_beta_pow_iff
#print axioms Kiselev.Geometry.standardSimplex_thirteen_attains_bound
#print axioms Kiselev.Geometry.SimplexProduct.affine_image_normalizedProjectionVolume_le_beta_pow
#print axioms Kiselev.Geometry.SimplexProduct.affine_image_normalizedProjectionVolume_eq_beta_pow_iff
