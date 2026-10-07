import Kiselev.SimplexConstants
import OAI.Geometry.ProjectionVolume.GeneralProduct
import OAI.Geometry.ProjectionVolume.SimplexAffine
import OAI.Geometry.ProjectionVolume.SimplexPolytope

/-!
Geometric bridge for finite, nonempty Cartesian products of full-dimensional
simplices. The geometric functional is the upstream ratio of genuine Lebesgue
volumes; it is not defined using the numerical constants. The product theorem
below relaxes the upstream convenience bound `2 ≤ d` to its actual sufficient
hypothesis `0 < d`, using the already proved brightness and volume identities.

Upstream source: openai/math, commit adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

namespace Kiselev.Geometry

noncomputable section

open Set MeasureTheory OAI.Paper092
open scoped Pointwise

theorem simplexConstant_eq_upstream (d : ℕ) :
    Kiselev.Simplex.simplexConstant d = OAI.Paper092.simplexConstant d := rfl

theorem projectionBody_product_pos {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : HPolytope r ι) (B : HPolytope s κ) :
    projectionBody (cartesianBody A.body B.body) =
      cartesianBody ((volume B.body).toReal • projectionBody A.body)
        ((volume A.body).toReal • projectionBody B.body) :=
  projectionBody_cartesian_of_brightness A.body B.body A.volume_pos B.volume_pos
    (A.brightness_product hr hs B)

theorem normalizedProjectionVolume_product_pos {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : HPolytope r ι) (B : HPolytope s κ) :
    normalizedProjectionVolume (cartesianBody A.body B.body) =
      normalizedProjectionVolume A.body * normalizedProjectionVolume B.body :=
  normalized_cartesian_of_projectionBody_eq hr hs A.body B.body
    A.compact B.compact A.volume_pos B.volume_pos (projectionBody_product_pos hr hs A B)

theorem standardSimplex_product_normalizedProjectionVolume_pos {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) :
    normalizedProjectionVolume (cartesianBody (standardSimplex r) (standardSimplex s)) =
      Kiselev.Simplex.simplexConstant r * Kiselev.Simplex.simplexConstant s := by
  have h := normalizedProjectionVolume_product_pos hr hs
    (standardSimplexPolytope r hr) (standardSimplexPolytope s hs)
  simpa only [standardSimplexPolytope_body,
    standardSimplex_normalizedProjectionVolume r hr,
    standardSimplex_normalizedProjectionVolume s hs, simplexConstant_eq_upstream] using h

/- A binary expression describes every finite, nonempty simplex product.
   Leaves carry actual affinely independent vertices, including dimension one. -/
inductive SimplexProduct : ℕ → Type
  | simplex {d : ℕ} (hd : 0 < d) (s : Affine.Simplex ℝ (Euclidean d) d) :
      SimplexProduct d
  | product {r s : ℕ} (A : SimplexProduct r) (B : SimplexProduct s) :
      SimplexProduct (r + s)

namespace SimplexProduct

def dimensions : {n : ℕ} → SimplexProduct n → List ℕ
  | _, .simplex (d := d) _ _ => [d]
  | _, .product A B => A.dimensions ++ B.dimensions

def body : {n : ℕ} → SimplexProduct n → Set (Euclidean n)
  | _, .simplex _ s => convexHull ℝ (range s.points)
  | _, .product A B => cartesianBody A.body B.body

def standardBody : {n : ℕ} → SimplexProduct n → Set (Euclidean n)
  | _, .simplex (d := d) _ _ => standardSimplex d
  | _, .product A B => cartesianBody A.standardBody B.standardBody

def FacetIndex : {n : ℕ} → SimplexProduct n → Type
  | _, .simplex (d := d) _ _ => Option (Fin d)
  | _, .product A B => A.FacetIndex ⊕ B.FacetIndex

instance facetIndexFintype : {n : ℕ} → (P : SimplexProduct n) → Fintype P.FacetIndex
  | _, .simplex (d := d) _ _ => by
      change Fintype (Option (Fin d))
      infer_instance
  | _, .product A B => by
      letI := facetIndexFintype A
      letI := facetIndexFintype B
      change Fintype (A.FacetIndex ⊕ B.FacetIndex)
      infer_instance

def standardPolytope : {n : ℕ} → (P : SimplexProduct n) → HPolytope n P.FacetIndex
  | _, .simplex (d := d) hd _ => standardSimplexPolytope d hd
  | _, .product A B => A.standardPolytope.product B.standardPolytope

theorem dimension_pos {n : ℕ} (P : SimplexProduct n) : 0 < n := by
  induction P with
  | simplex hd _ => exact hd
  | product A B hA hB => omega

theorem dimensions_sum {n : ℕ} (P : SimplexProduct n) : P.dimensions.sum = n := by
  induction P with
  | simplex hd _ => simp [dimensions]
  | product A B hA hB => simp only [dimensions, List.sum_append, hA, hB]

theorem dimensions_pos {n : ℕ} (P : SimplexProduct n) :
    ∀ d ∈ P.dimensions, 0 < d := by
  induction P with
  | simplex hd _ =>
      intro d h
      simp only [dimensions, List.mem_singleton] at h
      subst d
      exact hd
  | product A B hA hB =>
      intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hA d hd
      · exact hB d hd

theorem body_is_convex_body {n : ℕ} (P : SimplexProduct n) :
    IsCompact P.body ∧ Convex ℝ P.body ∧ (interior P.body).Nonempty := by
  induction P with
  | simplex hd s => exact simplex_is_convex_body s
  | product A B hA hB =>
      exact ⟨cartesianBody_isCompact hA.1 hB.1,
        cartesianBody_convex hA.2.1 hB.2.1,
        cartesianBody_interior_nonempty hA.2.2 hB.2.2⟩

@[simp] theorem standardPolytope_body {n : ℕ} (P : SimplexProduct n) :
    P.standardPolytope.body = P.standardBody := by
  induction P with
  | simplex hd s => exact standardSimplexPolytope_body _ hd
  | product A B hA hB =>
      change (A.standardPolytope.product B.standardPolytope).body = _
      rw [HPolytope.product_body, hA, hB]
      rfl

theorem standardBody_normalizedProjectionVolume {n : ℕ} (P : SimplexProduct n) :
    normalizedProjectionVolume P.standardBody =
      (P.dimensions.map Kiselev.Simplex.simplexConstant).prod := by
  induction P with
  | simplex hd s =>
      simpa only [standardBody, dimensions, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, simplexConstant_eq_upstream] using
        standardSimplex_normalizedProjectionVolume _ hd
  | product A B hA hB =>
      have h := normalizedProjectionVolume_product_pos A.dimension_pos B.dimension_pos
        A.standardPolytope B.standardPolytope
      simp only [standardPolytope_body] at h
      change normalizedProjectionVolume (cartesianBody A.standardBody B.standardBody) = _
      rw [h, hA, hB]
      simp only [dimensions, List.map_append, List.prod_append]

/- The block diagonal affine map establishes that arbitrary simplex factors
   have the same geometric value as their standard Cartesian product. -/
theorem body_eq_affine_image_standardBody {n : ℕ} (P : SimplexProduct n) :
    ∃ (L : Euclidean n ≃ₗ[ℝ] Euclidean n) (v : Euclidean n),
      P.body = v +ᵥ (L '' P.standardBody) := by
  induction P with
  | simplex hd s => exact simplex_eq_vadd_linearEquiv_image s
  | @product r s A B hA hB =>
      obtain ⟨LA, vA, hA⟩ := hA
      obtain ⟨LB, vB, hB⟩ := hB
      let L : Euclidean (r + s) ≃ₗ[ℝ] Euclidean (r + s) :=
        ((splitEuclideanProduct r s).toLinearEquiv.trans
          (LinearEquiv.prodCongr LA LB)).trans
          (splitEuclideanProduct r s).symm.toLinearEquiv
      let v : Euclidean (r + s) := (splitEuclideanProduct r s).symm (vA, vB)
      have himage : L '' cartesianBody A.standardBody B.standardBody =
          cartesianBody (LA '' A.standardBody) (LB '' B.standardBody) := by
        change euclideanProductMap LA.toLinearMap LB.toLinearMap ''
          (splitEuclideanProduct r s ⁻¹' (A.standardBody ×ˢ B.standardBody)) =
            splitEuclideanProduct r s ⁻¹'
              ((LA '' A.standardBody) ×ˢ (LB '' B.standardBody))
        exact euclideanProductMap_image LA.toLinearMap LB.toLinearMap _ _
      refine ⟨L, v, ?_⟩
      change cartesianBody A.body B.body =
        v +ᵥ (L '' cartesianBody A.standardBody B.standardBody)
      rw [hA, hB, himage]
      exact splitEuclideanProduct_preimage_vadd vA vB
        (LA '' A.standardBody) (LB '' B.standardBody)

theorem normalizedProjectionVolume_eq_product {n : ℕ} (P : SimplexProduct n) :
    normalizedProjectionVolume P.body =
      (P.dimensions.map Kiselev.Simplex.simplexConstant).prod := by
  obtain ⟨L, v, hP⟩ := P.body_eq_affine_image_standardBody
  rw [hP, normalizedProjectionVolume_vadd,
    normalizedProjectionVolume_linearEquiv_image P.dimension_pos]
  exact P.standardBody_normalizedProjectionVolume

theorem affine_image_normalizedProjectionVolume_eq_product {n : ℕ}
    (P : SimplexProduct n) (L : Euclidean n ≃ₗ[ℝ] Euclidean n) (v : Euclidean n) :
    normalizedProjectionVolume (v +ᵥ (L '' P.body)) =
      (P.dimensions.map Kiselev.Simplex.simplexConstant).prod := by
  rw [normalizedProjectionVolume_vadd,
    normalizedProjectionVolume_linearEquiv_image P.dimension_pos]
  exact P.normalizedProjectionVolume_eq_product

end SimplexProduct

theorem simplex_product_normalizedProjectionVolume_pos {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (A : Affine.Simplex ℝ (Euclidean r) r) (B : Affine.Simplex ℝ (Euclidean s) s) :
    normalizedProjectionVolume
      (cartesianBody (convexHull ℝ (range A.points)) (convexHull ℝ (range B.points))) =
      Kiselev.Simplex.simplexConstant r * Kiselev.Simplex.simplexConstant s := by
  simpa only [SimplexProduct.body, SimplexProduct.dimensions, List.map_append,
    List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] using
    SimplexProduct.normalizedProjectionVolume_eq_product
      (SimplexProduct.product (SimplexProduct.simplex hr A) (SimplexProduct.simplex hs B))

theorem segment_normalizedProjectionVolume
    (s : Affine.Simplex ℝ (Euclidean 1) 1) :
    normalizedProjectionVolume (convexHull ℝ (range s.points)) = 2 := by
  rw [simplex_normalizedProjectionVolume (n := 1) (by decide)]
  norm_num [OAI.Paper092.simplexConstant]

end

end Kiselev.Geometry

#print axioms Kiselev.Geometry.normalizedProjectionVolume_product_pos
#print axioms Kiselev.Geometry.SimplexProduct.normalizedProjectionVolume_eq_product
#print axioms Kiselev.Geometry.SimplexProduct.affine_image_normalizedProjectionVolume_eq_product
#print axioms Kiselev.Geometry.segment_normalizedProjectionVolume
