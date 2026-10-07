import Kiselev.Density
import Kiselev.Balance

namespace Kiselev.Simplex

theorem beta_pos : 0 < beta :=
  Real.rpow_pos_of_pos (simplexConstant_pos 13) _

theorem log_beta : Real.log beta = density 13 := by
  rw [beta, Real.log_rpow (simplexConstant_pos 13)]
  unfold density logConstant
  ring

theorem root_le_beta (d : ℕ) (hd : 0 < d) :
    (simplexConstant d) ^ ((1 : ℝ) / d) ≤ beta := by
  apply (Real.log_le_log_iff
    (Real.rpow_pos_of_pos (simplexConstant_pos d) _) beta_pos).mp
  rw [Real.log_rpow (simplexConstant_pos d), log_beta]
  simpa [density, logConstant, div_eq_mul_inv, mul_comm] using
    density_le_thirteen d hd

theorem root_eq_beta_iff (d : ℕ) (hd : 0 < d) :
    (simplexConstant d) ^ ((1 : ℝ) / d) = beta ↔ d = 13 := by
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_rpow (simplexConstant_pos d), log_beta] at hlog
    apply (density_eq_thirteen_iff d hd).mp
    simpa [density, logConstant, div_eq_mul_inv, mul_comm] using hlog
  · rintro rfl
    rfl

theorem constant_le_beta_pow (d : ℕ) (hd : 0 < d) :
    simplexConstant d ≤ beta ^ d := by
  apply (Real.log_le_log_iff (simplexConstant_pos d) (pow_pos beta_pos d)).mp
  rw [Real.log_pow, log_beta]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := (div_le_iff₀ hdR).mp (density_le_thirteen d hd)
  simpa only [logConstant, mul_comm] using h

theorem constant_lt_beta_pow (d : ℕ) (hd : 0 < d) (hne : d ≠ 13) :
    simplexConstant d < beta ^ d := by
  apply (Real.log_lt_log_iff (simplexConstant_pos d) (pow_pos beta_pos d)).mp
  rw [Real.log_pow, log_beta]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := (div_lt_iff₀ hdR).mp (density_lt_thirteen d hd hne)
  simpa only [logConstant, mul_comm] using h

theorem constant_thirteen_eq_beta_pow : simplexConstant 13 = beta ^ 13 := by
  apply Real.log_injOn_pos (simplexConstant_pos 13) (pow_pos beta_pos 13)
  rw [Real.log_pow, log_beta]
  unfold density logConstant
  ring

theorem beta_le_of_thirteen_bound (b : ℝ) (hb : 0 < b)
    (hbound : simplexConstant 13 ≤ b ^ 13) : beta ≤ b := by
  apply (Real.log_le_log_iff beta_pos hb).mp
  rw [constant_thirteen_eq_beta_pow] at hbound
  have hlog := Real.log_le_log (pow_pos beta_pos 13) hbound
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem beta_le_of_uniform_bound (b : ℝ) (hb : 0 < b)
    (hbound : ∀ d : ℕ, 0 < d → simplexConstant d ≤ b ^ d) : beta ≤ b :=
  beta_le_of_thirteen_bound b hb (hbound 13 (by decide))

theorem dimensionProduct_le_beta_pow (dims : List ℕ)
    (hpos : ∀ d ∈ dims, 0 < d) :
    dimensionProduct simplexConstant dims ≤ beta ^ dims.sum := by
  induction dims with
  | nil => simp [dimensionProduct]
  | cons d dims ih =>
      have hd := hpos d (by simp)
      have ht : ∀ j ∈ dims, 0 < j := fun j hj => hpos j (by simp [hj])
      have h := mul_le_mul (constant_le_beta_pow d hd) (ih ht)
        (dimensionProduct_pos simplexConstant simplexConstant_pos dims).le
        (pow_pos beta_pos d).le
      simpa [dimensionProduct, pow_add] using h

theorem dimensionProduct_eq_beta_pow_iff (dims : List ℕ)
    (hpos : ∀ d ∈ dims, 0 < d) :
    dimensionProduct simplexConstant dims = beta ^ dims.sum ↔
      ∀ d ∈ dims, d = 13 := by
  induction dims with
  | nil => simp [dimensionProduct]
  | cons d dims ih =>
      have hd := hpos d (by simp)
      have ht : ∀ j ∈ dims, 0 < j := fun j hj => hpos j (by simp [hj])
      constructor
      · intro heq
        have hd13 : d = 13 := by
          by_contra hne
          have hstrict := mul_lt_mul_of_pos_right (constant_lt_beta_pow d hd hne)
            (dimensionProduct_pos simplexConstant simplexConstant_pos dims)
          have hweak := mul_le_mul_of_nonneg_left
            (dimensionProduct_le_beta_pow dims ht) (pow_pos beta_pos d).le
          have h := hstrict.trans_le hweak
          have : dimensionProduct simplexConstant (d :: dims) <
              beta ^ (d :: dims).sum := by
            simpa [dimensionProduct, pow_add] using h
          exact this.ne heq
        have htail : dimensionProduct simplexConstant dims = beta ^ dims.sum := by
          have heq' : simplexConstant d * dimensionProduct simplexConstant dims =
              beta ^ d * beta ^ dims.sum := by
            simpa [dimensionProduct, pow_add] using heq
          rw [hd13, constant_thirteen_eq_beta_pow] at heq'
          exact (mul_left_cancel₀ (pow_pos beta_pos 13).ne') heq'
        have hall := (ih ht).mp htail
        simpa [hd13] using hall
      · intro hall
        have hd13 := hall d (by simp)
        have htail := (ih ht).mpr (fun j hj => hall j (by simp [hj]))
        change simplexConstant d * dimensionProduct simplexConstant dims = beta ^ (d + dims.sum)
        rw [pow_add, hd13, constant_thirteen_eq_beta_pow, htail]

theorem simplex_product_maximizer_balanced (dims : List ℕ)
    (hmin : ∀ d ∈ dims, 2 ≤ d)
    (hmax : ∀ other : List ℕ, other.length = dims.length →
      other.sum = dims.sum → (∀ d ∈ other, 2 ≤ d) →
      dimensionProduct simplexConstant other ≤ dimensionProduct simplexConstant dims) :
    ∀ p ∈ dims, ∀ q ∈ dims, p ≤ q + 1 := by
  exact simplex_product_maximizer_balanced_of_concavity
    (fun d hd => logConstant_strict_concave d hd) dims hmin hmax

end Kiselev.Simplex



#print axioms Kiselev.Simplex.root_le_beta
#print axioms Kiselev.Simplex.root_eq_beta_iff
#print axioms Kiselev.Simplex.dimensionProduct_eq_beta_pow_iff
#print axioms Kiselev.Simplex.simplex_product_maximizer_balanced
#print axioms Kiselev.Simplex.beta_le_of_uniform_bound
