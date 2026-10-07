import Kiselev.SimplexConstants
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Segment merging and integer balancing.  The simplex merging theorem is
unconditional.  General balancing results explicitly retain the mathematical
hypothesis of strict negative second finite differences; instantiating this
hypothesis for `logConstant` is a separate analytic theorem.
-/

namespace Kiselev.Simplex

/-- An exact successor formula, for positive dimensions. -/
theorem simplexConstant_succ_factor (d : ℕ) (hd : 1 ≤ d) :
    simplexConstant (d + 1) = simplexConstant d *
      (((d : ℝ) + 2) / ((d : ℝ) + 1) * (1 + 1 / (d : ℝ)) ^ d) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hf : (d.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero d
  have hbase : 1 + 1 / (d : ℝ) = ((d : ℝ) + 1) / (d : ℝ) := by
    field_simp [hd0]
  unfold simplexConstant
  rw [Nat.factorial_succ]
  push_cast
  rw [hbase, div_pow, pow_succ]
  field_simp [hd0, hd1, hf]
  ring

/-- Bernoulli's inequality gives the uniform lower bound needed for merging. -/
theorem two_le_one_add_inv_pow (d : ℕ) (hd : 1 ≤ d) :
    (2 : ℝ) ≤ (1 + 1 / (d : ℝ)) ^ d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hnonneg : 0 ≤ 1 / (d : ℝ) := by positivity
  have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / (d : ℝ)) d
  simpa [div_eq_mul_inv, hd0, one_add_one_eq_two] using h

/-- Absorbing a one-dimensional factor strictly increases the simplex product. -/
theorem segment_merge_strict (d : ℕ) (hd : 1 ≤ d) :
    simplexConstant 1 * simplexConstant d < simplexConstant (d + 1) := by
  have hc : 0 < simplexConstant d := simplexConstant_pos d
  have hd1 : 0 < (d : ℝ) + 1 := by positivity
  have hratio : (1 : ℝ) < ((d : ℝ) + 2) / ((d : ℝ) + 1) := by
    apply (lt_div_iff₀ hd1).2
    linarith
  have hpow := two_le_one_add_inv_pow d hd
  have hfactor : (2 : ℝ) <
      ((d : ℝ) + 2) / ((d : ℝ) + 1) * (1 + 1 / (d : ℝ)) ^ d := by
    calc
      (2 : ℝ) < ((d : ℝ) + 2) / ((d : ℝ) + 1) * 2 := by nlinarith
      _ ≤ ((d : ℝ) + 2) / ((d : ℝ) + 1) *
          (1 + 1 / (d : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_left hpow (by linarith)
  rw [simplexConstant_succ_factor d hd]
  have hone : simplexConstant 1 = 2 := by norm_num [simplexConstant]
  rw [hone, mul_comm (2 : ℝ)]
  exact mul_lt_mul_of_pos_left hfactor hc

/-- Strict concavity stated as negative second finite differences on integers. -/
def StrictDiscreteConcaveFrom (f : ℕ → ℝ) (lower : ℕ) : Prop :=
  ∀ n, lower ≤ n → f (n + 2) - f (n + 1) < f (n + 1) - f n

/-- The increments of a strictly discretely concave sequence strictly decrease. -/
theorem increment_strict_drop (f : ℕ → ℝ) (lower : ℕ)
    (hconc : StrictDiscreteConcaveFrom f lower) (q t : ℕ) (hq : lower ≤ q) :
    f (q + (t + 1) + 1) - f (q + (t + 1)) < f (q + 1) - f q := by
  induction t with
  | zero => simpa [Nat.add_assoc] using hconc q hq
  | succ t ih =>
      have hstep := hconc (q + (t + 1)) (by omega)
      have hstep' :
          f (q + (t + 1 + 1) + 1) - f (q + (t + 1 + 1)) <
            f (q + (t + 1) + 1) - f (q + (t + 1)) := by
        simpa [Nat.add_assoc] using hstep
      exact hstep'.trans ih

/-- A one-unit transfer from the larger to the smaller dimension raises the sum. -/
theorem pair_exchange_log (f : ℕ → ℝ) (lower : ℕ)
    (hconc : StrictDiscreteConcaveFrom f lower) (p q : ℕ)
    (hq : lower ≤ q) (hpq : q + 2 ≤ p) :
    f p + f q < f (p - 1) + f (q + 1) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show q + 1 ≤ p - 1 by omega)
  have hdrop := increment_strict_drop f lower hconc q t hq
  have hindex : q + (t + 1) = p - 1 := by omega
  rw [hindex, show p - 1 + 1 = p by omega] at hdrop
  linarith

/-- The same transfer raises a positive product when its logarithm is concave. -/
theorem pair_exchange_product (g : ℕ → ℝ) (lower : ℕ)
    (hpos : ∀ n, 0 < g n)
    (hconc : StrictDiscreteConcaveFrom (fun n => Real.log (g n)) lower)
    (p q : ℕ) (hq : lower ≤ q) (hpq : q + 2 ≤ p) :
    g p * g q < g (p - 1) * g (q + 1) := by
  have hlog := pair_exchange_log (fun n => Real.log (g n)) lower hconc p q hq hpq
  apply (Real.log_lt_log_iff (mul_pos (hpos p) (hpos q))
    (mul_pos (hpos (p - 1)) (hpos (q + 1)))).1
  simpa [Real.log_mul (hpos p).ne' (hpos q).ne',
    Real.log_mul (hpos (p - 1)).ne' (hpos (q + 1)).ne'] using hlog

/-- The sum of the sequence values over a list of factor dimensions. -/
def dimensionScore (f : ℕ → ℝ) (dims : List ℕ) : ℝ := (dims.map f).sum

/-- The product of the constants attached to a list of dimensions. -/
def dimensionProduct (g : ℕ → ℝ) (dims : List ℕ) : ℝ := (dims.map g).prod

theorem dimensionProduct_pos (g : ℕ → ℝ) (hpos : ∀ n, 0 < g n)
    (dims : List ℕ) : 0 < dimensionProduct g dims := by
  induction dims with
  | nil => norm_num [dimensionProduct]
  | cons n dims ih => simpa [dimensionProduct] using mul_pos (hpos n) ih

/-- On positive products, logarithms turn the product objective into the score. -/
theorem log_dimensionProduct (g : ℕ → ℝ) (hpos : ∀ n, 0 < g n)
    (dims : List ℕ) :
    Real.log (dimensionProduct g dims) =
      dimensionScore (fun n => Real.log (g n)) dims := by
  induction dims with
  | nil => simp [dimensionProduct, dimensionScore]
  | cons n dims ih =>
      change Real.log (g n * dimensionProduct g dims) =
        Real.log (g n) + dimensionScore (fun n => Real.log (g n)) dims
      rw [Real.log_mul (hpos n).ne' (dimensionProduct_pos g hpos dims).ne', ih]

/-- Erase two selected occurrences and replace them by the balanced pair. -/
def balanceExchange (dims : List ℕ) (p q : ℕ) : List ℕ :=
  (p - 1) :: (q + 1) :: ((dims.erase p).erase q)

theorem balanceExchange_length (dims : List ℕ) (p q : ℕ)
    (hp : p ∈ dims) (hq : q ∈ dims) (hpq : q + 2 ≤ p) :
    (balanceExchange dims p q).length = dims.length := by
  have hqp : q ≠ p := by omega
  have hq' := (List.mem_erase_of_ne hqp).2 hq
  have hpLen : 0 < dims.length := List.length_pos_of_mem hp
  have hqLen : 0 < (dims.erase p).length := List.length_pos_of_mem hq'
  simp only [balanceExchange, List.length_cons,
    List.length_erase_of_mem hq', List.length_erase_of_mem hp] at *
  omega

theorem balanceExchange_sum (dims : List ℕ) (p q : ℕ)
    (hp : p ∈ dims) (hq : q ∈ dims) (hpq : q + 2 ≤ p) :
    (balanceExchange dims p q).sum = dims.sum := by
  have hqp : q ≠ p := by omega
  have hq' := (List.mem_erase_of_ne hqp).2 hq
  have hsumP := List.sum_erase hp
  have hsumQ := List.sum_erase hq'
  simp only [balanceExchange, List.sum_cons]
  omega

theorem balanceExchange_lower (dims : List ℕ) (p q lower : ℕ)
    (hmin : ∀ n ∈ dims, lower ≤ n) (hq : lower ≤ q) (hpq : q + 2 ≤ p) :
    ∀ n ∈ balanceExchange dims p q, lower ≤ n := by
  intro n hn
  simp only [balanceExchange, List.mem_cons] at hn
  rcases hn with rfl | rfl | hn
  · omega
  · omega
  · exact hmin n (List.mem_of_mem_erase (List.mem_of_mem_erase hn))

theorem balanceExchange_score_strict (f : ℕ → ℝ) (lower : ℕ)
    (hconc : StrictDiscreteConcaveFrom f lower) (dims : List ℕ) (p q : ℕ)
    (hp : p ∈ dims) (hq : q ∈ dims) (hql : lower ≤ q) (hpq : q + 2 ≤ p) :
    dimensionScore f dims < dimensionScore f (balanceExchange dims p q) := by
  have hqp : q ≠ p := by omega
  have hq' := (List.mem_erase_of_ne hqp).2 hq
  have hsumP := List.sum_map_erase f hp
  have hsumQ := List.sum_map_erase f hq'
  have hpair := pair_exchange_log f lower hconc p q hql hpq
  simp only [dimensionScore, balanceExchange, List.map_cons, List.sum_cons] at *
  linarith

/-- Every maximizer with fixed total and factor count is balanced.

The only analytic assumption is `hconc`; the other hypotheses say exactly that
`dims` is admissible and maximizes over all admissible lists with the same total
and length.  Repetition is permitted, and the argument erases single occurrences.
-/
theorem maximizer_balanced (f : ℕ → ℝ) (lower : ℕ)
    (hconc : StrictDiscreteConcaveFrom f lower) (dims : List ℕ)
    (hmin : ∀ n ∈ dims, lower ≤ n)
    (hmax : ∀ other : List ℕ, other.length = dims.length →
      other.sum = dims.sum → (∀ n ∈ other, lower ≤ n) →
      dimensionScore f other ≤ dimensionScore f dims) :
    ∀ p ∈ dims, ∀ q ∈ dims, p ≤ q + 1 := by
  intro p hp q hq
  by_contra hbad
  have hpq : q + 2 ≤ p := by omega
  have hnew := hmax (balanceExchange dims p q)
    (balanceExchange_length dims p q hp hq hpq)
    (balanceExchange_sum dims p q hp hq hpq)
    (balanceExchange_lower dims p q lower hmin (hmin q hq) hpq)
  exact (not_lt_of_ge hnew)
    (balanceExchange_score_strict f lower hconc dims p q hp hq (hmin q hq) hpq)

/-- Product maximizers are balanced whenever the logarithms are strictly concave. -/
theorem product_maximizer_balanced (g : ℕ → ℝ) (lower : ℕ)
    (hpos : ∀ n, 0 < g n)
    (hconc : StrictDiscreteConcaveFrom (fun n => Real.log (g n)) lower)
    (dims : List ℕ) (hmin : ∀ n ∈ dims, lower ≤ n)
    (hmax : ∀ other : List ℕ, other.length = dims.length →
      other.sum = dims.sum → (∀ n ∈ other, lower ≤ n) →
      dimensionProduct g other ≤ dimensionProduct g dims) :
    ∀ p ∈ dims, ∀ q ∈ dims, p ≤ q + 1 := by
  apply maximizer_balanced (fun n => Real.log (g n)) lower hconc dims hmin
  intro other hlength hsum hlower
  have hprod := hmax other hlength hsum hlower
  have hlog := Real.log_le_log (dimensionProduct_pos g hpos other) hprod
  simpa only [log_dimensionProduct g hpos other, log_dimensionProduct g hpos dims] using hlog

/-- Specialization of the pair theorem, still conditional on simplex concavity. -/
theorem simplex_pair_exchange_of_concavity
    (hconc : StrictDiscreteConcaveFrom logConstant 2) (p q : ℕ)
    (hq : 2 ≤ q) (hpq : q + 2 ≤ p) :
    simplexConstant p * simplexConstant q <
      simplexConstant (p - 1) * simplexConstant (q + 1) := by
  exact pair_exchange_product simplexConstant 2 simplexConstant_pos hconc p q hq hpq

/-- Simplex product specialization, with the analytic dependency exposed. -/
theorem simplex_product_maximizer_balanced_of_concavity
    (hconc : StrictDiscreteConcaveFrom logConstant 2)
    (dims : List ℕ) (hmin : ∀ n ∈ dims, 2 ≤ n)
    (hmax : ∀ other : List ℕ, other.length = dims.length →
      other.sum = dims.sum → (∀ n ∈ other, 2 ≤ n) →
      dimensionProduct simplexConstant other ≤ dimensionProduct simplexConstant dims) :
    ∀ p ∈ dims, ∀ q ∈ dims, p ≤ q + 1 := by
  exact product_maximizer_balanced simplexConstant 2 simplexConstant_pos hconc dims hmin hmax

end Kiselev.Simplex
