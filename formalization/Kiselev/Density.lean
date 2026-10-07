import Kiselev.SimplexConstants
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
An infinite-dimensional comparison: the logarithmic density has its unique
maximum at dimension 13. The tail is controlled by a derivative estimate, not
by a finite scan. Compilation status is recorded in notes/lean-density-gaps.md.
-/

namespace Kiselev.Simplex

open Set

noncomputable def logTrapezoidGap (x : ℝ) : ℝ :=
  (x - x⁻¹) / 2 - Real.log x

lemma logTrapezoidGap_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logTrapezoidGap ((x - 1) ^ 2 / (2 * x ^ 2)) x := by
  change HasDerivAt (fun y : ℝ => (y - y⁻¹) / 2 - Real.log y)
    ((x - 1) ^ 2 / (2 * x ^ 2)) x
  convert (((hasDerivAt_id x).sub ((hasDerivAt_id x).inv hx.ne')).div_const 2).sub
    (Real.hasDerivAt_log hx.ne') using 1
  all_goals first
    | (funext y; simp)
    | (simp only [id_eq]; field_simp [hx.ne']; ring)

lemma logTrapezoidGap_strictMono : StrictMonoOn logTrapezoidGap (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (1 : ℝ))
  · intro x hx
    exact (logTrapezoidGap_hasDerivAt (by have := hx; simp only [mem_Ici] at this; linarith)).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ici, mem_Ioi] at hx
    rw [(logTrapezoidGap_hasDerivAt (by linarith : 0 < x)).deriv]
    exact div_pos (sq_pos_of_ne_zero (by linarith)) (by positivity)

lemma log_lt_trapezoid {x : ℝ} (hx : 1 < x) :
    Real.log x < (x - x⁻¹) / 2 := by
  have h := logTrapezoidGap_strictMono (by simp) (by simp; linarith) hx
  have hz : logTrapezoidGap 1 = 0 := by norm_num [logTrapezoidGap]
  rw [hz] at h
  dsimp [logTrapezoidGap] at h
  linarith

noncomputable def logIncrement (x : ℝ) : ℝ :=
  Real.log (x + 2) + (x - 1) * Real.log (x + 1) - x * Real.log x

lemma logIncrement_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logIncrement
      (Real.log (x + 1) - Real.log x - (x + 3) / ((x + 1) * (x + 2))) x := by
  have h₁ : x + 1 ≠ 0 := by linarith
  have h₂ : x + 2 ≠ 0 := by linarith
  change HasDerivAt
    (fun y : ℝ => Real.log (y + 2) + (y - 1) * Real.log (y + 1) - y * Real.log y)
    (Real.log (x + 1) - Real.log x - (x + 3) / ((x + 1) * (x + 2))) x
  convert ((((hasDerivAt_id x).add_const 2).log h₂).add
    (((hasDerivAt_id x).sub_const 1).mul (((hasDerivAt_id x).add_const 1).log h₁))).sub
      ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')) using 1
  all_goals first
    | (funext y; simp)
    | (simp only [id_eq]; field_simp [hx.ne', h₁, h₂]; ring)

lemma logIncrement_deriv_neg {x : ℝ} (hx : 2 ≤ x) :
    deriv logIncrement x < 0 := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x + 1 := by linarith
  have hx₂ : 0 < x + 2 := by linarith
  have hratio : 1 < (x + 1) / x := (lt_div_iff₀ hx₀).2 (by linarith)
  have hlog : Real.log (x + 1) - Real.log x <
      ((x + 1) / x - x / (x + 1)) / 2 := by
    rw [← Real.log_div hx₁.ne' hx₀.ne']
    simpa only [inv_div] using log_lt_trapezoid hratio
  have halgebra : ((x + 1) / x - x / (x + 1)) / 2 =
      (2 * x + 1) / (2 * x * (x + 1)) := by
    field_simp [hx₀.ne', hx₁.ne']
    ring
  have hbound : (2 * x + 1) / (2 * x * (x + 1)) ≤
      (x + 3) / ((x + 1) * (x + 2)) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * x * (x + 1))
      (by positivity : 0 < (x + 1) * (x + 2))).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (le_of_lt hx₁)]
  rw [halgebra] at hlog
  rw [(logIncrement_hasDerivAt hx₀).deriv]
  linarith

lemma logIncrement_strictAnti : StrictAntiOn logIncrement (Ici 2) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (2 : ℝ))
  · intro x hx
    exact (logIncrement_hasDerivAt (by have := hx; simp only [mem_Ici] at this; linarith)).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ici, mem_Ioi] at hx
    exact logIncrement_deriv_neg (le_of_lt hx)

lemma logConstant_formula (d : ℕ) (hd : 0 < d) :
    logConstant d = Real.log ((d : ℝ) + 1) +
      (d : ℝ) * Real.log d - Real.log (d.factorial : ℝ) := by
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd₁ : (d : ℝ) + 1 ≠ 0 := by positivity
  have hf : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  unfold logConstant simplexConstant
  rw [Real.log_div (mul_ne_zero hd₁ (pow_ne_zero d hd₀)) hf,
    Real.log_mul hd₁ (pow_ne_zero d hd₀), Real.log_pow]

lemma logConstant_succ_sub (d : ℕ) (hd : 0 < d) :
    logConstant (d + 1) - logConstant d = logIncrement d := by
  have hd₁ : (d : ℝ) + 1 ≠ 0 := by positivity
  have hf : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  rw [logConstant_formula (d + 1) (by omega), logConstant_formula d hd,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Real.log_mul hd₁ hf]
  dsimp [logIncrement]
  ring_nf

lemma logConstant_strict_concave (d : ℕ) (hd : 2 ≤ d) :
    logConstant (d + 2) - logConstant (d + 1) <
      logConstant (d + 1) - logConstant d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := logIncrement_strictAnti (by simpa using hdR)
    (by simp only [mem_Ici]; linarith : (d : ℝ) + 1 ∈ Ici 2)
    (by linarith : (d : ℝ) < (d : ℝ) + 1)
  have h₀ := logConstant_succ_sub d (by omega)
  have h₁ := logConstant_succ_sub (d + 1) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one] at h₁
  rw [show d + 2 = (d + 1) + 1 by omega, h₁, h₀]
  exact h

noncomputable def slopeNumerator (d : ℕ) : ℝ :=
  (d : ℝ) * logConstant (d + 1) - ((d : ℝ) + 1) * logConstant d

lemma slopeNumerator_succ_sub (d : ℕ) (hd : 0 < d) :
    slopeNumerator (d + 1) - slopeNumerator d =
      ((d : ℝ) + 1) * (logIncrement ((d : ℝ) + 1) - logIncrement d) := by
  have h₀ := logConstant_succ_sub d hd
  have h₁ := logConstant_succ_sub (d + 1) (by omega)
  norm_num only [Nat.cast_add, Nat.cast_one] at h₁
  rw [← h₁, ← h₀]
  dsimp [slopeNumerator]
  norm_num only [Nat.cast_add, Nat.cast_one]
  ring

lemma slopeNumerator_succ_lt (d : ℕ) (hd : 2 ≤ d) :
    slopeNumerator (d + 1) < slopeNumerator d := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := logIncrement_strictAnti (by simpa using hdR)
    (by simp only [mem_Ici]; linarith : (d : ℝ) + 1 ∈ Ici 2) (by linarith : (d : ℝ) < (d : ℝ) + 1)
  have hgap : logIncrement ((d : ℝ) + 1) - logIncrement d < 0 := sub_neg.mpr h
  have hmul := mul_neg_of_pos_of_neg (by positivity : 0 < (d : ℝ) + 1) hgap
  rw [← slopeNumerator_succ_sub d (by omega)] at hmul
  linarith

lemma slopeNumerator_antitone (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    slopeNumerator n ≤ slopeNumerator m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
      exact (slopeNumerator_succ_lt n (by omega)).le.trans ih

lemma slopeNumerator_one_pos : 0 < slopeNumerator 1 := by
  have h : (simplexConstant 1) ^ 2 < simplexConstant 2 := by
    norm_num [simplexConstant, Nat.factorial]
  have hlog := Real.log_lt_log (pow_pos (simplexConstant_pos 1) 2) h
  rw [Real.log_pow] at hlog
  norm_num [slopeNumerator, logConstant] at *
  linarith

lemma slopeNumerator_twelve_pos : 0 < slopeNumerator 12 := by
  have hlog := Real.log_lt_log (pow_pos (simplexConstant_pos 12) 13)
    thirteen_beats_twelve
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  norm_num [slopeNumerator, logConstant]
  linarith

lemma slopeNumerator_thirteen_neg : slopeNumerator 13 < 0 := by
  have hlog := Real.log_lt_log (pow_pos (simplexConstant_pos 14) 13)
    thirteen_beats_fourteen
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  norm_num [slopeNumerator, logConstant]
  linarith

lemma slopeNumerator_pos_before_thirteen (d : ℕ) (hd : 0 < d) (h : d < 13) :
    0 < slopeNumerator d := by
  by_cases hd₁ : d = 1
  · simpa [hd₁] using slopeNumerator_one_pos
  · exact slopeNumerator_twelve_pos.trans_le
      (slopeNumerator_antitone d 12 (by omega) (by omega))

lemma slopeNumerator_neg_from_thirteen (d : ℕ) (hd : 13 ≤ d) :
    slopeNumerator d < 0 :=
  (slopeNumerator_antitone 13 d (by omega) hd).trans_lt slopeNumerator_thirteen_neg

lemma density_succ_lt_before_thirteen (d : ℕ) (hd : 0 < d) (h : d < 13) :
    density d < density (d + 1) := by
  have hnum := slopeNumerator_pos_before_thirteen d hd h
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold density
  apply (div_lt_div_iff₀ hdR (by positivity : 0 < ((d + 1 : ℕ) : ℝ))).2
  dsimp [slopeNumerator] at hnum
  norm_num only [Nat.cast_add, Nat.cast_one]
  nlinarith

lemma density_succ_lt_from_thirteen (d : ℕ) (hd : 13 ≤ d) :
    density (d + 1) < density d := by
  have hnum := slopeNumerator_neg_from_thirteen d hd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold density
  apply (div_lt_div_iff₀ (by positivity : 0 < ((d + 1 : ℕ) : ℝ)) hdR).2
  dsimp [slopeNumerator] at hnum
  norm_num only [Nat.cast_add, Nat.cast_one]
  nlinarith

lemma density_le_before_thirteen (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hn : n ≤ 13) : density m ≤ density n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
      have ih' := ih (by omega)
      exact ih'.trans (density_succ_lt_before_thirteen n (by omega) (by omega)).le

lemma density_le_from_thirteen (m n : ℕ) (hm : 13 ≤ m) (hmn : m ≤ n) :
    density n ≤ density m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
      exact (density_succ_lt_from_thirteen n (by omega)).le.trans ih

theorem density_lt_thirteen (d : ℕ) (hd : 0 < d) (hne : d ≠ 13) :
    density d < density 13 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (density_succ_lt_before_thirteen d hd h).trans_le
      (density_le_before_thirteen (d + 1) 13 (by omega) (by omega) (by omega))
  · exact (density_le_from_thirteen 14 d (by omega) (by omega)).trans_lt
      (by simpa using density_succ_lt_from_thirteen 13 (by omega))

theorem density_le_thirteen (d : ℕ) (hd : 0 < d) : density d ≤ density 13 := by
  by_cases h : d = 13
  · simp [h]
  · exact (density_lt_thirteen d hd h).le

theorem density_eq_thirteen_iff (d : ℕ) (hd : 0 < d) :
    density d = density 13 ↔ d = 13 := by
  constructor
  · intro h
    by_contra hne
    exact (density_lt_thirteen d hd hne).ne h
  · rintro rfl
    rfl

end Kiselev.Simplex

#print axioms Kiselev.Simplex.logConstant_strict_concave
#print axioms Kiselev.Simplex.density_lt_thirteen
#print axioms Kiselev.Simplex.density_le_thirteen
#print axioms Kiselev.Simplex.density_eq_thirteen_iff
