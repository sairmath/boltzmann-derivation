module

public import Boltzmann.Estimates.LatticeBallsCoverDimension
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positive finite mass invisible to the original Euclidean Bol norm

Historical printed source, superseded by the author radius correction: arXiv:2408.07818v3, equation (1.15) and the conversion of
the Bol bound to an L1 bound after equation (6.2), printed pages 6 and 62.
The norm and lattice cells below are the EXISTING Euclidean closed-unit-ball
definitions. No cube, refined lattice, changed radius, or auxiliary norm is
substituted for them.

The position center has every coordinate equal to one half. In dimensions
at least five, its open ball of radius 1/16 misses EVERY original lattice
cell: the squared distance of the center from any lattice point is at least
d/4, while an intersection would force distance less than 17/16. Take the
indicator of that position ball times the open velocity unit ball. Its
ordinary phase volume is positive and finite, but all original local
suprema, and hence the original Bol norm, vanish for every real beta.

This concerns only the explicitly named legacy unit-radius seminorm.
The corrected radius-sqrt(d) Bol norm covers every dimension.

This strengthens the existing cover obstruction to an actual measurable
finite-mass counterexample to norm domination. It neither changes project
definitions nor claims to refute the source's main theorem or to supply
data satisfying every other hypothesis of that theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Metric Boltzmann.Kinetic
open scoped ENNReal BigOperators

noncomputable section

/-- The literal center of the original integer lattice cell. -/
def originalBolHoleCenter (d : ℕ) : Boltzmann.Position d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ ↦ (1 : ℝ) / 2)

/-- A bounded phase-space carrier with an explicit open position hole
and the original Euclidean open velocity unit ball. -/
def originalBolUncoveredPhaseSet (d : ℕ) : Set (Boltzmann.PhasePoint d) :=
  ball (originalBolHoleCenter d) ((1 : ℝ) / 16) ×ˢ
    ball (0 : Boltzmann.Velocity d) 1

/-- The actual nonnegative density: one on the displayed product, zero
elsewhere. Its definition contains no covering or positivity assumption. -/
def originalBolUncoveredDensity (d : ℕ) : Boltzmann.PhasePoint d → ℝ≥0∞ :=
  (originalBolUncoveredPhaseSet d).indicator (fun _ ↦ 1)

private theorem originalBolHoleCenter_lattice_norm_sq_lower
    {d : ℕ} (k : Fin d → ℤ) :
    (d : ℝ) / 4 ≤ ‖originalBolHoleCenter d - latticePosition k‖ ^ 2 := by
  have coordinate : ∀ i : Fin d,
      (1 : ℝ) / 2 ≤ |(1 : ℝ) / 2 - (k i : ℝ)| := by
    intro i
    have nearest := round_le ((1 : ℝ) / 2) (k i)
    norm_num at nearest
    exact nearest
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    (d : ℝ) / 4 = ∑ _i : Fin d, ((1 : ℝ) / 2) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ ∑ i : Fin d, ((originalBolHoleCenter d - latticePosition k) i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _member
      have absolute : (1 : ℝ) / 2 ≤
          |(originalBolHoleCenter d - latticePosition k) i| := by
        simpa [originalBolHoleCenter, latticePosition] using coordinate i
      nlinarith [sq_abs ((originalBolHoleCenter d - latticePosition k) i),
        abs_nonneg ((originalBolHoleCenter d - latticePosition k) i)]

/-- This whole open product, not just its center, is disjoint from EVERY
original Euclidean closed-unit lattice cell in dimensions at least five. -/
theorem originalBolUncoveredPhaseSet_disjoint_latticeCell
    {d : ℕ} (hd : 5 ≤ d) (k : Fin d → ℤ) :
    Disjoint (originalBolUncoveredPhaseSet d) (legacyUnitLatticeCell d k) := by
  refine Set.disjoint_left.mpr ?_
  intro z inside cell
  have close : dist (originalBolHoleCenter d) z.1 < (1 : ℝ) / 16 := by
    have positionIn : z.1 ∈ ball (originalBolHoleCenter d) ((1 : ℝ) / 16) := inside.1
    simpa only [Metric.mem_ball, dist_comm] using positionIn
  have nearLattice : dist z.1 (latticePosition k) ≤ 1 := by
    rw [dist_eq_norm]
    exact cell
  have centerNear : dist (originalBolHoleCenter d) (latticePosition k) < (17 : ℝ) / 16 :=
    (dist_triangle (originalBolHoleCenter d) z.1 (latticePosition k)).trans_lt (by linarith)
  rw [dist_eq_norm] at centerNear
  have squareUpper : ‖originalBolHoleCenter d - latticePosition k‖ ^ 2 <
      ((17 : ℝ) / 16) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr centerNear
  have squareLower := originalBolHoleCenter_lattice_norm_sq_lower k
  have dimension : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

/-- Both factors are literal open balls, so their phase-space product is
measurable without any dimension restriction. -/
theorem measurableSet_originalBolUncoveredPhaseSet (d : ℕ) :
    MeasurableSet (originalBolUncoveredPhaseSet d) :=
  measurableSet_ball.prod measurableSet_ball

/-- Positivity and finiteness are DERIVED for ordinary phase volume:
the exact position and velocity factors both have positive finite volume. -/
theorem volume_originalBolUncoveredPhaseSet_pos_lt_top (d : ℕ) :
    0 < volume (originalBolUncoveredPhaseSet d) ∧
      volume (originalBolUncoveredPhaseSet d) < ⊤ := by
  rw [originalBolUncoveredPhaseSet, Boltzmann.phasePoint_volume_eq_prod, Measure.prod_prod]
  constructor
  · exact ENNReal.mul_pos
      (Metric.measure_ball_pos volume (originalBolHoleCenter d) (by norm_num)).ne'
      (Metric.measure_ball_pos volume (0 : Boltzmann.Velocity d) (by norm_num)).ne'
  · exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

/-- The explicit finite-mass density is genuinely measurable. -/
theorem measurable_originalBolUncoveredDensity (d : ℕ) :
    Measurable (originalBolUncoveredDensity d) :=
  measurable_const.indicator (measurableSet_originalBolUncoveredPhaseSet d)

/-- The integral is the exact ordinary volume of the explicit hole
carrier; it is not inferred from a merely nonempty exceptional set. -/
theorem lintegral_originalBolUncoveredDensity (d : ℕ) :
    (∫⁻ z : Boltzmann.PhasePoint d, originalBolUncoveredDensity d z ∂volume) =
      volume (originalBolUncoveredPhaseSet d) :=
  lintegral_indicator_one (measurableSet_originalBolUncoveredPhaseSet d)

/-- The displayed density has strictly positive, finite actual mass. -/
theorem lintegral_originalBolUncoveredDensity_pos_lt_top (d : ℕ) :
    0 < (∫⁻ z : Boltzmann.PhasePoint d, originalBolUncoveredDensity d z ∂volume) ∧
      (∫⁻ z : Boltzmann.PhasePoint d, originalBolUncoveredDensity d z ∂volume) < ⊤ := by
  rw [lintegral_originalBolUncoveredDensity]
  exact volume_originalBolUncoveredPhaseSet_pos_lt_top d

/-- Every original weighted local supremum is zero on this actual
density. The conclusion holds for ALL real beta, not just positive beta. -/
theorem bolNorm_originalBolUncoveredDensity_eq_zero
    {d : ℕ} (hd : 5 ≤ d) (beta : ℝ) :
    legacyUnitBolNorm beta (originalBolUncoveredDensity d) = 0 := by
  have localZero : ∀ k : Fin d → ℤ,
      legacyUnitBolLocalSup beta (originalBolUncoveredDensity d) k = 0 := by
    intro k
    apply ENNReal.iSup_eq_zero.mpr
    intro z
    have outside : z.1 ∉ originalBolUncoveredPhaseSet d := fun member ↦
      (Set.disjoint_left.mp (originalBolUncoveredPhaseSet_disjoint_latticeCell hd k)
        member) z.2
    change maxwellianWeight beta z.1 *
      (originalBolUncoveredPhaseSet d).indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1 = 0
    rw [Set.indicator_of_notMem outside, mul_zero]
  change (∑' k : Fin d → ℤ, legacyUnitBolLocalSup beta (originalBolUncoveredDensity d) k) = 0
  calc
    _ = ∑' _k : Fin d → ℤ, (0 : ℝ≥0∞) := tsum_congr localZero
    _ = 0 := tsum_zero

/-- An actual measurable counterexample to positive-mass detection by
the ORIGINAL Bol norm in every dimension at least five. -/
theorem exists_measurable_positive_finite_mass_zero_bolNorm
    {d : ℕ} (hd : 5 ≤ d) :
    ∃ g : Boltzmann.PhasePoint d → ℝ≥0∞,
      Measurable g ∧ 0 < (∫⁻ z, g z ∂volume) ∧
        (∫⁻ z, g z ∂volume) < ⊤ ∧ ∀ beta : ℝ, legacyUnitBolNorm beta g = 0 := by
  refine ⟨originalBolUncoveredDensity d, measurable_originalBolUncoveredDensity d, ?_, ?_, ?_⟩
  · exact (lintegral_originalBolUncoveredDensity_pos_lt_top d).1
  · exact (lintegral_originalBolUncoveredDensity_pos_lt_top d).2
  · exact bolNorm_originalBolUncoveredDensity_eq_zero hd

end

end Boltzmann.Estimates
