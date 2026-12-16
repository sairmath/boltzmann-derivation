module

public import Boltzmann.Estimates.PageSixtyTwoStepFiveLogRate
public import Boltzmann.Estimates.Proposition518InitialCapLog

/-!
# All-dimensional initial close-union boundary from spatial density

The spatial-density estimate intended by equations (1.16) and (1.29) controls
the velocity integral of the initial one-particle density almost everywhere
in position.  Printed pages 55--56 then require a local mass estimate near a
finite family of retained positions in the route from (5.79) to (5.81).
This module isolates the exact all-dimensional implication from an explicitly
supplied finite `AESpatialDensityBound`: the mass of the union of closed
epsilon-neighborhoods is bounded by

```text
card(H) * rho * volume(B_d(0, epsilon)).
```

The closed balls preserve the paper's non-strict contact convention.  For
fixed dimension `d`, layer count `L`, and finite spatial-density constant
`rho`, the second theorem combines this estimate with the exact layer-zero
cap recurrence and absorbs the resulting fixed power of `|log epsilon|`
below one positive epsilon threshold.  The threshold precedes the varying
compatible parameter block, density, finite carrier, and anchors.

This is a corrected auxiliary boundary, not the inequality printed as (5.81)
and not Proposition 5.18.  In particular, the module assumes rather than
derives `AESpatialDensityBound`.  It does not obtain that boundary from a
`Bol`/`B0` hypothesis without a lattice cover, remove `LatticeBallsCover`
from existing Main consumers, or connect the premise to
`initialDataAssumptions`.  Its all-dimensional statement starts from the
primitive spatial-density boundary and therefore does not claim an
all-dimensional lattice-cover construction.

The module also does not choose `d`, `L`, `rho`, a compatible parameter
hierarchy, the finite set, or its `H.card <= A 0` proof; prove measurability
or finiteness of a supplied density bound; construct an `f^A(0)`
representation, forest, cumulant, initial-series boundary, or zero-time
estimate; or close the missing connection to the conditional Main capstones.
No gradient assumption is consumed.  The paper caller remains responsible
for all additional scale restrictions and allowed-dependency choices.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Metric Boltzmann.Kinetic
open Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

variable {d : ℕ}

private theorem volume_position_closedBall
    (hd : 0 < d) (x : Boltzmann.Position d) (r : ℝ) :
    volume (closedBall x r) =
      (ENNReal.ofReal r) ^ d * euclideanBallVolumeConstant d := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_closedBall (Fin d) x r, Fintype.card_fin]
  rfl

private theorem nearbyClosedSet_eq_prod
    (x₀ : Boltzmann.Position d) (epsilon : ℝ) :
    {z : Boltzmann.PhasePoint d | dist z.1 x₀ ≤ epsilon} =
      closedBall x₀ epsilon ×ˢ
        (Set.univ : Set (Boltzmann.Velocity d)) := by
  ext z
  simp [Metric.mem_closedBall]

private theorem lintegral_nearbyClosed_le
    {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hf : Measurable f) {rho : ℝ≥0∞} (hrho : AESpatialDensityBound f rho)
    (hd : 0 < d) (x₀ : Boltzmann.Position d) (epsilon : ℝ) :
    (∫⁻ z in {z : Boltzmann.PhasePoint d | dist z.1 x₀ ≤ epsilon},
      f z ∂volume) ≤
      rho * ((ENNReal.ofReal epsilon) ^ d *
        euclideanBallVolumeConstant d) := by
  rw [nearbyClosedSet_eq_prod, Boltzmann.phasePoint_volume_eq_prod,
    ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ hf.aemeasurable]
  calc
    (∫⁻ x in closedBall x₀ epsilon,
        ∫⁻ v, f (x, v) ∂volume ∂volume) ≤
        ∫⁻ _x in closedBall x₀ epsilon, rho ∂volume :=
      lintegral_mono_ae (ae_restrict_of_ae hrho)
    _ = rho * volume (closedBall x₀ epsilon) := by
      rw [setLIntegral_const, mul_comm]
    _ = rho * ((ENNReal.ofReal epsilon) ^ d *
        euclideanBallVolumeConstant d) := by
      rw [volume_position_closedBall hd]

/-- An almost-everywhere spatial-density bound controls the mass of a finite
union of closed position balls in every positive dimension, with no
lattice-cover premise. -/
theorem lintegral_initialCloseUnion_le_of_aeSpatialDensityBound
    {iota : Type*} [DecidableEq iota]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hf : Measurable f) {rho : ℝ≥0∞} (hrho : AESpatialDensityBound f rho)
    (hd : 0 < d) (H : Finset iota)
    (anchor : iota → Boltzmann.Position d) (epsilon : ℝ) :
    (∫⁻ z in ⋃ i : {i // i ∈ H},
        {z : Boltzmann.PhasePoint d |
          dist z.1 (anchor i.1) ≤ epsilon}, f z ∂volume) ≤
      (H.card : ℝ≥0∞) *
        (rho * ((ENNReal.ofReal epsilon) ^ d *
          euclideanBallVolumeConstant d)) := by
  calc
    (∫⁻ z in ⋃ i : {i // i ∈ H},
        {z : Boltzmann.PhasePoint d |
          dist z.1 (anchor i.1) ≤ epsilon}, f z ∂volume) ≤
        ∑' i : {i // i ∈ H},
          ∫⁻ z in {z : Boltzmann.PhasePoint d |
              dist z.1 (anchor i.1) ≤ epsilon}, f z ∂volume := by
      exact lintegral_iUnion_le _ _
    _ ≤ ∑' _i : {i // i ∈ H},
        rho * ((ENNReal.ofReal epsilon) ^ d *
          euclideanBallVolumeConstant d) := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact lintegral_nearbyClosed_le hf hrho hd
        (anchor i.1) epsilon
    _ = (H.card : ℝ≥0∞) *
        (rho * ((ENNReal.ofReal epsilon) ^ d *
          euclideanBallVolumeConstant d)) := by
      rw [tsum_fintype]
      simp [nsmul_eq_mul]

/-- Fixing `d`, `L`, and a finite spatial-density constant before the
threshold gives the corrected close-union power bound for every later
compatible parameter block and every carrier already known to have
cardinality at most `A 0`. -/
theorem exists_pos_initialCloseUnion_lintegral_le_rpow_of_A_zero_of_aeSpatialDensityBound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {iota : Type*} [DecidableEq iota]
          (f : Boltzmann.PhasePoint d → ℝ≥0∞),
          Measurable f → AESpatialDensityBound f rho →
          ∀ (H : Finset iota), H.card ≤ parameters.A 0 →
            ∀ (anchor : iota → Boltzmann.Position d),
              (∫⁻ z in ⋃ i : {i // i ∈ H},
                  {z : Boltzmann.PhasePoint d |
                    dist z.1 (anchor i.1) ≤ parameters.epsilon},
                  f z ∂volume) ≤
                ENNReal.ofReal
                  (parameters.epsilon ^ ((d : ℝ) - (1 : ℝ) / 2)) := by
  let constant : ℝ≥0∞ := rho * euclideanBallVolumeConstant d
  have hconstant : constant ≠ ⊤ :=
    ENNReal.mul_ne_top hrho_top ENNReal.ofReal_ne_top
  have hrate : (d : ℝ) - (1 : ℝ) / 2 < (d : ℝ) := by
    linarith
  obtain ⟨epsilon0, hepsilon0, hscalar⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      constant hconstant ((((10 * d) ^ 2) ^ L : ℕ) : ℝ) (d : ℝ)
        ((d : ℝ) - (1 : ℝ) / 2) hrate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon_le iota inst f hf hrho H hHA anchor
  letI : DecidableEq iota := inst
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hunion :=
    lintegral_initialCloseUnion_le_of_aeSpatialDensityBound
      hf hrho hdpos H anchor parameters.epsilon
  have hcard : (H.card : ℝ) ≤
      |Real.log parameters.epsilon| ^
        ((((10 * d) ^ 2) ^ L : ℕ) : ℝ) :=
    proposition518_finset_card_cast_le_absLog_rpow_of_le_A_zero_fixedScales
      d L parameters hdimension hL H hHA
  have hcard_ennreal : (H.card : ℝ≥0∞) ≤
      ENNReal.ofReal
        (|Real.log parameters.epsilon| ^
          ((((10 * d) ^ 2) ^ L : ℕ) : ℝ)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard
  have hepsilon :
      ENNReal.ofReal (parameters.epsilon ^ (d : ℝ)) =
        ENNReal.ofReal parameters.epsilon ^ d := by
    rw [← ENNReal.ofReal_rpow_of_pos parameters.epsilon_positive]
    exact ENNReal.rpow_natCast _ d
  calc
    (∫⁻ z in ⋃ i : {i // i ∈ H},
        {z : Boltzmann.PhasePoint d |
          dist z.1 (anchor i.1) ≤ parameters.epsilon}, f z ∂volume) ≤
        (H.card : ℝ≥0∞) *
          (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
            euclideanBallVolumeConstant d)) := hunion
    _ ≤ ENNReal.ofReal
          (|Real.log parameters.epsilon| ^
            ((((10 * d) ^ 2) ^ L : ℕ) : ℝ)) *
          (rho * ((ENNReal.ofReal parameters.epsilon) ^ d *
            euclideanBallVolumeConstant d)) :=
      mul_le_mul' hcard_ennreal le_rfl
    _ = constant * ENNReal.ofReal
          (|Real.log parameters.epsilon| ^
          ((((10 * d) ^ 2) ^ L : ℕ) : ℝ)) *
          ENNReal.ofReal (parameters.epsilon ^ (d : ℝ)) := by
      rw [hepsilon]
      ring
    _ ≤ ENNReal.ofReal
          (parameters.epsilon ^ ((d : ℝ) - (1 : ℝ) / 2)) :=
      hscalar parameters.epsilon parameters.epsilon_positive hepsilon_le

end

end Boltzmann.Estimates
