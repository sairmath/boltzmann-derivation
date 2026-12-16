module

public import Boltzmann.Molecule.Definition93ActualSmallAxisVelocitySupport
public import Boltzmann.Molecule.Definition92ActualCrossVelocityAEConstraint
public import Boltzmann.HardSphere.SmallSpeedPowerCoefficient

/-!
# Original small-axis C cross-contact support gives a source gain

Locked arXiv:2408.07818v3,
Proposition 9.3(1), printed pages 78--79, the small-axis/small-speed branch
following (9.28) and the velocity estimate from (9.22)--(9.29).

The original incidence N, layers and first/second clocks remain distinct
from the actual one-atom source M. Nonzero-Q support supplies both original
incoming speed balls and an original-domain witness with the second contact
of the literal C top-slot-one phase. The original first layer determines
the actual time interval, whose native real volume is exactly tau.

The proved source-support theorem derives the velocity constraint AE for
the SAME original retained measure and fixed tuple; it is not an input.
The actual finite-radius C cross estimate then gives unscaled source L1
and a signed normalized bound. The real-power comparison retains the full
coefficient (2*(3+T))^(d-1), with T from the original layered domain. There
is no premise that this contact radius is at most one.

No first-contact, endpoint-proximity, selected-phase velocity-gap, AE-support,
L1, interval or source-law premise is added. The original second-clock witness remains
explicit: reconstructing it and proving the mixed-fixed cutting law (9.26)
are separate. No physical Delta or full Proposition 9.3 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSmallAxisCrossSourceGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- The original-domain small-axis branch supplies actual C cross-source
integrability and the explicit epsilon gain, without an assumed velocity
constraint or a prescribed local time interval. -/
theorem integrable_and_abs_normalizedIntegral_le_small_axis_cross
    {M N : RawIncidence} {d : ℕ} (hd2 : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData N) (tau : PositiveLayerWidth) (first second : N.Atom)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 ≤ upsilon ∧ upsilon ≤ 1 / 3)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R) (bound : ∀ state, |Q state| ≤ B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        let z₁ := state.1 (presentation.bottomEdgeAtSlot 0)
        let phase := state.1 (presentation.topEdgeAtSlot 1)
        z₁.2 ∈ Metric.closedBall 0 R ∧
        (state.1 (presentation.bottomEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R ∧
        ∃ times : Definition73RealAtomTimes N,
          times ∈ definition73RealAssociatedTimeDomain layers tau ∧
          times first = state.2 atom ∧
          ‖z₁.1 - z₇.1 + times first • (z₁.2 - z₇.2)‖ <
            epsilon ^ (1 - upsilon) / 2 ∧
          (2 * max 1 (max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) *
            ‖z₁.2 - z₇.2‖ < epsilon ^ (1 - upsilon) ∧
          (epsilon ^ (1 - upsilon) ≤ max ‖z₁.1 - z₇.1‖ ‖z₁.2 - z₇.2‖ ∨
            epsilon ^ upsilon ≤ |times first - times second|) ∧
          ‖phase.1 - z₇.1 + times second • (phase.2 - z₇.2)‖ ≤ epsilon) :
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
        ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon *
          (B * (2 * R) * (tau.1 : ℝ) *
            (HardSphere.collisionSphereMeasure d Set.univ).toReal * (2 * R) *
              (2 * (3 + max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ))) ^ (d - 1)) := by
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd2
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let delta : ℝ := (3 + T) * epsilon ^ (1 - 2 * upsilon)
  let a := definition75AtomLayerLowerTime layers tau first
  let b := definition75AtomLayerUpperTime layers tau first
  have hT : 0 ≤ T := mul_nonneg
    (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))
    (NNReal.coe_nonneg tau.1)
  have hdelta : 0 ≤ delta :=
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos he _).le
  have selected_gap :=
    ActualSmallAxisVelocitySupport.ae_velocity_proximity_of_original_small_axis_alternative
      hd schedule hpath presentations one bottom_shape fixed_shape
      layers tau first second (3 : Fin 4) (by decide) (by intro _; decide)
      he heOne upsilon hupsilon.1 fixed z₇ Q hQ
        (fun state nonzero => (support state nonzero).2.2)
  have gap_ae :
      ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
        Q state ≠ 0 →
          ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
            (state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ delta := by
    filter_upwards [selected_gap] with state gap
    intro nonzero
    have selected := gap nonzero
    change ‖(state.1 (presentation.topEdgeAtSlot 1)).2 -
      (state.1 (presentation.bottomEdgeAtSlot 0)).2‖ ≤ delta at selected
    rw [norm_sub_rev]
    exact selected
  have local_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc a b ∧
        (state.1 (presentation.bottomEdgeAtSlot 0)).2 ∈ Metric.closedBall 0 R ∧
        (state.1 (presentation.bottomEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R := by
    have original := support state nonzero
    obtain ⟨times, domain, clock, _⟩ := original.2.2
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 first
    refine ⟨?_, original.1, original.2.1⟩
    change a ≤ state.2 atom ∧ state.2 atom ≤ b
    rw [← clock]
    exact ⟨window.1.le, window.2.le⟩
  have estimate :=
    ActualCrossVelocityAEConstraint.retainedFixedBottom_bound_of_original_cross_velocity_ae
      hd schedule hpath presentations one bottom_shape fixed_shape hC he fixed Q hQ
      B a b R delta hB hR hdelta bound local_support gap_ae
  have interval_width : b - a = (tau.1 : ℝ) := by
    dsimp only [a, b, definition75AtomLayerLowerTime, definition75AtomLayerUpperTime]
    ring
  have interval_real : (volume (Set.Icc a b)).toReal = (tau.1 : ℝ) := by
    rw [Real.volume_Icc, interval_width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  have signed := estimate.2.2
  rw [interval_real] at signed
  have coefficient :=
    (HardSphere.SmallSpeedPowerCoefficient.small_speed_source_coefficients_le
      hd2 epsilon upsilon T he heOne hupsilon hT
      B R (tau.1 : ℝ) (HardSphere.collisionSphereMeasure d Set.univ).toReal 0
      hB hR (NNReal.coe_nonneg tau.1) ENNReal.toReal_nonneg (le_refl 0)).1
  exact ⟨estimate.2.1, signed.trans coefficient⟩

end

end Boltzmann.Molecule.ActualSmallAxisCrossSourceGain
