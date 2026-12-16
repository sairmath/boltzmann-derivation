module

public import Boltzmann.Molecule.Definition93ActualSmallAxisVelocitySupport
public import Boltzmann.Molecule.Definition92ActualIncomingVelocityAEConstraint
public import Boltzmann.HardSphere.SmallSpeedPowerCoefficient
public import Boltzmann.Molecule.Definition93ActualOContactSourceTransfer

/-!
# The original small-axis O second-output branch gives a genuine source gain

Locked arXiv:2408.07818v3,
Proposition 9.3(1), complete printed pages 78--79, (9.22)--(9.29).

The original incidence N and its domain/time witness remain distinct from
the actual one-atom incidence M. The literal O top-slot-one contact, small
axis, scaled small relative speed and (9.22) alternative derive a velocity
constraint under the actual retained source. The proved equality of the
FULL O top-slot-one and bottom-slot-one phases holds AE for that SAME
source and fixed tuple, not on arbitrary raw states or ambient volume.
Together these give the incoming constraint needed by the finite-radius
source estimate, without an assumed velocity gap, speed box, AE support,
time window, source identity or L1 premise.

The original first-layer interval has exact width tau, including layer
zero. The radius delta=(3+T)*epsilon^(1-2*upsilon) is bounded by
(3+T)*epsilon^upsilon and then by 3+T, retaining the native ball volume
at radius 3+T and the native sphere factor once. No delta<=1 assumption
is made. The original second-clock/contact witness remains explicit;
constructing it and proving the mixed-fixed cut (9.26), physical indicator
correspondence and full Proposition 9.3 are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSmallAxisOOutputSourceGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- The literal O second-output small-axis branch supplies actual-source
integrability and an explicit epsilon gain for the SAME original test. -/
theorem integrable_and_abs_normalizedIntegral_le_small_axis_O_output
    {M N : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    (layers : LayerData N) (tau : PositiveLayerWidth) (first second : N.Atom)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 ≤ upsilon ∧ upsilon ≤ 1 / 3)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        let z₁ := state.1 (presentation.bottomEdgeAtSlot 0)
        let phase := state.1 (presentation.topEdgeAtSlot 1)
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
    let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
          ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * (B * (3 + T) * (tau.1 : ℝ) *
          (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let delta : ℝ := (3 + T) * epsilon ^ (1 - 2 * upsilon)
  let lower : ℝ := (((layers.atomLayer first).1 : ℝ) - 1) * (tau.1 : ℝ)
  let upper : ℝ := ((layers.atomLayer first).1 : ℝ) * (tau.1 : ℝ)
  have hT : 0 ≤ T := mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
    (NNReal.coe_nonneg tau.1)
  have hdelta : 0 ≤ delta := mul_nonneg (by positivity) (Real.rpow_nonneg he.le _)
  have original_ae := ActualSmallAxisVelocitySupport.ae_velocity_proximity_of_original_small_axis_alternative
    hd schedule hpath presentations one bottom_shape fixed_shape layers tau first second
    (3 : Fin 4) (by decide) (by intro _; decide) he heOne upsilon hupsilon.1
    fixed z₇ Q hQ support
  have phase_ae := ActualOContactSourceTransfer.ae_retainedFixedBottomKernel_O_second_phase_eq
    hd schedule hpath presentations one bottom_shape fixed_shape hO he fixed
  have gap_ae :
      ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
        Q state ≠ 0 →
          ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
            (state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ delta := by
    filter_upwards [original_ae, phase_ae] with state proximity phases
    intro nonzero
    have close := proximity nonzero
    change ‖(state.1 (presentation.topEdgeAtSlot 1)).2 -
      (state.1 (presentation.bottomEdgeAtSlot 0)).2‖ ≤ delta at close
    change state.1 (presentation.topEdgeAtSlot 1) =
      state.1 (presentation.bottomEdgeAtSlot 1) at phases
    rw [phases] at close
    simpa only [norm_sub_rev] using close
  have time_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) : state.2 atom ∈ Set.Icc lower upper := by
    obtain ⟨times, domain, clock, _⟩ := support state nonzero
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 first
    change times first = state.2 atom at clock
    rw [← clock]
    exact ⟨window.1.le, window.2.le⟩
  have low := ActualIncomingVelocityAEConstraint.retainedFixedBottom_bound_of_original_incoming_velocity_ae
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed Q hQ
    B lower upper delta hB hdelta bound time_support gap_ae
  have width : (volume (Set.Icc lower upper)).toReal = (tau.1 : ℝ) := by
    have difference : upper - lower = (tau.1 : ℝ) := by
      dsimp only [upper, lower]
      ring
    rw [Real.volume_Icc, difference, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  have radius : delta ≤ (3 + T) * epsilon ^ upsilon :=
    HardSphere.SmallSpeedPowerCoefficient.small_speed_radius_le
      epsilon upsilon T he heOne hupsilon hT
  have radius_cap : delta ≤ 3 + T := radius.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one he.le heOne hupsilon.1) (by positivity : 0 ≤ 3 + T))
  have ball_le :
      (volume (Metric.closedBall (0 : Velocity d) delta)).toReal ≤
        (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne
      (measure_mono (Metric.closedBall_subset_closedBall radius_cap))
  refine ⟨low.2.1, ?_⟩
  have signed := low.2.2
  rw [width] at signed
  refine signed.trans ?_
  calc
    _ = (B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal) *
        (delta * (volume (Metric.closedBall (0 : Velocity d) delta)).toReal) := by ring
    _ ≤ (B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal) *
        (((3 + T) * epsilon ^ upsilon) *
          (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul radius ball_le ENNReal.toReal_nonneg (by positivity)) (by positivity)
    _ = _ := by ring

end

end Boltzmann.Molecule.ActualSmallAxisOOutputSourceGain
