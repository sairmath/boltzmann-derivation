module

public import Boltzmann.Molecule.Definition93ActualSmallAxisVelocitySupport
public import Boltzmann.Molecule.Definition92ActualFirstSerialVelocityAEConstraint
public import Boltzmann.HardSphere.SmallSpeedPowerCoefficient

/-!
# The original small-axis C first-output branch gives a source gain

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the small-axis/small-speed branch of the proof after
(9.28), using the literal alternative (9.22) and (9.29), printed pages 78--79.

The original layered incidence N is not identified with the one-atom source
M. Its nonzero-Q clock witness yields the original first-layer interval of
exact width tau. The actual-source support theorem derives the selected
C first-output velocity gap from the small axis, correctly scaled small
relative speed, literal (9.22), and the original second contact.

The measurable AE-gap consumer then gives raw source L1 and a signed bound
for the SAME Q and supplied fixed tuple. The original second incoming ball
is retained at its arbitrary real radius R; no fixed-speed bound is added.
Only the contact radius's epsilon exponent is weakened, retaining 3+T and
without assuming delta≤1. No dimension restriction beyond d>0 is needed.

There is no selected-phase velocity-gap, time-window, source-AE or L1 input.
Reconstruction of the explicit original second-clock witness and the native
mixed-fixed cutting identity (9.26) remain separate. No complete P9.3 or
physical Delta conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSmallAxisFirstSerialSourceGain

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- The original small-axis witness supplies actual C first-output source
integrability and the explicit gain with the unchanged second velocity ball. -/
theorem integrable_and_abs_normalizedIntegral_le_small_axis_first_serial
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
    (hC : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .C)
    (layers : LayerData N) (tau : PositiveLayerWidth) (first second : N.Atom)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 ≤ upsilon ∧ upsilon ≤ 1 / 3)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B R : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        let z₁ := state.1 (presentation.bottomEdgeAtSlot 0)
        let phase := state.1 (presentation.topEdgeAtSlot 0)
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
    let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ∧
      |definition73AssociatedEpsilonFactor d M epsilon *
          ∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed| ≤
        epsilon ^ upsilon * (B * (3 + T) * (tau.1 : ℝ) *
          (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (volume (Metric.closedBall (0 : Velocity d) R)).toReal) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let T : ℝ := max 1 (layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let delta : ℝ := (3 + T) * epsilon ^ (1 - 2 * upsilon)
  let lower := definition75AtomLayerLowerTime layers tau first
  let upper := definition75AtomLayerUpperTime layers tau first
  have hT : 0 ≤ T := mul_nonneg
    (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))
    (NNReal.coe_nonneg tau.1)
  have hdelta : 0 ≤ delta :=
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos he _).le
  have legal : M.atomKind atom = .O → (2 : Fin 4) ≠ 2 := by
    intro hO
    have impossible : AtomKind.C = .O := hC.symm.trans hO
    cases impossible
  have original_ae :=
    ActualSmallAxisVelocitySupport.ae_velocity_proximity_of_original_small_axis_alternative
      hd schedule hpath presentations one bottom_shape fixed_shape
      layers tau first second (2 : Fin 4) (by decide) legal
      he heOne upsilon hupsilon.1 fixed z₇ Q hQ
        (fun state nonzero => (support state nonzero).2)
  have gap_ae :
      ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
        Q state ≠ 0 →
          ‖(state.1 (presentation.bottomEdgeAtSlot 0)).2 -
            (state.1 (presentation.topEdgeAtSlot 0)).2‖ ≤ delta := by
    filter_upwards [original_ae] with state proximity
    intro nonzero
    have close := proximity nonzero
    change ‖(state.1 (presentation.topEdgeAtSlot 0)).2 -
      (state.1 (presentation.bottomEdgeAtSlot 0)).2‖ ≤ delta at close
    rw [norm_sub_rev]
    exact close
  have local_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : Q state ≠ 0) :
      state.2 atom ∈ Set.Icc lower upper ∧
        (state.1 (presentation.bottomEdgeAtSlot 1)).2 ∈ Metric.closedBall 0 R := by
    have original := support state nonzero
    obtain ⟨times, domain, clock, _⟩ := original.2
    have window := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 first
    refine ⟨?_, original.1⟩
    change lower ≤ state.2 atom ∧ state.2 atom ≤ upper
    change times first = state.2 atom at clock
    rw [← clock]
    exact ⟨window.1.le, window.2.le⟩
  have estimate :=
    ActualFirstSerialVelocityAEConstraint.retainedFixedBottom_bound_of_original_first_serial_velocity_ae
      hd schedule hpath presentations one bottom_shape fixed_shape hC he fixed Q hQ
      B lower upper delta R hB hdelta bound local_support gap_ae
  have interval_width : upper - lower = (tau.1 : ℝ) := by
    dsimp only [lower, upper, definition75AtomLayerLowerTime, definition75AtomLayerUpperTime]
    ring
  have interval_real : (volume (Set.Icc lower upper)).toReal = (tau.1 : ℝ) := by
    rw [Real.volume_Icc, interval_width, ENNReal.toReal_ofReal (NNReal.coe_nonneg tau.1)]
  have radius : delta ≤ (3 + T) * epsilon ^ upsilon :=
    HardSphere.SmallSpeedPowerCoefficient.small_speed_radius_le
      epsilon upsilon T he heOne hupsilon hT
  have signed := estimate.2.2
  rw [interval_real] at signed
  refine ⟨estimate.2.1, signed.trans ?_⟩
  calc
    _ = (B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal) * delta := by ring
    _ ≤ (B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (volume (Metric.closedBall (0 : Velocity d) R)).toReal) *
        ((3 + T) * epsilon ^ upsilon) :=
      mul_le_mul_of_nonneg_left radius (by positivity)
    _ = _ := by ring

end

end Boltzmann.Molecule.ActualSmallAxisFirstSerialSourceGain
