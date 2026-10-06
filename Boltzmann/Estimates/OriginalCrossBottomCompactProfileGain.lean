module

public import Boltzmann.Estimates.OriginalCrossBottomActualBoundaryTestGain
public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit
public import Boltzmann.Molecule.Definition73CanonicalResidualProfile

/-!
# Actual original cross-bottom compact profile limit with logarithmic gain


Locked arXiv:2408.07818v3, Definition 7.3(4), equations (7.3)--(7.6),
printed64--65, and Proposition 9.3(2), Case 2, printed78--81,
(9.23)/(9.35)--(9.40). The canonical positive compact unit-mass residual
profiles use ONE common scale. The complete original continuous compact Q
and the ALL-fixed boundary test are unchanged throughout the limit.

The existing nonfull joint convergence theorem identifies the actual
scheduled regular-source pairing. The actual absolute weighted-marginal
gain supplies the signed boundary-test estimate; boundary L1 is derived
from continuity and compact support, not supplied as a premise. Neither
the source nor the boundary measure is assumed to have finite total mass.

This is a compact-test distributional consequence for the literal printed
profile and flux approximation. It does not assert a pointwise physical
fiber identity, arbitrary discontinuous physical-indicator convergence,
different residual scaling rates, or the other cases of Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossBottomCompactProfileGain

open Classical MeasureTheory Filter
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped ENNReal Topology

noncomputable section

/-- The original common-scale compact profile integrals converge to the
actual normalized signed pairing, whose exact limit has the native L1
boundary-test logarithmic bound. All original fixed labels and clocks
remain in the SAME test and source. -/
theorem tendsto_normalized_profile_and_abs_boundary_test_le_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d) (tau : PositiveLayerWidth)
    (hsmall :
      let unitVolume :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)
      let S :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
      let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
      epsilon ≤ min (1 / 64) (Real.exp (-(max 1 K))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (bound : ∀ state, |Q state| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
    (phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ)
    (continuousPhi : Continuous phi) (compactPhi : HasCompactSupport phi) :
    let limitValue := definition73AssociatedEpsilonFactor d data.incidence epsilon *
      ∫ state, Q state * phi (definition73RestrictFixedPhase d data.incidence state.1)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    Tendsto (fun scale : ℝ =>
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ input : Definition73RealAssociatedVariables d data.incidence ×
            Definition73FixedPhaseConfiguration d data.incidence,
          (Q (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2) *
            phi input.2) *
            (definition73AllEdgeProfileFluxProduct presentations epsilon
              (definition73ScaledLocalResidualProfiles
                (fun _ => definition73CanonicalLocalResidualProfile d) scale)
              (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
                input.1.2)).toReal
          ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod
            (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))))
      atTop (𝓝 limitValue) ∧
    |limitValue| ≤
      (epsilon ^ upsilon * |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)) *
        ∫ fixed : Definition73FixedPhaseConfiguration d data.incidence, |phi fixed| := by
  let source := schedule.definition73ScheduledRegularJointMeasure
    (d := d) presentations epsilon
  let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := data.incidence)
  let test := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    Q state * phi (definition73RestrictFixedPhase d data.incidence state.1)
  let jointTest := fun input : Definition73RealAssociatedVariables d data.incidence ×
      Definition73FixedPhaseConfiguration d data.incidence =>
    Q (chart.symm input) * phi input.2
  have pullbackCompact : HasCompactSupport (fun input => Q (chart.symm input)) :=
    compactQ.comp_homeomorph
      (nonfullFixedCoordinateHomeomorph (d := d) (M := data.incidence)).symm
  have jointContinuous : Continuous jointTest :=
    (continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm).mul
      (continuousPhi.comp continuous_snd)
  have jointCompact : HasCompactSupport jointTest := pullbackCompact.mul_right
  have phiL1 : Integrable phi boundaryVolume :=
    continuousPhi.integrable_of_hasCompactSupport compactPhi
  have target :
      (∫ input, jointTest input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
      ∫ state, test state ∂source := by
    rw [nonfullFixedRegularJointMeasure, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun state => by
      change Q (chart.symm (chart state)) * phi ((chart state).2) = test state
      rw [chart.symm_apply_apply]
      rfl
  have convergence := tendsto_integral_scaledProfileFluxProduct_nonfull_joint_compact
    schedule wellFormed.linePathWellFormed presentations (by omega) he
    jointTest jointContinuous jointCompact
    (fun _ => definition73CanonicalLocalResidualProfile d)
    (fun _ => definition73CanonicalLocalResidualProfile_nonneg d)
    (fun _ => hasCompactSupport_definition73CanonicalLocalResidualProfile d)
    (fun _ => integral_definition73CanonicalLocalResidualProfile d)
  rw [target] at convergence
  change Tendsto _ atTop (𝓝 (factor * ∫ state, test state ∂source)) ∧
    |factor * ∫ state, test state ∂source| ≤ gain * ∫ fixed, |phi fixed| ∂boundaryVolume
  constructor
  · exact convergence.const_mul factor
  · exact (OriginalCrossBottomActualBoundaryTestGain.integrable_and_abs_normalized_boundary_test_le_log
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hCF hCG hd he omega0 tau hsmall
      upsilon hupsilon Cstar Q continuousQ.measurable bound support
      phi continuousPhi.measurable phiL1).2

end

end Boltzmann.Molecule.OriginalCrossBottomCompactProfileGain
