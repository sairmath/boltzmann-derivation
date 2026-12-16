module

public import Boltzmann.Estimates.OriginalNonserialCCActualBoundaryTestGain
public import Boltzmann.Molecule.Definition73NonfullJointProfileLimit
public import Boltzmann.Molecule.Definition73CanonicalResidualProfile

/-!
# Original nonserial C/C common-profile limit and logarithmic gain


Locked arXiv:2408.07818v3, Definition 7.3(4), printed64--65,
(7.3)--(7.6), and Proposition 9.3(2), Case 3, printed81--82,
(9.23),(9.41)--(9.45). The complete original continuous compact Q and
the ALL-fixed test are retained in the literal printed profile product.
One common residual scale tends to infinity. Its whole integral converges
to the actual scheduled regular source pairing; no inner limit is exchanged.

The signed estimate is derived from the actual nonserial marginal bound.
Boundary L1 follows from continuity and compact support. The scale threshold
precedes epsilon, all original geometry, real Cstar and both tests.
No source finiteness, fixed-fiber identity or independent convergence
premise is assumed. The result has the original RawIncidence.upsilon d
and exact real logarithmic exponent 4*Cstar+1.

This is the compact-test distributional consequence. Arbitrary physical
indicator convergence, every prescribed fixed fiber, independently scaled
residual profiles and unrestricted Delta remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCCompactProfileGain

open Classical MeasureTheory Filter HardSphere
open NonfullFixedCoordinateTransfer NonfullJointProfileLimit
open scoped ENNReal Topology

noncomputable section

/-- The literal common-profile limit has the SAME original normalized
source pairing and coefficient-one native boundary-test logarithmic gain. -/
theorem exists_positive_scale_tendsto_profile_and_abs_boundary_test_le_log
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (data : MoleculeData) (_wellFormed : data.WellFormed)
        (F G : data.incidence.Atom) (_different : F ≠ G)
        (_exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (bond : data.incidence.Edge)
        (_bondForm : data.incidence.edgeForm bond = .bond)
        (_uniqueBond : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge = .bond → edge = bond)
        (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
        (_secondBond : (presentations G).topEdgeAtSlot 0 = bond)
        (_fixed_shape : ∀ edge : data.incidence.Edge,
          edge ∈ data.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1)
        (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hCF : data.incidence.atomKind F = .C) (_hCG : data.incidence.atomKind G = .C)
        (Cstar : ℝ)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (_continuousQ : Continuous Q) (_compactQ : HasCompactSupport Q)
        (_bound : ∀ originalState, |Q originalState| ≤ 1)
        (_support : ∀ originalState, Q originalState ≠ 0 →
          originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge : data.incidence.Edge,
            ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
        (phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ)
        (_continuousPhi : Continuous phi) (_compactPhi : HasCompactSupport phi),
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
          (epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)) *
            ∫ fixed : Definition73FixedPhaseConfiguration d data.incidence, |phi fixed| := by
  obtain ⟨epsilon0, positive, atMostOne, sourceGain⟩ :=
    OriginalNonserialCCActualBoundaryTestGain.exists_positive_scale_integrable_and_abs_normalized_boundary_test_le_log
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q continuousQ compactQ bound support phi continuousPhi compactPhi
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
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
  refine ⟨convergence.const_mul factor, ?_⟩
  exact (sourceGain epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q continuousQ.measurable bound support phi continuousPhi.measurable phiL1).2

end

end Boltzmann.Molecule.OriginalNonserialCCCompactProfileGain
