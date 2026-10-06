module

public import Boltzmann.Molecule.ActualCStepOriginalFlux
public import Boltzmann.HardSphere.CollisionNormalReversal

/-!
# Actual selected-C head parameters at the same current free state

Dispatch the existing FIRST/TOP and LAST/BOTTOM full pair decoders at the
actual C geometry. The supplied signed clock and geometry-side partner
velocity are read literally. The geometry-side contact normal reads the
SAME supplied normal with its TOP/BOTTOM sign. Both sides satisfy forward
C reflection equations with that SAME normal; TOP uses sign invariance and the
existing unit-normal involution, not a new angular parameter.

Everything is pointwise on arbitrary current free raw states and angles.
No source-AE, density division, affected-bond diagonal or graph premise is
used. Matching the terminal factory and propagating these local equations
through the complete retained word remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCSelectedParameterReadback

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNativeFreeSpine ActualMixedNormalAngularPrefix
open ActualNormalCBottomAngular ActualNormalThreeAngularChart
open scoped InnerProductSpace

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
  (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
  (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
    Finset.univ Finset.univ)

/-- Literal head clock and complete ordered pairs. TOP reads its supplied
top pair and the reverse C output as incoming; BOTTOM reads its supplied
bottom pair and the forward C output as outgoing. No radius sign is needed. -/
theorem restore_clock_and_pairs (geometry : CGeometry source site) {d : ℕ}
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (theta : AngularVariables d) :
    let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
    let original := ActualNormalCStepAngular.restore source wf site full kind shape
      geometry epsilon state theta
    original.2 site = theta.1 ∧
      (match geometry with
      | .inl _ =>
          let anchor := ActualTopCSourceAngular.rawAnchor source wf site full kind shape state
          let phase := ActualTopCAngularVariables.partner epsilon anchor theta
          (P site).outgoingPhasePair original.1 = (anchor, phase) ∧
            (P site).incomingPhasePair original.1 =
              definition73SerialOutput .C epsilon (theta.1, (anchor, phase))
      | .inr _ =>
          let anchor := ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape state
          let phase := ActualNormalCFixedReadback.partnerPhase source wf site full kind shape
            epsilon (theta, state)
          (P site).incomingPhasePair original.1 = (anchor, phase) ∧
            (P site).outgoingPhasePair original.1 =
              definition73SerialOutput .C epsilon (theta.1, (anchor, phase))) := by
  cases geometry with
  | inl first =>
      dsimp only
      let anchor := ActualTopCSourceAngular.rawAnchor source wf site full kind shape state
      let phase := ActualTopCAngularVariables.partner epsilon anchor theta
      have read := ActualTopCFixedState.pairRestore_site_coordinates
        source wf site full kind shape first.val first.property (canonicalFamily wf)
        state phase (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor, phase)))
      exact ⟨read.2.2, read.2.1, read.1⟩
  | inr last =>
      dsimp only
      have incoming := ActualNormalCLiveReadback.restoration_incomingPair
        source wf site full kind shape last.val last.property (canonicalFamily wf)
        epsilon (theta, state)
      have output := ActualNormalCFixedReadback.restoration_siteOutput
        source wf site full kind shape last.val last.property (canonicalFamily wf)
        epsilon (theta, state)
      exact ⟨congrArg Prod.snd output, incoming, congrArg Prod.fst output⟩

private theorem bottom_serial_velocities {d : ℕ} {epsilon : ℝ}
    (he : epsilon ≠ 0) (anchor : PhasePoint d) (theta : AngularVariables d) :
    let phase : PhasePoint d :=
      (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
        epsilon • (theta.2.1 : Velocity d), theta.2.2)
    let output := definition73SerialOutput .C epsilon (theta.1, (anchor, phase))
    definition73ContactNormal epsilon (theta.1, (anchor, phase)) =
        (theta.2.1 : Velocity d) ∧
      output.1.2 = HardSphere.postVelocity anchor.2 theta.2.2 (theta.2.1 : Velocity d) ∧
      output.2.2 = HardSphere.postPartnerVelocity anchor.2 theta.2.2
        (theta.2.1 : Velocity d) := by
  let phase : PhasePoint d :=
    (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  have normal : definition73ContactNormal epsilon (theta.1, (anchor, phase)) =
      (theta.2.1 : Velocity d) := by
    have separation : anchor.1 - phase.1 + theta.1 • (anchor.2 - phase.2) =
        epsilon • (theta.2.1 : Velocity d) := by
      dsimp only [phase]
      module
    unfold definition73ContactNormal
    dsimp only
    rw [separation, smul_smul, inv_mul_cancel₀ he, one_smul]
  refine ⟨normal, ?_, ?_⟩
  · change HardSphere.postVelocity anchor.2 theta.2.2
      (definition73ContactNormal epsilon (theta.1, (anchor, phase))) = _
    rw [normal]
  · change HardSphere.postPartnerVelocity anchor.2 theta.2.2
      (definition73ContactNormal epsilon (theta.1, (anchor, phase))) = _
    rw [normal]

private theorem top_serial_inverse_velocities {d : ℕ} {epsilon : ℝ}
    (he : epsilon ≠ 0) (anchor : PhasePoint d) (theta : AngularVariables d) :
    let incoming := definition73SerialOutput .C epsilon
      (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta))
    definition73ContactNormal epsilon
        (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta)) =
      -(theta.2.1 : Velocity d) ∧
      anchor.2 = HardSphere.postVelocity incoming.1.2 incoming.2.2
        (theta.2.1 : Velocity d) ∧
      theta.2.2 = HardSphere.postPartnerVelocity incoming.1.2 incoming.2.2
        (theta.2.1 : Velocity d) := by
  let pair := (anchor, ActualTopCAngularVariables.partner epsilon anchor theta)
  let incoming := definition73SerialOutput .C epsilon (theta.1, pair)
  have normal : definition73ContactNormal epsilon (theta.1, pair) =
      -(theta.2.1 : Velocity d) := by
    have separation : pair.1.1 - pair.2.1 + theta.1 • (pair.1.2 - pair.2.2) =
        epsilon • -(theta.2.1 : Velocity d) := by
      dsimp only [pair, ActualTopCAngularVariables.partner]
      module
    unfold definition73ContactNormal
    dsimp only
    rw [separation, smul_smul, inv_mul_cancel₀ he, one_smul]
  refine ⟨normal, ?_⟩
  have first : incoming.1.2 =
      HardSphere.postVelocity anchor.2 theta.2.2 (theta.2.1 : Velocity d) := by
    change HardSphere.postVelocity anchor.2 theta.2.2
      (definition73ContactNormal epsilon (theta.1, pair)) = _
    rw [normal, HardSphere.postVelocity_neg]
  have second : incoming.2.2 =
      HardSphere.postPartnerVelocity anchor.2 theta.2.2 (theta.2.1 : Velocity d) := by
    change HardSphere.postPartnerVelocity anchor.2 theta.2.2
      (definition73ContactNormal epsilon (theta.1, pair)) = _
    rw [normal, HardSphere.postPartnerVelocity_neg]
  change anchor.2 = HardSphere.postVelocity incoming.1.2 incoming.2.2
      (theta.2.1 : Velocity d) ∧
    theta.2.2 = HardSphere.postPartnerVelocity incoming.1.2 incoming.2.2
      (theta.2.1 : Velocity d)
  rw [first, second]
  exact ⟨(HardSphere.postVelocity_twice anchor.2 theta.2.2 _
    (HardSphere.CollisionNormal.norm_coe theta.2.1)).symm,
    (HardSphere.postPartnerVelocity_twice anchor.2 theta.2.2 _
      (HardSphere.CollisionNormal.norm_coe theta.2.1)).symm⟩

/-- Actual selected-C head parameters, geometry-side signed contact normal,
and forward reflection with the SAME supplied normal. Nonzero radius
suffices for the normal algebra; no sign condition
on velocities, regular-contact support or positive dimension is required. -/
theorem restore_parameter_readback (geometry : CGeometry source site) {d : ℕ}
    {epsilon : ℝ} (he : epsilon ≠ 0)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (theta : AngularVariables d) :
    let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
    let original := ActualNormalCStepAngular.restore source wf site full kind shape
      geometry epsilon state theta
    let incoming := (P site).incomingPhasePair original.1
    let outgoing := (P site).outgoingPhasePair original.1
    original.2 site = theta.1 ∧
      (match geometry with
      | .inl _ => outgoing.2.2 = theta.2.2
      | .inr _ => incoming.2.2 = theta.2.2) ∧
      (match geometry with
      | .inl _ => definition73ContactNormal epsilon (theta.1, outgoing) =
          -(theta.2.1 : Velocity d)
      | .inr _ => definition73ContactNormal epsilon (theta.1, incoming) =
          (theta.2.1 : Velocity d)) ∧
      outgoing.1.2 = HardSphere.postVelocity incoming.1.2 incoming.2.2
        (theta.2.1 : Velocity d) ∧
      outgoing.2.2 = HardSphere.postPartnerVelocity incoming.1.2 incoming.2.2
        (theta.2.1 : Velocity d) := by
  cases geometry with
  | inl first =>
      dsimp only
      have read := restore_clock_and_pairs source wf site full kind shape
        (.inl first) epsilon state theta
      refine ⟨read.1, ?_, ?_⟩
      · exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) read.2.1
      · rw [read.2.1, read.2.2]
        exact top_serial_inverse_velocities he
          (ActualTopCSourceAngular.rawAnchor source wf site full kind shape state) theta
  | inr last =>
      dsimp only
      have read := restore_clock_and_pairs source wf site full kind shape
        (.inr last) epsilon state theta
      refine ⟨read.1, ?_, ?_⟩
      · exact congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) read.2.1
      · rw [read.2.1, read.2.2]
        exact bottom_serial_velocities he
          (ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape state) theta

end

end Boltzmann.Molecule.ActualCSelectedParameterReadback
