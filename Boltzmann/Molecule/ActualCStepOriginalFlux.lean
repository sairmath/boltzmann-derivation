module

public import Boltzmann.Molecule.ActualNormalCStepAngular
public import Boltzmann.Molecule.ActualNormalCLiveReadback
public import Boltzmann.Molecule.ActualTopCFixedState
public import Boltzmann.Molecule.Definition73LocalSwapCovariance

/-!
# The actual selected-C step has the original canonical incoming flux

The bottom/LAST decoder reads its inserted incoming pair directly. The
top/FIRST decoder reads the genuine C update of its supplied top pair as
the original incoming pair. That top pair has contact normal minus omega;
the existing collision-coefficient reversal recovers exactly the same
single angular flux. Both original clocks are the unchanged theta time.

These are pointwise statements for every supplied free raw state and angle.
No contact-support, source-AE, free-reader, or ordered-family alignment
premise is inserted. Genuine presentation swaps preserve the flux.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCStepOriginalFlux

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNativeFreeSpine ActualMixedNormalAngularPrefix ActualNormalThreeAngularChart
open ActualNormalCBottomAngular
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem incomingFlux_eq_of_presentation {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73IncomingFlux epsilon (state.2 atom, first.incomingPhasePair state.1) =
      definition73IncomingFlux epsilon (state.2 atom, second.incomingPhasePair state.1) := by
  rcases direct_or_simultaneouslySwapped path first second with direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct state.1]
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
    exact definition73IncomingFlux_branchSwap epsilon (state.2 atom, second.incomingPhasePair state.1)

private theorem bottom_flux {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    definition73IncomingFlux epsilon
      (theta.1, (anchor, (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
        epsilon • (theta.2.1 : Velocity d), theta.2.2))) =
      ENNReal.ofReal (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) := by
  have separation : anchor.1 -
      (anchor.1 + theta.1 • (anchor.2 - theta.2.2) - epsilon • (theta.2.1 : Velocity d)) +
      theta.1 • (anchor.2 - theta.2.2) = epsilon • (theta.2.1 : Velocity d) := by
    module
  unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
  dsimp only
  rw [separation, smul_smul, inv_mul_cancel₀ he.ne', one_smul]

private theorem top_flux {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    definition73IncomingFlux epsilon
      (theta.1, definition73SerialOutput .C epsilon
        (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta))) =
      ActualTopCAngularVariables.flux anchor theta := by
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
    rw [separation, smul_smul, inv_mul_cancel₀ he.ne', one_smul]
  have preserved : definition73ContactNormal epsilon (theta.1, incoming) =
      definition73ContactNormal epsilon (theta.1, pair) := by
    dsimp only [incoming, definition73ContactNormal, definition73SerialOutput]
    congr 1
    module
  have unit : ‖definition73ContactNormal epsilon (theta.1, pair)‖ = 1 := by
    rw [normal, norm_neg, HardSphere.CollisionNormal.norm_coe]
  have coefficient : HardSphere.collisionCoefficient incoming.1.2 incoming.2.2
      (definition73ContactNormal epsilon (theta.1, incoming)) =
        ⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ := by
    rw [preserved]
    change HardSphere.collisionCoefficient
        (HardSphere.postVelocity pair.1.2 pair.2.2
          (definition73ContactNormal epsilon (theta.1, pair)))
        (HardSphere.postPartnerVelocity pair.1.2 pair.2.2
          (definition73ContactNormal epsilon (theta.1, pair)))
        (definition73ContactNormal epsilon (theta.1, pair)) = _
    rw [HardSphere.collisionCoefficient_post _ _ _ unit, normal]
    simp only [HardSphere.collisionCoefficient, pair, ActualTopCAngularVariables.partner,
      inner_neg_right, neg_neg]
  exact congrArg (fun value : ℝ => ENNReal.ofReal (-min value 0)) coefficient

/-- At every current free raw state and every angle, the original clock
and canonical incoming pair of the actual restored C state give exactly
the SAME single step flux. TOP reads its scattered incoming pair, not its
fixed top pair; no support or measure-theoretic hypothesis is required. -/
theorem incomingFlux_restore
    (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (generalCutOutputData source wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : CGeometry source site) {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source wf (Finset.univ.erase site) true).incidence)
    (theta : AngularVariables d) :
    let original := ActualNormalCStepAngular.restore source wf site full kind shape
      geometry epsilon state theta
    definition73IncomingFlux epsilon
        (original.2 site, (canonicalFamily wf site).incomingPhasePair original.1) =
      ActualNormalCStepAngular.flux source wf site full kind shape geometry state theta := by
  let P := chosenPresentations source wf site full kind shape (canonicalFamily wf)
  let original := ActualNormalCStepAngular.restore source wf site full kind shape
    geometry epsilon state theta
  change definition73IncomingFlux epsilon
      (original.2 site, (canonicalFamily wf site).incomingPhasePair original.1) = _
  rw [incomingFlux_eq_of_presentation wf.linePathWellFormed
    (canonicalFamily wf site) (P site) epsilon original]
  cases geometry with
  | inl first =>
      let anchor := ActualTopCSourceAngular.rawAnchor source wf site full kind shape state
      let second := ActualTopCAngularVariables.partner epsilon anchor theta
      have read := ActualTopCFixedState.pairRestore_site_coordinates
        source wf site full kind shape first.val first.property (canonicalFamily wf)
        state second (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor, second)))
      have incoming : (P site).incomingPhasePair original.1 =
          definition73SerialOutput .C epsilon (theta.1, (anchor, second)) := read.1
      have clock : original.2 site = theta.1 := read.2.2
      rw [clock, incoming]
      exact top_flux he anchor theta
  | inr last =>
      let history := ActualNormalCFreeRawAngular.freeHistoryOfRaw source wf site last.val P state
      let anchor := freeAnchor source wf site full kind shape last.val P history
      let phase : PhasePoint d :=
        (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
          epsilon • (theta.2.1 : Velocity d), theta.2.2)
      let output : Definition73LocalPhaseTimeOutput d :=
        (definition73SerialOutput .C epsilon (theta.1, (anchor, phase)), theta.1)
      have incoming : (P site).incomingPhasePair original.1 = (anchor, phase) :=
        ActualNormalCLiveReadback.rawStepDecode_chosenIncoming source wf site full kind shape
          last.val last.property (canonicalFamily wf) phase history output
      have clock : original.2 site = theta.1 :=
        congrArg Prod.snd (ActualNormalCFixedReadback.rawStepDecode_lastOutput
          source wf site full kind shape last.val last.property P phase history output)
      rw [clock, incoming]
      calc
        _ = ENNReal.ofReal
            (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) :=
          bottom_flux he anchor theta
        _ = _ := by
          change ENNReal.ofReal
              (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) =
            ENNReal.ofReal (-min
              (⟪(ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape state).2 -
                theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0)
          have anchorRead : anchor =
              ActualNormalCFreeRawAngular.rawAnchor source wf site full kind shape state :=
            ActualNormalCFreeRawAngular.freeAnchor_historyOfRaw
              source wf site full kind shape last.val P state
          rw [anchorRead]

/-- The published bottom angular flux, exposed for the same native-law consumer. -/
theorem bottom_incomingFlux {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    definition73IncomingFlux epsilon
      (theta.1, (anchor, (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
        epsilon • (theta.2.1 : Velocity d), theta.2.2))) =
      ENNReal.ofReal (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) :=
  bottom_flux he anchor theta

/-- The published top angular flux, exposed for the same native-law consumer. -/
theorem top_incomingFlux {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (anchor : PhasePoint d) (theta : AngularVariables d) :
    definition73IncomingFlux epsilon
      (theta.1, definition73SerialOutput .C epsilon
        (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta))) =
      ActualTopCAngularVariables.flux anchor theta :=
  top_flux he anchor theta

end

end Boltzmann.Molecule.ActualCStepOriginalFlux
