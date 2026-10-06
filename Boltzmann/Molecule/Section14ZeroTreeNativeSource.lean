module

public import Boltzmann.Molecule.Section14ZeroTreeSourceFactorization

/-! # Proposition 14.4: the actual source in separated native coordinates -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor BackwardPrefixBase
open scoped ENNReal BigOperators
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

local notation "R" => M.section14RootAtom uniqueRoot connected hasAtom
local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "rootPorts" => Equiv.symm (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom (R)) (presentations (R))
local notation "childAt" => M.section14OriginalChildAtSlot (R) (rootPorts)
local notation "childAtoms" => M.section14OriginalChildDescendants (R) (rootPorts)

private theorem rootOwners :
    actualBottomOwnerPair schedule presentations ((originalOrder).indexOf (R)) =
      (M.data.incidence.lineOfEdge (M.data.incidence.portEdge (rootPorts).bottomFirst),
        M.data.incidence.lineOfEdge (M.data.incidence.portEdge (rootPorts).bottomSecond)) := by
  change actualBottomOwnerPair schedule presentations (schedule.indexOf (R)) = _
  unfold actualBottomOwnerPair
  rw [schedule.atomAt_indexOf]
  rfl

/-- The two actual original branch entering phases after the root draw
are precisely that draw's two ordered bottom phases. -/
theorem section14OriginalRoot_updated_phases (base : Lines) (first second : PhasePoint d) :
    let index := (originalOrder).indexOf (R)
    let owners := actualBottomOwnerPair schedule presentations index
    let updated := Function.update (Function.update base owners.1 first) owners.2 second
    (updated (M.data.incidence.lineOfEdge (M.data.incidence.portEdge (rootPorts).bottomFirst)),
      updated (M.data.incidence.lineOfEdge (M.data.incidence.portEdge (rootPorts).bottomSecond))) =
      (first, second) := by
  let index := (originalOrder).indexOf (R)
  let owners := actualBottomOwnerPair schedule presentations index
  let updated := Function.update (Function.update base owners.1 first) owners.2 second
  have actual := rootOwners M uniqueRoot connected hasAtom schedule presentations
  have distinct := actualBottomOwnerPair_distinct schedule (B).wellFormed.linePathWellFormed presentations index
  have firstOwner := congrArg Prod.fst actual
  have secondOwner := congrArg Prod.snd actual
  dsimp only at firstOwner secondOwner
  change (updated _, updated _) = _
  apply Prod.ext
  · exact (congrArg updated firstOwner).symm.trans
      ((Function.update_of_ne (β := fun _ : M.data.incidence.Line => PhasePoint d) distinct second (Function.update base owners.1 first)).trans (Function.update_self _ _ _))
  · exact (congrArg updated secondOwner).symm.trans (Function.update_self _ _ _)

/-- Under the actual native measure-preserving root/children chart, the
whole original source has two separate branch families, with the literal
root draw and its signed original root clock. -/
theorem section14ZeroTreeInputSource_native_split
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    (rootParameters : Parameters)
    (firstParameters : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 0} → Parameters)
    (secondParameters : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 1} → Parameters) :
    let index := (originalOrder).indexOf (R)
    let kind := (B).data.incidence.atomKind (schedule.atomAt index)
    let draw := section14AngularSurfaceDraw kind
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
      0 rootPhase rootParameters
    let clock := match kind with | .C => -rootParameters.1 | .O => rootParameters.1
    let parameters := (M.section14NativeTreeParameterSplit (R) allDescendants rhoZero (rootPorts) (originalOrder) d).symm
      (rootParameters, (firstParameters, secondParameters))
    M.section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        tau time (fun _ => input) rootPhase parameters =
      draw.2.2.toReal * (if 0 < clock ∧ clock < (tau.val : ℝ) ∧ clock < time then
        M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          0 tau clock input draw.2.1.2.1 firstParameters *
        M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          1 tau clock input draw.2.1.2.2 secondParameters else 0) := by
  let index := (originalOrder).indexOf (R)
  let parameters := (M.section14NativeTreeParameterSplit (R) allDescendants rhoZero (rootPorts) (originalOrder) d).symm
    (rootParameters, (firstParameters, secondParameters))
  let kind := (B).data.incidence.atomKind (schedule.atomAt index)
  let draw := section14AngularSurfaceDraw kind
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    0 rootPhase rootParameters
  let clock := match kind with | .C => -rootParameters.1 | .O => rootParameters.1
  let clocks : Definition73RealAtomTimes M.data.incidence :=
    section14SignedAngularAtomTimes (M := (B).data.incidence) schedule (fun index => (parameters index).1)
  have readers := M.section14NativeTreeParameterSplit_inverse_readers (R) allDescendants rhoZero (rootPorts) (originalOrder) d
    (rootParameters, (firstParameters, secondParameters))
  have rootReader : parameters index = rootParameters := congrArg Prod.fst readers
  have firstReader : (fun atom : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 0} =>
      parameters ((originalOrder).indexOf atom.val)) = firstParameters := congrArg (fun value => value.2.1) readers
  have secondReader : (fun atom : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 1} =>
      parameters ((originalOrder).indexOf atom.val)) = secondParameters := congrArg (fun value => value.2.2) readers
  have atRoot : schedule.atomAt index = (R) := (originalOrder).atomAt_indexOf (R)
  have clockReader : clocks (R) = clock := by
    have signed := section14SignedAngularAtomTimes_read (M := (B).data.incidence) schedule
      (fun index => (parameters index).1) index
    have rootRead : clocks (R) = clocks (schedule.atomAt index) := congrArg clocks atRoot.symm
    exact rootRead.trans (signed.trans (congrArg (fun value : Parameters => match kind with | .C => -value.1 | .O => value.1) rootReader))
  have factor := M.section14ZeroTreeInputSource_root_branches uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations singleLayer tau time input rootPhase parameters
  dsimp only at factor ⊢
  rw [rootReader] at factor
  have phases := M.section14OriginalRoot_updated_phases uniqueRoot connected hasAtom schedule presentations
    (fun _ => rootPhase) draw.2.1.2.1 draw.2.1.2.2
  have firstPhase := congrArg Prod.fst phases
  have secondPhase := congrArg Prod.snd phases
  dsimp only at firstPhase secondPhase
  simp only [Fin.isValue, ↓reduceIte] at factor
  apply factor.trans
  have families : ((fun atom : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 0} =>
      parameters ((originalOrder).indexOf atom.val)), (fun atom : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) 1} =>
      parameters ((originalOrder).indexOf atom.val))) = (firstParameters, secondParameters) :=
    Prod.ext firstReader secondReader
  have coordinates := congrArg₂ Prod.mk clockReader (congrArg₂ Prod.mk phases families)
  exact congrArg (fun point : ℝ × ((PhasePoint d × PhasePoint d) ×
      (({atom : M.data.incidence.Atom // atom ∈ (childAtoms) 0} → Parameters) ×
        ({atom : M.data.incidence.Atom // atom ∈ (childAtoms) 1} → Parameters))) =>
    draw.2.2.toReal * (if 0 < point.1 ∧ point.1 < (tau.val : ℝ) ∧ point.1 < time then
      M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        0 tau point.1 input point.2.1.1 point.2.2.1 *
      M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        1 tau point.1 input point.2.1.2 point.2.2.2 else 0)) coordinates

end
end Boltzmann.Molecule.LabeledMolecule
