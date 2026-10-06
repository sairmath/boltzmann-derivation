module

public import Boltzmann.Molecule.Section14CyclicClusterRecordedGood
public import Boltzmann.Molecule.Section14CurrentFreeContact
public import Boltzmann.Molecule.Section14GoodCountRestriction
public import Boltzmann.Molecule.Section14RootSegmentAnchors
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates

/-!
# Cyclic cluster goodness on the actual original copied support

The native support is the image of the original boundary contact states
under root copying and the literal current fixed-then-free reader. Contact
on that support is proved from the original equations; restriction keeps
the same counted execution, tally, reference edges and good count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere MoleculeData.GeneralCutComponents
open Section14CurrentFreeContact
open scoped NNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- Both native subcases have a good piece on the actual image of original
copied contact support, with no native-contact assumption. -/
theorem physical_cyclic_cluster_copied_support_good
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon)
    (anchor : M.data.LayerCAtom M.data.layers.bounds.top)
    (positive : 0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top
      (M.data.exactLayerClusterOfCAtom M.wellFormed M.data.layers.bounds.top anchor)) :
    let cluster := M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts anchor.val
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member)
      hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let S := remainingAt M member cluster
    let A := piece M member cluster
    let fixed := generalCutOutputData data wf Sᶜ false
    let wfFixed := generalCutOutputData_wellFormed data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let B := Finset.univ.filter (fun a => decode a ∈ A)
    let free := generalCutOutputData fixed wfFixed B true
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d free.incidence) :=
      currentFreeReader data wf S A d '' (Section14RootSegment.stateCopy root ''
        {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
          ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon})
    ∃ (fin : DownState free.incidence) (t pair : ℕ) (T : free.incidence.proposition1217Tally)
        (first second : free.incidence.Edge),
      free.incidence.DownCountedRun free.incidence.initialDownState fin t 0 pair ∧
      fin.remaining = ∅ ∧ 1 ≤ pair ∧ T.start = Finset.univ ∧
      free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin ∧
      T.fourCount = 0 ∧
      (T.steps.countP fun entry => decide (free.incidence.PieceIsThirtyThreeA entry.1 entry.2)) = pair ∧
      (∀ entry ∈ T.steps, ¬ free.incidence.PieceIsThirtyThreeB entry.1 entry.2 ∧
        ¬ free.incidence.PieceIsFour entry.1 entry.2 ∧ ¬ free.incidence.PieceIsFortyFour entry.1 entry.2) ∧
      ∀ (links : InitialLinkData free.incidence) (layers : LayerData free.incidence) (index : Fin 2),
        let ctx : GoodnessContext d free.incidence := ⟨epsilon,
          support ∩ nearFarCases d free.incidence epsilon first second index, links, layers⟩
        1 ≤ ctx.goodCount (free.incidence.section14RecordedPieces T.steps) := by
  intro cluster data wf S A fixed wfFixed atoms decode B free boundary root original support
  let wfFree := generalCutOutputData_wellFormed fixed wfFixed B true
  let child : free.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    Definition73AtomBranchPresentation.ofBottomPortPair wfFree.linePathWellFormed
      (free.incidence.bottomPortPair wfFree.atomsHaveTwoBottomPorts atom)
  obtain ⟨fin, t, pair, T, first, second, run, empty, positivePair, start, recorded,
    four, count, excluded, good⟩ :=
    physical_cyclic_cluster_recorded_good M member hasAtom reduction presentations contacts anchor positive child
  refine ⟨fin, t, pair, T, first, second, run, empty, positivePair, start, recorded,
    four, count, excluded, ?_⟩
  intro links layers index ctx
  apply (good links layers index).trans
  apply section14_goodCount_restrict epsilon _ links layers
  rintro state ⟨⟨copy, ⟨originalState, contact, rfl⟩, rfl⟩, chosenCase⟩
  refine ⟨?_, chosenCase⟩
  exact currentFreeReader_regularContact data wf S A d epsilon
    (Section14RootSegment.stateCopy root originalState)
    (Section14RootSegment.presentations root original)
    (Section14RootSegment.stateCopy_regularContact root original epsilon originalState contact) child

end
end Boltzmann.Molecule.Section14ClusterPieces
