module

public import Boltzmann.Molecule.Section14RecordedFreeReference
public import Boltzmann.Molecule.Section14RootReferenceGeometry
public import Boltzmann.Molecule.Section14RootSegmentAnchors
public import Boltzmann.Molecule.Section14RootSegmentNoTwo

/-!
# Both first-pair fixed ends have actual earlier references

The initially fixed case uses the first root piece and original regular
contact phases. The newly fixed case uses its recorded three-piece
creator. The two references are on distinct output ov-segments: two
initial fixed ends are excluded by original NoTwo; a root reference is
local to the removed root; two created references use the pair's live bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration RawIncidence
noncomputable section

private theorem reference_for_fixed {M : RawIncidence}
    (root : FixedTopEdge M) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (rootPort : M.Port) (atRoot : M.portEdge rootPort = root.1.1) (rootTop : M.portSide rootPort = .top)
    {before : List (Finset (incidence root).Atom × Finset (incidence root).Atom)}
    {current : DownState (incidence root)}
    (run : (incidence root).proposition133DownRecordedRun (incidence root).initialDownState
      ((Finset.univ, {M.portAtom rootPort}) :: before) current)
    (threes : ∀ entry ∈ (Finset.univ, {M.portAtom rootPort}) :: before,
      (incidence root).PieceIsThree entry.1 entry.2)
    (rootRemoved : M.portAtom rootPort ∉ current.remaining)
    {fixed : M.Port} (survives : M.portAtom fixed ∈ current.remaining)
    (form : (incidence root).portForm current.remaining fixed = .nonemptyEnd .fixed) :
    ∃ ref : Section14FreeReference (incidence root) ((Finset.univ, {M.portAtom rootPort}) :: before),
      (((incidence root).SameMaximalOvSegment ((incidence root).portEdge fixed)
          ((incidence root).portEdge ref.port) ∧ ref.creator ∉ current.remaining) ∨
        ((incidence root).edgeForm ((incidence root).portEdge fixed) = .nonemptyEnd .fixed ∧
          (incidence root).segmentAtoms ((incidence root).portEdge ref.port) ⊆ {M.portAtom rootPort})) ∧
      ∀ (d : ℕ) (epsilon : ℝ) (original : M.Definition73AtomBranchPresentationFamily)
        (state : Definition73AllEdgeRealAssociatedVariables d M),
        (∀ atom : M.Atom, state ∈ (original atom).definition73RegularContactStateSet epsilon) →
        phaseCopy root state.1 ((incidence root).portEdge ref.port) =
          phaseCopy root state.1 ((incidence root).portEdge fixed) := by
  let output := incidence root
  by_cases initial : output.edgeForm (output.portEdge fixed) = .nonemptyEnd .fixed
  · have different : M.portAtom fixed ≠ M.portAtom rootPort := fun equal => rootRemoved (equal ▸ survives)
    have isO := incidence_root_isO_of_other_initial_fixed root path uniqueFixed rootPort atRoot rootTop
      fixed initial different
    obtain ⟨port, owner, free, same, localSegment⟩ :=
      incidence_root_free_reference_local root path acyclic uniqueFixed rootPort atRoot rootTop isO
    let ref : Section14FreeReference output ((Finset.univ, {M.portAtom rootPort}) :: before) :=
      ⟨[], Finset.univ, M.portAtom rootPort, before, port, rfl,
        threes _ List.mem_cons_self, owner, free, fun impossible => False.elim (impossible rfl)⟩
    refine ⟨ref, Or.inr ⟨initial, localSegment⟩, ?_⟩
    intro d epsilon original state contacts
    exact incidence_root_free_reference_phase root path uniqueFixed original state contacts port same fixed initial
  · have notFixed : output.portForm output.initialDownState.remaining fixed ≠ .nonemptyEnd .fixed := by
      change output.portForm Finset.univ fixed ≠ _
      rwa [output.portForm_univ]
    obtain ⟨ref, same, removed⟩ := output.section14_down_created_reference
      (incidence_linePathWellFormed root path acyclic) (incidence_parentAcyclic root acyclic)
      (incidence_isRegular root path uniqueFixed) run threes survives notFixed form
    refine ⟨ref, Or.inl ⟨same, removed⟩, ?_⟩
    intro d epsilon original state contacts
    exact ((incidence_linePathWellFormed root path acyclic).definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      (presentations root original) epsilon (stateCopy root state)
      (stateCopy_regularContact root original epsilon state contacts) same).symm

/-- Both fixed ends of the actual first pair are supplied by literal
prior free references. Their distinct-segment geometry and phase agreement
are derived from the original input, including the one-initial-fixed case. -/
theorem incidence_first_pair_references {M : RawIncidence}
    (root : FixedTopEdge M) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (noTwo : M.NoTwoOvSegments)
    (rootPort : M.Port) (atRoot : M.portEdge rootPort = root.1.1) (rootTop : M.portSide rootPort = .top)
    {before : List (Finset (incidence root).Atom × Finset (incidence root).Atom)}
    {current : DownState (incidence root)}
    (run : (incidence root).proposition133DownRecordedRun (incidence root).initialDownState
      ((Finset.univ, {M.portAtom rootPort}) :: before) current)
    (threes : ∀ entry ∈ (Finset.univ, {M.portAtom rootPort}) :: before,
      (incidence root).PieceIsThree entry.1 entry.2)
    (rootRemoved : M.portAtom rootPort ∉ current.remaining)
    {n1 n2 : M.Atom} (different : n1 ≠ n2)
    (pair : (incidence root).PieceIsThirtyThreeA current.remaining {n1, n2})
    {f1 f2 : M.Port} (owner1 : M.portAtom f1 = n1) (owner2 : M.portAtom f2 = n2)
    (survives1 : n1 ∈ current.remaining) (survives2 : n2 ∈ current.remaining)
    (form1 : (incidence root).portForm current.remaining f1 = .nonemptyEnd .fixed)
    (form2 : (incidence root).portForm current.remaining f2 = .nonemptyEnd .fixed) :
    ∃ first second : Section14FreeReference (incidence root) ((Finset.univ, {M.portAtom rootPort}) :: before),
      ¬ (incidence root).SameMaximalOvSegment ((incidence root).portEdge first.port)
        ((incidence root).portEdge second.port) ∧
      ∀ (d : ℕ) (epsilon : ℝ) (original : M.Definition73AtomBranchPresentationFamily)
        (state : Definition73AllEdgeRealAssociatedVariables d M),
        (∀ atom : M.Atom, state ∈ (original atom).definition73RegularContactStateSet epsilon) →
        phaseCopy root state.1 ((incidence root).portEdge first.port) =
            phaseCopy root state.1 ((incidence root).portEdge f1) ∧
          phaseCopy root state.1 ((incidence root).portEdge second.port) =
            phaseCopy root state.1 ((incidence root).portEdge f2) := by
  let output := incidence root
  obtain ⟨first, source1, phase1⟩ := reference_for_fixed root path acyclic uniqueFixed rootPort atRoot rootTop
    run threes rootRemoved (owner1.symm ▸ survives1) form1
  obtain ⟨second, source2, phase2⟩ := reference_for_fixed root path acyclic uniqueFixed rootPort atRoot rootTop
    run threes rootRemoved (owner2.symm ▸ survives2) form2
  refine ⟨first, second, ?_, fun d epsilon original state contact =>
    ⟨phase1 d epsilon original state contact, phase2 d epsilon original state contact⟩⟩
  rcases source1 with ⟨same1, removed1⟩ | ⟨initial1, local1⟩
  · rcases source2 with ⟨same2, _⟩ | ⟨_, local2⟩
    · exact output.section14_pair_references_not_same (incidence_noTwoOvSegments root path acyclic noTwo)
        different pair.1 removed1 owner1 owner2 first.owner same1 same2
    · intro same
      have atFirst : M.portAtom f1 ∈ output.segmentAtoms (output.portEdge first.port) := by
        rw [← output.segmentAtoms_congr same1]; exact output.portAtom_mem_segmentAtoms f1
      have atSecond : M.portAtom f1 ∈ output.segmentAtoms (output.portEdge second.port) := by
        rwa [← output.segmentAtoms_congr same]
      have equal := Finset.mem_singleton.mp (local2 atSecond)
      exact rootRemoved (equal ▸ (owner1.symm ▸ survives1))
  · rcases source2 with ⟨same2, _⟩ | ⟨initial2, _⟩
    · intro same
      have atSecond : M.portAtom f2 ∈ output.segmentAtoms (output.portEdge second.port) := by
        rw [← output.segmentAtoms_congr same2]; exact output.portAtom_mem_segmentAtoms f2
      have atFirst : M.portAtom f2 ∈ output.segmentAtoms (output.portEdge first.port) := by
        rwa [output.segmentAtoms_congr same]
      have equal := Finset.mem_singleton.mp (local1 atFirst)
      exact rootRemoved (equal ▸ (owner2.symm ▸ survives2))
    · exact False.elim (incidence_pieceBond_not_both_initial_fixed root path acyclic uniqueFixed noTwo
        different (pieceBondBetween_of_pieceIsThirtyThree pair.1 rfl) f1 f2 owner1 owner2 ⟨initial1, initial2⟩)

end
end Boltzmann.Molecule.Section14RootSegment
