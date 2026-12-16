module

public import Boltzmann.Estimates.Prop1217ActualFreeBondShapes
public import Boltzmann.Molecule.Cutting.Proposition125
public import Boltzmann.Molecule.Cutting.Proposition104
public import Boltzmann.Molecule.Cutting.Remark105
public import Boltzmann.Molecule.Definition73AtomLinearization
public import Boltzmann.Molecule.Definition814TerminalFixedLine
public import Boltzmann.Molecule.Definition83GeneralCutInheritedEnds
public import Boltzmann.Molecule.LineTraversalAtomOrder

/-!
# Literal original lines of an actual primitive Choice1 head

A traversal of one original particle line is serial at every O-atom.
Its C-atoms therefore give an ov-child chain. Primitivity excludes such
an intermediate C-atom between the chosen pair; NoTwo identifies the
remaining O-only connection with the pair's given ov-segment. Thus the
pair has exactly one common original particle line.

The actual free cut's old-line reader is injective. At one retained atom,
the two literal branch presentations already give two distinct original
owners. Across the two atoms, the unique common original line is realized
by their actual lifted piece bond. Original empty lines are inherited
literally and remain distinct from every line carrying an atom.

No Parent-convexity of the pair, forest certificate, source independence,
physical phase condition, or assumed line embedding is used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputFactors
open TerminalFixedLine
open RawIncidence.OvSegment RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutArity
open RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutOriginalFactors

noncomputable section

private theorem line_walk_descent {M : RawIncidence}
    {incoming top : M.Edge} {low : M.Atom}
    (walk : M.LineTraversal incoming low top) {high : M.Atom}
    (member : high ∈ walk.atoms) (different : high ≠ low) :
    ∃ edge : M.Edge, M.P125SerialPath high low edge ∧ M.SerialAt low incoming edge := by
  induction walk generalizing high with
  | @finish incoming top low serial =>
      simp only [LineTraversal.atoms, List.mem_singleton] at member
      exact (different member).elim
  | @step incoming bond top low parent serial via rest ih =>
      simp only [LineTraversal.atoms, List.mem_cons] at member
      rcases member with same | member
      · exact (different same).elim
      · by_cases same : high = parent
        · subst high
          exact ⟨bond, .single via, serial⟩
        · obtain ⟨edge, descent, passage⟩ := ih member same
          exact ⟨bond, .cons descent via (fun kind => ⟨parent, kind, passage⟩), serial⟩

private theorem serial_descent_precedes {M : RawIncidence}
    {high low : M.Atom} {edge : M.Edge} (descent : M.P125SerialPath high low edge) :
    M.Precedes low high := by
  induction descent with
  | single via => exact .single ⟨_, via⟩
  | cons _ via _ ih => exact ih.tail ⟨_, via⟩

/-- A genuine common-line traversal gives the serial descent in the
direction of the original atom schedule. This is the same original line
reader, and each step retains its actual original parent bond. -/
theorem q1217_serial_path_of_atoms_on_line {M : RawIncidence}
    (path : M.LinePathWellFormed) (schedule : M.Definition73AtomLinearization)
    {low high : M.Atom} {line : M.Line}
    (lowOn : M.AtomOnLine low line) (highOn : M.AtomOnLine high line)
    (ordered : schedule.indexOf low < schedule.indexOf high) :
    ∃ edge : M.Edge, M.P125SerialPath high low edge ∧ M.lineOfEdge edge = line := by
  have different : high ≠ low := by
    intro same
    rw [same] at ordered
    exact (lt_irrefl _ ordered).elim
  obtain ⟨_incoming, _top, _start, walk, owner, covers⟩ := M.r105_exists_lineTraversal path lowOn
  rcases walk.r105Split owner (covers low lowOn) (covers high highOn) with
    ⟨incomingLow, sub, lowOwner, highMember⟩ |
      ⟨incomingHigh, sub, highOwner, lowMember⟩
  · obtain ⟨edge, descent, passage⟩ := line_walk_descent sub highMember different
    exact ⟨edge, descent, passage.2.2.symm.trans lowOwner⟩
  · obtain ⟨_edge, descent, _passage⟩ := line_walk_descent sub lowMember different.symm
    have reversed := schedule.indexOf_lt_of_precedes (serial_descent_precedes descent)
    exact (lt_asymm ordered reversed).elim

private theorem same_of_serial_chain {M : RawIncidence} {lower upper : M.Edge}
    (chain : Relation.ReflTransGen M.OSerialNext lower upper) :
    M.SameMaximalOvSegment lower upper := by
  induction chain with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (Or.inl step)

private theorem on_segment_of_incidence {M : RawIncidence}
    {edge incident : M.Edge} {atom : M.Atom} {side : Side}
    (atAtom : M.EdgeAtAtomOnSide atom side incident)
    (same : M.SameMaximalOvSegment edge incident) : atom ∈ M.segmentAtoms edge := by
  obtain ⟨port, owner, _side, read⟩ := M.exists_port_of_edgeAtAtomOnSide atAtom
  refine (M.mem_segmentAtoms edge atom).mpr ⟨port, owner, ?_⟩
  rw [read]
  exact same

private theorem on_line_of_segment {M : RawIncidence}
    {edge : M.Edge} {atom : M.Atom} (member : atom ∈ M.segmentAtoms edge) :
    M.AtomOnLine atom (M.lineOfEdge edge) := by
  obtain ⟨port, owner, same⟩ := (M.mem_segmentAtoms edge atom).mp member
  exact ⟨port, owner, (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩

private theorem c_chain_list {M : RawIncidence} {first last : M.Atom}
    (chain : Relation.TransGen M.OvCStep first last) :
    ∃ atoms : List M.Atom, atoms ≠ [] ∧ (∀ a ∈ atoms, M.atomKind a = .C) ∧
      List.IsChain M.OvParent (first :: atoms) ∧ atoms.getLast? = some last := by
  induction chain with
  | @single last step =>
      exact ⟨[last], by simp, by simpa using step.2, by simpa using step.1, rfl⟩
  | @tail middle last _ step ih =>
      obtain ⟨atoms, nonempty, kinds, connected, final⟩ := ih
      refine ⟨atoms ++ [last], by simp, ?_, ?_, by simp⟩
      · intro a member
        rcases List.mem_append.mp member with member | member
        · exact kinds a member
        · simpa using (List.mem_singleton.mp member) ▸ step.2
      · apply List.IsChain.append connected (by simp)
        intro a ha b hb
        have middleRead : a = middle := by
          simpa only [List.getLast?_cons_of_ne_nil nonempty, final,
            Option.mem_def, Option.some.injEq] using ha.symm
        have lastRead : b = last := by simpa using hb.symm
        exact middleRead ▸ lastRead ▸ step.1

/-- A primitive pair has exactly one common original particle line. The
given ov-parent segment supplies existence; an alternative actual line
traversal is ruled out by its intermediate C-chain or by NoTwo. -/
theorem q1217_primitive_pair_unique_common_line {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (layers : LayerData M)
    (n n' : M.Atom) (primitive : M.PrimitivePair layers n n') :
    ∃! line : M.Line, M.AtomOnLine n line ∧ M.AtomOnLine n' line := by
  have precedes : M.Precedes n' n := M.precedes_of_ovParent path primitive.2.1
  have different : n ≠ n' := by
    intro same
    rw [same] at precedes
    exact acyclic n' precedes
  obtain ⟨upper, lower, upperAt, lowerAt, direct⟩ := primitive.2.1
  have directSame := same_of_serial_chain direct
  have firstMember := on_segment_of_incidence upperAt (M.sameMaximalOvSegment_refl upper)
  have secondMember := on_segment_of_incidence lowerAt (M.sameMaximalOvSegment_symm directSame)
  refine ⟨M.lineOfEdge upper,
    ⟨on_line_of_segment firstMember, on_line_of_segment secondMember⟩, ?_⟩
  intro line both
  let schedule := acyclic.definition73AtomLinearization
  obtain ⟨edge, descent, edgeOwner⟩ := q1217_serial_path_of_atoms_on_line path schedule
    both.2 both.1 (schedule.indexOf_lt_of_precedes precedes)
  obtain ⟨lastC, lastCase, lastUpper, lastUpperAt, chain⟩ := M.p125_serialPath_collapse descent
  obtain ⟨_parent, lastVia, _reach⟩ := M.p125_serialPath_last descent
  rcases lastCase with same | cChain
  · subst lastC
    have firstOther := on_segment_of_incidence lastUpperAt (M.sameMaximalOvSegment_refl lastUpper)
    have secondOther := on_segment_of_incidence lastVia.2.2
      (M.sameMaximalOvSegment_symm (same_of_serial_chain chain))
    have sameSegment := noTwo n n' different upper lastUpper
      firstMember secondMember firstOther secondOther
    exact edgeOwner.symm.trans
      ((M.lineOfEdge_eq_of_sameMaximalOvSegment (same_of_serial_chain chain)).trans
        (M.lineOfEdge_eq_of_sameMaximalOvSegment sameSegment).symm)
  · obtain ⟨atoms, nonempty, kinds, connected, final⟩ := c_chain_list cChain
    apply False.elim
    apply primitive.2.2
    refine ⟨atoms, nonempty, kinds, ?_⟩
    apply List.IsChain.append connected (by simp)
    intro a ha b hb
    have lastRead : a = lastC := by
      simpa only [List.getLast?_cons_of_ne_nil nonempty, final,
        Option.mem_def, Option.some.injEq] using ha.symm
    have childRead : b = n' := by simpa using hb.symm
    exact lastRead ▸ childRead ▸ ⟨lastUpper, edge, lastUpperAt, lastVia.2.2, chain⟩

private theorem original_pair_bond {M : RawIncidence}
    (path : M.LinePathWellFormed) {n n' : M.Atom}
    (different : n ≠ n') (parent : M.OvParent n n') :
    M.PieceBondBetween Finset.univ {n, n'} n n' := by
  obtain ⟨upper, lower, upperAt, lowerAt, chain⟩ := parent
  obtain ⟨p, ownerP, sideP, edgeP⟩ := M.exists_port_of_edgeAtAtomOnSide upperAt
  obtain ⟨q, ownerQ, sideQ, edgeQ⟩ := M.exists_port_of_edgeAtAtomOnSide lowerAt
  have seesP : M.SeesAtom p n' := Or.inl ⟨sideP, lower, lowerAt, edgeP ▸ chain⟩
  have seesQ : M.SeesAtom q n := Or.inr ⟨sideQ, upper, upperAt, edgeQ ▸ chain⟩
  refine ⟨p, q, ownerP, ownerQ, ?_, ?_, seesP, seesQ⟩
  · exact M.piecePortForm_eq_bond_of_seesAtom path (by simp [SegmentIntact])
      (by simp) (by simpa only [ownerP] using different.symm) seesP
  · exact M.piecePortForm_eq_bond_of_seesAtom path (by simp [SegmentIntact])
      (by simp) (by simpa only [ownerQ] using different) seesQ

private theorem actual_old_line_at_atom_injective
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    ∀ (atom : F.incidence.Atom) (first last : F.incidence.Line),
      F.incidence.AtomOnLine atom first → F.incidence.AtomOnLine atom last →
      outputOldLine data wf A true first = outputOldLine data wf A true last → first = last := by
  intro F atom first last firstOn lastOn same
  let originalP : data.incidence.Definition73AtomBranchPresentationFamily := fun a =>
    Definition73AtomBranchPresentation.ofBottomPortPair wf.linePathWellFormed
      (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts a)
  let nativeP := generalCutOutputBranchPresentationFamily data wf A true
    (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic A originalP)
  let atomDecode := generalCutOutputAtomEquiv data wf A true
  let wfF := generalCutOutputData_wellFormed data wf A true
  have choices (line : F.incidence.Line) (onLine : F.incidence.AtomOnLine atom line) :
      line = F.incidence.lineOfEdge (F.incidence.portEdge (nativeP atom).bottomFirst) ∨
        line = F.incidence.lineOfEdge (F.incidence.portEdge (nativeP atom).bottomSecond) := by
    obtain ⟨port, owner, lineRead⟩ := onLine
    obtain ⟨bottom, member, bottomRead⟩ :=
      F.incidence.exists_bottomPort_lineOfEdge_eq wfF.linePathWellFormed owner
    rcases (nativeP atom).bottom_exhaustive bottom member with rfl | rfl
    · exact Or.inl (bottomRead.trans lineRead).symm
    · exact Or.inr (bottomRead.trans lineRead).symm
  have read := outputOldLine_originalPresentation_bottomOwners data wf A true originalP atom
  have firstRead := congrArg Prod.fst read
  have secondRead := congrArg Prod.snd read
  have originalDifferent :
      data.incidence.lineOfEdge (data.incidence.portEdge (originalP (atomDecode atom).val).bottomFirst) ≠
        data.incidence.lineOfEdge (data.incidence.portEdge (originalP (atomDecode atom).val).bottomSecond) := by
    apply (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts (atomDecode atom).val).lineOfPortEdge_ne
      wf.linePathWellFormed
  rcases choices first firstOn with rfl | rfl <;>
    rcases choices last lastOn with rfl | rfl
  · rfl
  · exact (originalDifferent (firstRead.symm.trans (same.trans secondRead))).elim
  · exact (originalDifferent (firstRead.symm.trans (same.symm.trans secondRead))).elim
  · rfl

private theorem actual_old_line_atom_reflect
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    ∀ (atom : F.incidence.Atom) (line : F.incidence.Line), F.incidence.AtomOnLine atom line →
      data.incidence.AtomOnLine (atoms atom).val (outputOldLine data wf A true line) := by
  intro F atoms atom line onLine
  let ports := generalCutOutputPortEquiv data wf A true
  obtain ⟨_, owners, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  obtain ⟨port, owner, read⟩ := onLine
  refine ⟨(ports port).val, (owners port).trans (congrArg (fun a => (atoms a).val) owner), ?_⟩
  exact (outputOldLine_port data wf A true port).symm.trans
    (congrArg (outputOldLine data wf A true) read)

private theorem actual_free_line_alternative
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf A true
    let wfF := generalCutOutputData_wellFormed data wf A true
    let restriction := generalCutOutputRealization data wf A true
    ∀ line : F.incidence.Line,
      (∃ original : UntouchedOriginalEdge wf.linePathWellFormed A,
        data.incidence.edgeForm original.val = .emptyEnd ∧
        (restriction.edgeEquiv.symm (wfF.linePathWellFormed.lineEnds.topEndOf line).val).val =
          generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic A (Sum.inl original) ∧
        outputOldLine data wf A true line = data.incidence.lineOfEdge original.val) ∨
      ∃ atom : F.incidence.Atom, F.incidence.AtomOnLine atom line := by
  intro F wfF restriction line
  let top := wfF.linePathWellFormed.lineEnds.topEndOf line
  obtain ⟨_end, empty | ⟨port, member, _side⟩⟩ :=
    (F.incidence.isTopEnd_iff top.val).mp top.property
  · let retained := restriction.edgeEquiv.symm top.val
    have wholeEmpty := (restriction.edgeForm_map retained).symm.trans
      (by simpa only [retained, Equiv.apply_symm_apply] using empty)
    change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic A).edgeForm retained.val =
      .emptyEnd at wholeEmpty
    obtain ⟨carrier, named⟩ :=
      (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic A).surjective retained.val
    cases carrier with
    | inl original =>
        have originalEmpty : data.incidence.edgeForm original.val = .emptyEnd := by
          rw [← named, generalCutRaw_untouched_edgeForm] at wholeEmpty
          exact wholeEmpty
        refine Or.inl ⟨original, originalEmpty, named.symm, ?_⟩
        have old := outputOldLine_lineOfEdge data wf A true top.val
        change outputOldLine data wf A true (F.incidence.lineOfEdge top.val) =
          (generalCutRaw wf.linePathWellFormed wf.parentAcyclic A).lineOfEdge retained.val at old
        rw [← named, generalCutRaw_untouched_lineOfEdge] at old
        simpa only [top, RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using old
    | inr affected =>
        obtain ⟨edgeClass, localEdge⟩ := affected
        exact ((generalCutRaw_affected_not_empty wf.linePathWellFormed wf.parentAcyclic A
          edgeClass localEdge) (by rw [named]; exact wholeEmpty)).elim
  · have incident := (F.incidence.mem_portsOfEdge top.val port).mp member
    exact Or.inr ⟨F.incidence.portAtom port, port, rfl,
      (congrArg F.incidence.lineOfEdge incident).trans
        (wfF.linePathWellFormed.lineEnds.lineOfEdge_topEndOf line)⟩

private theorem empty_original_line_has_no_atom {M : RawIncidence}
    (path : M.LinePathWellFormed) {empty : M.Edge} (form : M.edgeForm empty = .emptyEnd)
    {atom : M.Atom} : ¬ M.AtomOnLine atom (M.lineOfEdge empty) := by
  intro onLine
  let bottom : M.BottomEnd := ⟨empty, (M.isBottomEnd_iff empty).mpr
    ⟨(M.mem_endEdges empty).mpr (Or.inr (Or.inr form)), Or.inl form⟩⟩
  have emptyBottom : (path.lineEnds.bottomEndOf (M.lineOfEdge empty)).val = empty :=
    congrArg Subtype.val (path.lineEnds.bottomEndOf_lineOfEdge bottom)
  have emptyFiber := path.edgesOfLine_eq_singleton_of_bottom_emptyEnd
    (M.lineOfEdge empty) (by rw [emptyBottom]; exact form)
  obtain ⟨port, _owner, lineRead⟩ := onLine
  have member := (M.mem_edgesOfLine (M.lineOfEdge empty) (M.portEdge port)).mpr lineRead
  rw [emptyFiber, Finset.mem_singleton, emptyBottom] at member
  have portMember := (M.mem_portsOfEdge empty port).mpr member
  rw [M.portsOfEdge_eq_empty_of_emptyEnd path.emptyEndArity form] at portMember
  exact Finset.notMem_empty _ portMember

/-- The actual free Choice1 head reads distinct original particle lines.
The map is the existing literal general-cut old-line reader, including
every retained original empty line. -/
theorem q1217_actual_choice_one_outputOldLine_injective
    (data : MoleculeData) (wf : data.WellFormed) (noTwo : data.incidence.NoTwoOvSegments)
    (n n' : data.incidence.Atom) (primitive : data.incidence.PrimitivePair data.layers n n') :
    Function.Injective (outputOldLine data wf ({n, n'} : Finset data.incidence.Atom) true) := by
  let A : Finset data.incidence.Atom := {n, n'}
  let F := generalCutOutputData data wf A true
  let wfF := generalCutOutputData_wellFormed data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let first := atoms.symm ⟨n, by simp [A]⟩
  let second := atoms.symm ⟨n', by simp [A]⟩
  have firstRead : (generalCutOutputAtomEquiv data wf A true first).val = n :=
    congrArg Subtype.val (atoms.apply_symm_apply _)
  have secondRead : (generalCutOutputAtomEquiv data wf A true second).val = n' :=
    congrArg Subtype.val (atoms.apply_symm_apply _)
  have sourceDifferent : n ≠ n' := by
    intro same
    have ordered := data.incidence.precedes_of_ovParent wf.linePathWellFormed primitive.2.1
    rw [same] at ordered
    exact wf.parentAcyclic n' ordered
  have nativeDifferent : first ≠ second := by
    intro same
    exact sourceDifferent (firstRead.symm.trans ((congrArg decode same).trans secondRead))
  have exhaustive (a : F.incidence.Atom) : a = first ∨ a = second := by
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at selected
    rcases selected with same | same
    · exact Or.inl (atoms.injective (Subtype.ext (same.trans firstRead.symm)))
    · exact Or.inr (atoms.injective (Subtype.ext (same.trans secondRead.symm)))
  have image : (Finset.univ : Finset F.incidence.Atom).image
      (fun a => (generalCutOutputAtomEquiv data wf A true a).val) = A := by
    ext a
    constructor
    · rintro member
      obtain ⟨native, _member, read⟩ := Finset.mem_image.mp member
      rw [← read]
      exact of_decide_eq_true (atoms native).property
    · intro member
      let native := atoms.symm ⟨a, decide_eq_true member⟩
      exact Finset.mem_image.mpr ⟨native, Finset.mem_univ _,
        congrArg Subtype.val (atoms.apply_symm_apply _)⟩
  have originalBond := original_pair_bond wf.linePathWellFormed sourceDifferent primitive.2.1
  have nativeBond := (q1217_actual_free_piece_bond_iff data wf A ∅ (Finset.empty_subset A)
    Finset.univ first second (Finset.mem_univ _) (Finset.mem_univ _) nativeDifferent).mpr
    (by simpa only [Finset.sdiff_empty, image, firstRead, secondRead] using originalBond)
  have actualBond : F.incidence.PieceBondBetween Finset.univ Finset.univ first second := by
    simpa using nativeBond
  obtain ⟨bondPort, _otherPort, bondOwner, _otherOwner, _form, _otherForm, visible, _otherVisible⟩ := actualBond
  let common := F.incidence.lineOfEdge (F.incidence.portEdge bondPort)
  have firstCommon : F.incidence.AtomOnLine first common := ⟨bondPort, bondOwner, rfl⟩
  have secondCommon : F.incidence.AtomOnLine second common :=
    on_line_of_segment (F.incidence.mem_segmentAtoms_of_seesAtom visible)
  obtain ⟨originalCommon, _originalBoth, unique⟩ :=
    q1217_primitive_pair_unique_common_line wf.linePathWellFormed wf.parentAcyclic
      noTwo data.layers n n' primitive
  have commonRead : outputOldLine data wf A true common = originalCommon := by
    apply unique
    constructor
    · have read := actual_old_line_atom_reflect data wf A first common firstCommon
      simpa only [firstRead] using read
    · have read := actual_old_line_atom_reflect data wf A second common secondCommon
      simpa only [secondRead] using read
  intro left right same
  rcases actual_free_line_alternative data wf A left with
    ⟨oldLeft, leftEmpty, leftEdge, leftOwner⟩ | ⟨leftAtom, leftOn⟩
  · rcases actual_free_line_alternative data wf A right with
      ⟨oldRight, rightEmpty, rightEdge, rightOwner⟩ | ⟨rightAtom, rightOn⟩
    · have originalOwner : data.incidence.lineOfEdge oldLeft.val =
          data.incidence.lineOfEdge oldRight.val := leftOwner.symm.trans (same.trans rightOwner)
      have originalEdge : oldLeft.val = oldRight.val := by
        let firstEnd : data.incidence.TopEnd := ⟨oldLeft.val, (data.incidence.isTopEnd_iff _).mpr
          ⟨(data.incidence.mem_endEdges _).mpr (Or.inr (Or.inr leftEmpty)), Or.inl leftEmpty⟩⟩
        let lastEnd : data.incidence.TopEnd := ⟨oldRight.val, (data.incidence.isTopEnd_iff _).mpr
          ⟨(data.incidence.mem_endEdges _).mpr (Or.inr (Or.inr rightEmpty)), Or.inl rightEmpty⟩⟩
        have read := congrArg wf.linePathWellFormed.lineEnds.topEndOf originalOwner
        rw [wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge firstEnd,
          wf.linePathWellFormed.lineEnds.topEndOf_lineOfEdge lastEnd] at read
        exact congrArg (fun e : data.incidence.TopEnd => e.val) read
      have original : oldLeft = oldRight := Subtype.ext originalEdge
      have decoded :
          (generalCutOutputRealization data wf A true).edgeEquiv.symm
              (wfF.linePathWellFormed.lineEnds.topEndOf left).val =
            (generalCutOutputRealization data wf A true).edgeEquiv.symm
              (wfF.linePathWellFormed.lineEnds.topEndOf right).val := by
        apply Subtype.ext
        exact leftEdge.trans ((congrArg
          (fun old => generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic A (Sum.inl old))
          original).trans rightEdge.symm)
      have ends := (generalCutOutputRealization data wf A true).edgeEquiv.symm.injective decoded
      have lines := congrArg F.incidence.lineOfEdge ends
      simpa only [RawIncidence.LineEndWellFormed.lineOfEdge_topEndOf] using lines
    · have reflected := actual_old_line_atom_reflect data wf A rightAtom right rightOn
      rw [← same, leftOwner] at reflected
      exact (empty_original_line_has_no_atom wf.linePathWellFormed leftEmpty reflected).elim
  · rcases actual_free_line_alternative data wf A right with
      ⟨oldRight, rightEmpty, rightEdge, rightOwner⟩ | ⟨rightAtom, rightOn⟩
    · have reflected := actual_old_line_atom_reflect data wf A leftAtom left leftOn
      rw [same, rightOwner] at reflected
      exact (empty_original_line_has_no_atom wf.linePathWellFormed rightEmpty reflected).elim
    · by_cases atomsSame : leftAtom = rightAtom
      · subst rightAtom
        exact actual_old_line_at_atom_injective data wf A leftAtom left right leftOn rightOn same
      · have ownerIsCommon : outputOldLine data wf A true left = originalCommon := by
          apply unique
          have leftOriginal := actual_old_line_atom_reflect data wf A leftAtom left leftOn
          have rightOriginal := actual_old_line_atom_reflect data wf A rightAtom right rightOn
          rw [← same] at rightOriginal
          rcases exhaustive leftAtom with leftFirst | leftSecond <;>
            rcases exhaustive rightAtom with rightFirst | rightSecond
          · exact (atomsSame (leftFirst.trans rightFirst.symm)).elim
          · rw [leftFirst, firstRead] at leftOriginal
            rw [rightSecond, secondRead] at rightOriginal
            exact ⟨leftOriginal, rightOriginal⟩
          · rw [leftSecond, secondRead] at leftOriginal
            rw [rightFirst, firstRead] at rightOriginal
            exact ⟨rightOriginal, leftOriginal⟩
          · exact (atomsSame (leftSecond.trans rightSecond.symm)).elim
        have sameCommonLeft := ownerIsCommon.trans commonRead.symm
        have sameCommonRight := same.symm.trans sameCommonLeft
        have commonAt (atom : F.incidence.Atom) : F.incidence.AtomOnLine atom common := by
          rcases exhaustive atom with rfl | rfl
          · exact firstCommon
          · exact secondCommon
        exact (actual_old_line_at_atom_injective data wf A leftAtom left common
          leftOn (commonAt leftAtom) sameCommonLeft).trans
          (actual_old_line_at_atom_injective data wf A rightAtom right common
            rightOn (commonAt rightAtom) sameCommonRight).symm

end

end Boltzmann.HardSphere
