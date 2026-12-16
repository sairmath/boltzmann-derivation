module

public import Boltzmann.Molecule.Section14ChoiceTwoNoTwoKeyed
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalShapes
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalOrder
public import Boltzmann.Molecule.Section14NativeContactCases

/-!
# Choice 2 cut tree and native cases keyed on NoTwo

Locked source: arXiv:2408.07818v3, Section 14.3 Point 5 and (14.28)--(14.30),
printed pages 169--171. NoTwo-keyed forms of the published
`physical_choice_two_actual_cut_tree` (Section14ActualChoiceTwoTree) and
`physical_choice_two_native_cases` (Section14ActualNativeCases), together with
their witness/reference forms. Each statement is the published one with the
realizing `AssociatedTopologicalReduction`, its horizon and its contact
certificate replaced by `NoTwoOvSegments` of the original exact T molecule; each
proof is the published proof routed through the NoTwo-keyed cluster chain of
`Section14ChoiceTwoNoTwoKeyed`. The copied regular-contact support, the native
near/far partition and the every-root integral decomposition are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
noncomputable section

section ActualCutTree
open Classical RawIncidence HardSphere ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition
open scoped NNReal

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- NoTwo-keyed `physical_choice_two_actual_witnesses`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_actual_witnesses
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ _pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
        (first q).port (second q).port,
      ∃ tally : data.incidence.proposition1217Tally,
      tally.start = Finset.univ ∧
      tally.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧
      (∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first q).port) (data.incidence.portEdge (second q).port) j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps)) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      (∀ (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom),
        tally.steps[i]? = some sa → tally.steps[j]? = some sb → i < j →
        ∀ (a b : data.incidence.Atom), a ∈ sa.2 → b ∈ sb.2 →
          terminalEquivFin tree (terminalOfOriginalAtom tree a) <
            terminalEquivFin tree (terminalOfOriginalAtom tree b)) := by
  intro data boundary root original support Q n wf
  obtain ⟨blocks, index, first, second, pairWitnesses, R, start, finish, record, four, shapes, notSame, good⟩ :=
    noTwo_cluster_good_witnesses (d := d) (epsilon := epsilon) M member hasAtom noTwo presentations
  let tally : data.incidence.proposition1217Tally :=
    { toproposition1217Run := R
      complete := finish }
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  have allowed : ∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsFour entry.1 entry.2 ∨
      data.incidence.PieceIsThirtyThreeA entry.1 entry.2 := by
    intro entry occurs
    rcases shapes entry occurs with two | three | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inr pair))
  refine ⟨blocks, index, first, second, pairWitnesses, tally, start, record, four, shapes, notSame, good, ?_, ?_⟩
  · intro terminal
    have shape := q1217_actual_tally_terminal_shapes data wf regular tally start allowed terminal
    rcases shape with empty | two | three | four | pair
    · right
      have card := congrArg Finset.card empty
      simpa only [Finset.card_univ, Finset.card_empty, RawIncidence.Atom, Identity.card] using card
    · exact Or.inl (Or.inl two)
    · exact Or.inl (Or.inr (Or.inl three))
    · exact Or.inl (Or.inr (Or.inr (Or.inl four)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl pair.1))))
  · intro i j sa sb first second before a b inA inB
    exact q1217_actual_tally_native_terminal_order data wf tally i j sa sb first second before a b inA inB

/-- NoTwo-keyed `physical_choice_two_actual_references`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_actual_references
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ tally : data.incidence.proposition1217Tally,
      tally.start = Finset.univ ∧
      tally.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧
      (∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first q).port) (data.incidence.portEdge (second q).port) j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps)) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      (∀ (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom),
        tally.steps[i]? = some sa → tally.steps[j]? = some sb → i < j →
        ∀ (a b : data.incidence.Atom), a ∈ sa.2 → b ∈ sb.2 →
          terminalEquivFin tree (terminalOfOriginalAtom tree a) <
            terminalEquivFin tree (terminalOfOriginalAtom tree b)) := by
  intro data boundary root original support Q n wf
  obtain ⟨blocks, index, first, second, _pairs, tally, start, record, four, shapes, notSame, good, terminals, ordered⟩ :=
    noTwo_choice_two_actual_witnesses (d := d) (epsilon := epsilon) M member hasAtom noTwo presentations
  exact ⟨blocks, index, first, second, tally, start, record, four, shapes, notSame, good, terminals, ordered⟩

/-- NoTwo-keyed `physical_choice_two_actual_cut_tree`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_actual_cut_tree
    {d : ℕ} {epsilon : ℝ}
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n)
      (pairs : Q → data.incidence.Edge × data.incidence.Edge) (tally : data.incidence.proposition1217Tally),
      tally.start = Finset.univ ∧
      tally.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (pairs q).1 (pairs q).2 j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps)) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      (∀ (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom),
        tally.steps[i]? = some sa → tally.steps[j]? = some sb → i < j →
        ∀ (a b : data.incidence.Atom), a ∈ sa.2 → b ∈ sb.2 →
          terminalEquivFin tree (terminalOfOriginalAtom tree a) <
            terminalEquivFin tree (terminalOfOriginalAtom tree b)) := by
  intro data boundary root original support Q n wf
  obtain ⟨blocks, index, first, second, tally, start, record, four, shapes, _, good, terminals, ordered⟩ :=
    noTwo_choice_two_actual_references (d := d) (epsilon := epsilon) M member hasAtom noTwo presentations
  exact ⟨blocks, index,
    (fun q => (data.incidence.portEdge (first q).port, data.incidence.portEdge (second q).port)),
    tally, start, record, four, shapes, good, terminals, ordered⟩

end ActualCutTree

section NativeCases
open Classical RawIncidence HardSphere ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition MeasureTheory RetainedFixedTopDisintegration
open scoped NNReal ENNReal

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- NoTwo-keyed `physical_choice_two_native_witness_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_native_witness_cases
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization)
      (input : Definition94Variables d data.incidence → ℝ≥0∞), Measurable input →
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ _pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
        (first q).port (second q).port,
      ∃ (tally : data.incidence.proposition1217Tally) (qCase : (Q → Fin 2) → Definition94Variables d data.incidence → ℝ≥0∞),
      tally.start = Finset.univ ∧
      tally.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, qCase branch state ≤ input state) ∧
      (∀ branch state, qCase branch state ≠ 0 → state ∈ support ∧
        ∀ index, state ∈ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first index).port)
          (data.incidence.portEdge (second index).port) (branch index)) ∧
      (∀ branch, Fintype.card Q ≤
        (GoodnessContext.mk epsilon (Function.support (qCase branch)) data.links data.layers).goodCount
          (data.incidence.section14RecordedPieces tally.steps)) ∧
      (∀ fixed : FixedTopPhase d boundary.data.incidence,
        (∫⁻ state, input state ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
          (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
            boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
          epsilon (fun _ => fixed root)) =
        ∑ branch : Q → Fin 2,
          ∫⁻ state, qCase branch state ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
            (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
              boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
            epsilon (fun _ => fixed root)) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      (∀ (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom),
        tally.steps[i]? = some sa → tally.steps[j]? = some sb → i < j →
        ∀ (a b : data.incidence.Atom), a ∈ sa.2 → b ∈ sb.2 →
          terminalEquivFin tree (terminalOfOriginalAtom tree a) <
            terminalEquivFin tree (terminalOfOriginalAtom tree b)) := by
  intro data boundary root original support Q n wf schedule input measurableInput
  obtain ⟨blocks, index, first, second, pairWitnesses, tally, start, record, four, shapes, notSame, good, terminals, ordered⟩ :=
    noTwo_choice_two_actual_witnesses (d := d) (epsilon := epsilon) M member hasAtom noTwo presentations
  let pairs := fun q : Q =>
    (data.incidence.portEdge (first q).port, data.incidence.portEdge (second q).port)
  obtain ⟨qCase, measurableCase, dominated, caseSupport, integral⟩ :=
    Section14RootSegment.native_contact_case_decomposition root schedule boundary.wellFormed.linePathWellFormed
      boundary.wellFormed.parentAcyclic
      (M.section14RootSegment_uniqueFixed member.2.2.2.1 (section14_exact_T_connected member) hasAtom)
      original positive pairs input measurableInput
  refine ⟨blocks, index, first, second, pairWitnesses, tally, qCase, start, record, notSame, four, shapes, measurableCase, dominated, caseSupport, ?_, integral,
    terminals, ordered⟩
  intro branch
  let ctx : GoodnessContext d data.incidence :=
    ⟨epsilon, Function.support (qCase branch), data.links, data.layers⟩
  have each (q : Q) : 1 ≤ ctx.goodCount (data.incidence.section14RecordedPieces (blocks (index q)).steps) := by
    apply (good q data.links data.layers (branch q)).trans
    apply section14_goodCount_restrict
    intro state nonzero
    exact ⟨(caseSupport branch state nonzero).1, (caseSupport branch state nonzero).2 q⟩
  have count := section14_goodCount_indexed ctx
    (fun i => data.incidence.section14RecordedPieces (blocks i).steps) index each
  have same : data.incidence.section14RecordedPieces tally.steps =
      (List.ofFn fun i => data.incidence.section14RecordedPieces (blocks i).steps).flatten := by
    rw [record]
    simp only [section14RecordedPieces, List.map_flatten, List.map_ofFn]
    rfl
  rwa [same]

/-- NoTwo-keyed `physical_choice_two_native_reference_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_native_reference_cases
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let n := Fintype.card M.data.incidence.DeletedCluster
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization)
      (input : Definition94Variables d data.incidence → ℝ≥0∞), Measurable input →
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ (tally : data.incidence.proposition1217Tally) (qCase : (Q → Fin 2) → Definition94Variables d data.incidence → ℝ≥0∞),
      tally.start = Finset.univ ∧
      tally.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, qCase branch state ≤ input state) ∧
      (∀ branch state, qCase branch state ≠ 0 → state ∈ support ∧
        ∀ index, state ∈ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first index).port)
          (data.incidence.portEdge (second index).port) (branch index)) ∧
      (∀ branch, Fintype.card Q ≤
        (GoodnessContext.mk epsilon (Function.support (qCase branch)) data.links data.layers).goodCount
          (data.incidence.section14RecordedPieces tally.steps)) ∧
      (∀ fixed : FixedTopPhase d boundary.data.incidence,
        (∫⁻ state, input state ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
          (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
            boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
          epsilon (fun _ => fixed root)) =
        ∑ branch : Q → Fin 2,
          ∫⁻ state, qCase branch state ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
            (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
              boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
            epsilon (fun _ => fixed root)) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      (∀ (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom),
        tally.steps[i]? = some sa → tally.steps[j]? = some sb → i < j →
        ∀ (a b : data.incidence.Atom), a ∈ sa.2 → b ∈ sb.2 →
          terminalEquivFin tree (terminalOfOriginalAtom tree a) <
            terminalEquivFin tree (terminalOfOriginalAtom tree b)) := by
  intro data boundary root original support Q n wf schedule input measurableInput
  obtain ⟨blocks, index, first, second, _pairs, tally, qCase, start, record, notSame, four, shapes,
      measurableCase, dominated, caseSupport, good, integral, terminals, ordered⟩ :=
    noTwo_choice_two_native_witness_cases M member hasAtom positive noTwo presentations schedule input measurableInput
  exact ⟨blocks, index, first, second, tally, qCase, start, record, notSame, four, shapes,
    measurableCase, dominated, caseSupport, good, integral, terminals, ordered⟩

/-- NoTwo-keyed `physical_choice_two_native_cases`:
the published statement with the realizing trajectory and its contact
certificate replaced by `NoTwoOvSegments` of the original molecule, proved
by the published proof with that NoTwo supplied. -/
theorem noTwo_choice_two_native_cases
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (noTwo : M.data.incidence.NoTwoOvSegments)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily) :
    let data := M.section14RegularizedData member.2.2.2.1 (section14_exact_T_connected member) hasAtom member.2.2.1
    let boundary := M.section14RootBoundary member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let root := M.section14RootSegmentFixedTop member.2.2.2.1 (section14_exact_T_connected member) hasAtom
    let original := fun atom => M.section14RootBoundaryPresentationEquiv member.2.2.2.1
      (section14_exact_T_connected member) hasAtom atom (presentations atom)
    let support : Set (Definition94Variables d data.incidence) := Section14RootSegment.stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d boundary.data.incidence |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    let Q := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1 (section14_exact_T_connected member) hasAtom
      member.2.2.1 (member.1.trans member.2.1.symm)
    ∀ (schedule : boundary.data.incidence.Definition73AtomLinearization)
      (input : Definition94Variables d data.incidence → ℝ≥0∞), Measurable input →
    ∃ (tally : data.incidence.proposition1217Tally)
      (pairs : Q → data.incidence.Edge × data.incidence.Edge)
      (qCase : (Q → Fin 2) → Definition94Variables d data.incidence → ℝ≥0∞),
      tally.start = Finset.univ ∧ tally.fourCount = 0 ∧
      (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, qCase branch state ≤ input state) ∧
      (∀ branch state, qCase branch state ≠ 0 → state ∈ support ∧
        ∀ index, state ∈ nearFarCases d data.incidence epsilon (pairs index).1 (pairs index).2 (branch index)) ∧
      (∀ branch, Fintype.card Q ≤
        (GoodnessContext.mk epsilon (Function.support (qCase branch)) data.links data.layers).goodCount
          (data.incidence.section14RecordedPieces tally.steps)) ∧
      (∀ fixed : FixedTopPhase d boundary.data.incidence,
        (∫⁻ state, input state ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
          (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
            boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
          epsilon (fun _ => fixed root)) =
        ∑ branch : Q → Fin 2,
          ∫⁻ state, qCase branch state ∂retainedFixedTopKernel (Section14RootSegment.schedule root schedule)
            (Section14RootSegment.incidence_linePathWellFormed root boundary.wellFormed.linePathWellFormed
              boundary.wellFormed.parentAcyclic) (Section14RootSegment.presentations root original)
            epsilon (fun _ => fixed root)) ∧
      let tree := q1217ActualNativeCutSpine data wf (tally.steps.map Prod.snd)
      (∀ terminal : TerminalComponent tree,
        (terminalData tree terminal).incidence.PieceIsElementary Finset.univ Finset.univ ∨
          (terminalData tree terminal).incidence.atomCount = 0) ∧
      (∀ (i j : ℕ) (sa sb : Finset data.incidence.Atom × Finset data.incidence.Atom),
        tally.steps[i]? = some sa → tally.steps[j]? = some sb → i < j →
        ∀ (a b : data.incidence.Atom), a ∈ sa.2 → b ∈ sb.2 →
          terminalEquivFin tree (terminalOfOriginalAtom tree a) <
            terminalEquivFin tree (terminalOfOriginalAtom tree b)) := by
  intro data boundary root original support Q wf schedule input measurableInput
  obtain ⟨blocks, index, first, second, tally, qCase, start, _, _, four, shapes,
      measurableCase, dominated, caseSupport, good, integral, terminals, ordered⟩ :=
    noTwo_choice_two_native_reference_cases M member hasAtom positive noTwo presentations
      schedule input measurableInput
  exact ⟨tally,
    (fun q => (data.incidence.portEdge (first q).port, data.incidence.portEdge (second q).port)),
    qCase, start, four, shapes, measurableCase, dominated, caseSupport, good, integral, terminals, ordered⟩

end NativeCases

end
end Boltzmann.Molecule.Section14ClusterPieces
