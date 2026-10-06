module

public import Boltzmann.Estimates.Section14ActualChoiceTwoTree
public import Boltzmann.Molecule.Section14ClusterGoodTree
public import Boltzmann.Molecule.Section14NativeContactCases

/-!
# Actual Choice 2 integrals retain all cyclic-cluster gains

Apply the copied-contact near/far partition to the very pairs and tally
constructed from the physical Section 14 molecule. Each measurable test
is bounded by the supplied native localized input, so all its spatial,
velocity and original-time support bounds persist. Every test's actual
nonzero support has the full cyclic-cluster good count on the same ordered
component list. Their native integrals sum exactly at every fixed root.
This connects the combinatorial certificates to the analytical subcases
needed for (14.28), without assuming singular cut-kernel composition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition MeasureTheory RetainedFixedTopDisintegration
open scoped NNReal ENNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The same actual cut tree carries measurable native subcase inputs with
all original cluster gains and an exact every-root integral decomposition. -/
theorem physical_choice_two_native_witness_cases
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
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
    physical_choice_two_actual_witnesses M member hasAtom reduction presentations contacts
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

/-- The existing reference API projects the SAME physical pair witnesses. -/
theorem physical_choice_two_native_reference_cases
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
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
    physical_choice_two_native_witness_cases M member hasAtom positive reduction presentations contacts schedule input measurableInput
  exact ⟨blocks, index, first, second, tally, qCase, start, record, notSame, four, shapes,
    measurableCase, dominated, caseSupport, good, integral, terminals, ordered⟩

/-- The original native-case API projects the SAME complete reference
family and keeps its public statement unchanged. -/
theorem physical_choice_two_native_cases
    {d N : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) {gamma : RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (contacts : ∀ atom : M.data.incidence.Atom,
      (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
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
    physical_choice_two_native_reference_cases M member hasAtom positive reduction presentations contacts
      schedule input measurableInput
  exact ⟨tally,
    (fun q => (data.incidence.portEdge (first q).port, data.incidence.portEdge (second q).port)),
    qCase, start, four, shapes, measurableCase, dominated, caseSupport, good, integral, terminals, ordered⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
