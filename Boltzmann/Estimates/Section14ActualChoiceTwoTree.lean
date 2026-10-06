module

public import Boltzmann.Molecule.Section14ClusterGoodBlocks
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalShapes
public import Boltzmann.Estimates.Prop1217ActualTallyTerminalOrder

/-!
# Choice 2 on the actual analytical cut-tree carrier

For Section 14.3 Point 5, the already constructed physical cluster blocks
produce the same complete tally on the actual regularized molecule. The
existing actual spine constructor then supplies its literal free and
fixed outputs, all terminal components and their chronological order.
The original near/far good certificates and zero Four count are retained.
This supplies the cut tree required by the existing P9.9 velocity-image
result; no singular-measure composition law is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition
open scoped NNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- The actual Choice 2 run supplies the native cut tree used in P9.9,
with every terminal component and every original good block retained. -/
theorem physical_choice_two_actual_witnesses
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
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
    physical_cluster_good_witnesses M member hasAtom reduction presentations contacts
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

/-- The existing reference API projects the SAME physical pair witnesses. -/
theorem physical_choice_two_actual_references
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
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
    physical_choice_two_actual_witnesses M member hasAtom reduction presentations contacts
  exact ⟨blocks, index, first, second, tally, start, record, four, shapes, notSame, good, terminals, ordered⟩

/-- The original actual-tree API projects the SAME reference family and
keeps its public statement unchanged. -/
theorem physical_choice_two_actual_cut_tree
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {tau : ℝ≥0}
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
    physical_choice_two_actual_references M member hasAtom reduction presentations contacts
  exact ⟨blocks, index,
    (fun q => (data.incidence.portEdge (first q).port, data.incidence.portEdge (second q).port)),
    tally, start, record, four, shapes, good, terminals, ordered⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
