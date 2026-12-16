module

public import Boltzmann.Molecule.Section14CyclicClusterOriginalGood
public import Boltzmann.Molecule.Section14ClusterBlockConcatenation
public import Boltzmann.Molecule.Section14CyclicClusterRanks

/-!
# Actual original blocks with one good certificate at every cyclic rank

Use the existing complete chronology for all other ranks, including empty
root pieces. At each rank occupied by a positive original exact cluster,
use its proved original good block. Distinct clusters have distinct ranks,
so this constructs one compatible whole run with all good certificates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
open scoped NNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M) (hasAtom : Nonempty M.data.incidence.Atom)

/-- Produce the actual complete original run together with its original
near/far good certificate for every positive exact cluster, without a
supplied good-count or block-existence hypothesis. -/
theorem physical_cluster_good_witnesses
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
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ _pairs : (q : Q) → Section14FirstPairWitness data.incidence (blocks (index q)).steps
        (first q).port (second q).port,
      ∃ R : data.incidence.proposition1217Run,
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧
      ∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first q).port) (data.incidence.portEdge (second q).port) j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps) := by
  intro data boundary root original support Q n
  obtain ⟨anchor, index, owns⟩ := cyclic_cluster_rank_embedding M member presentations
  obtain ⟨fallback, originalRun, endpoints, _, _, originalSteps, originalFour, originalShapes⟩ :=
    physical_complete_cluster_run M member hasAtom reduction presentations contacts
  have fallbackMember (i : Fin n) (entry : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (selected : entry ∈ (fallback i).steps) : entry ∈ originalRun.steps := by
    rw [originalSteps, List.mem_flatten]
    exact ⟨(fallback i).steps, List.mem_ofFn.mpr ⟨i, rfl⟩, selected⟩
  have entries (i : Fin n) : ∃ R : data.incidence.proposition1217Run,
      R.start = stateAfter M member i.val ∧ R.remaining = stateAfter M member (i.val + 1) ∧
      R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∀ q : Q, index q = i → ∃ first second : Section14FreeReference data.incidence R.steps,
        ∃ _pair : Section14FirstPairWitness data.incidence R.steps first.port second.port,
        ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
          (data.incidence.portEdge second.port) ∧
        ∀ (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
          1 ≤ (GoodnessContext.mk epsilon
            (support ∩ nearFarCases d data.incidence epsilon
              (data.incidence.portEdge first.port) (data.incidence.portEdge second.port) j) links layers).goodCount
            (data.incidence.section14RecordedPieces R.steps) := by
    by_cases occupied : ∃ q : Q, index q = i
    · obtain ⟨q, atIndex⟩ := occupied
      have positive := (owns q).1.symm ▸ q.property
      obtain ⟨R, first, second, pairWitness, start, finish, four, shapes, notSame, good⟩ :=
        physical_cyclic_cluster_original_witnesses M member hasAtom reduction presentations contacts (anchor q) positive
      have atRank : rank M member
          (M.data.incidence.deletedClusterOfCAtom M.wellFormed.atomsHaveTwoBottomPorts (anchor q).val) = i.val :=
        (owns q).2.trans (congrArg Fin.val atIndex)
      refine ⟨R, ?_, ?_, four, shapes, ?_⟩
      · rw [start, remainingAt_eq_stateAfter, atRank]
      · rw [finish, remainingAt_eq_stateAfter, stateAfter_remove_piece, atRank]
      · intro other same
        have equal : other = q := index.injective (same.trans atIndex.symm)
        subst other
        exact ⟨first, second, pairWitness, notSame, good⟩
    · refine ⟨fallback i, (endpoints i).1, (endpoints i).2, ?_, ?_, ?_⟩
      · apply List.countP_eq_zero.mpr
        intro entry selected
        exact List.countP_eq_zero.mp originalFour entry (fallbackMember i entry selected)
      · intro entry selected
        exact originalShapes entry (fallbackMember i entry selected)
      · intro q equal
        exact False.elim (occupied ⟨q, equal⟩)
  choose blocks start finish four shapes certificates using entries
  have each (q : Q) := certificates (index q) q rfl
  choose first second pairWitnesses notSame good using each
  obtain ⟨R, rStart, rFinish, steps⟩ := data.incidence.section14_concat_rank_blocks n
    (stateAfter M member) blocks start finish
  have blockMember (entry : Finset data.incidence.Atom × Finset data.incidence.Atom) (selected : entry ∈ R.steps) :
      ∃ i : Fin n, entry ∈ (blocks i).steps := by
    rw [steps, List.mem_flatten] at selected
    obtain ⟨list, memberList, memberEntry⟩ := selected
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp memberList
    exact ⟨i, memberEntry⟩
  have noFour : R.fourCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro entry selected
    obtain ⟨i, member⟩ := blockMember entry selected
    exact List.countP_eq_zero.mp (four i) entry member
  refine ⟨blocks, index, first, second, pairWitnesses, R, rStart.trans (stateAfter_zero M member),
    rFinish.trans (stateAfter_end M member), steps, noFour, ?_, notSame, good⟩
  intro entry selected
  obtain ⟨i, member⟩ := blockMember entry selected
  exact shapes i entry member

/-- The existing reference API projects the SAME physical pair witnesses. -/
theorem physical_cluster_good_references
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
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n),
      ∃ first second : (q : Q) → Section14FreeReference data.incidence (blocks (index q)).steps,
      ∃ R : data.incidence.proposition1217Run,
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      (∀ q, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first q).port)
        (data.incidence.portEdge (second q).port)) ∧
      ∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (data.incidence.portEdge (first q).port) (data.incidence.portEdge (second q).port) j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps) := by
  intro data boundary root original support Q n
  obtain ⟨blocks, index, first, second, _pairs, R, start, finish, record, four, shapes, notSame, good⟩ :=
    physical_cluster_good_witnesses M member hasAtom reduction presentations contacts
  exact ⟨blocks, index, first, second, R, start, finish, record, four, shapes, notSame, good⟩

/-- The original edge-pair block API projects the SAME complete reference
family; its public statement is unchanged. -/
theorem physical_cluster_good_blocks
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
    ∃ (blocks : Fin n → data.incidence.proposition1217Run) (index : Q ↪ Fin n)
      (pairs : Q → data.incidence.Edge × data.incidence.Edge) (R : data.incidence.proposition1217Run),
      R.start = Finset.univ ∧ R.remaining = ∅ ∧
      R.steps = (List.ofFn fun i => (blocks i).steps).flatten ∧ R.fourCount = 0 ∧
      (∀ entry ∈ R.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
        data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) ∧
      ∀ q (links : InitialLinkData data.incidence) (layers : LayerData data.incidence) (j : Fin 2),
        1 ≤ (GoodnessContext.mk epsilon
          (support ∩ nearFarCases d data.incidence epsilon (pairs q).1 (pairs q).2 j) links layers).goodCount
          (data.incidence.section14RecordedPieces (blocks (index q)).steps) := by
  intro data boundary root original support Q n
  obtain ⟨blocks, index, first, second, R, start, finish, record, four, shapes, _, good⟩ :=
    physical_cluster_good_references M member hasAtom reduction presentations contacts
  exact ⟨blocks, index,
    (fun q => (data.incidence.portEdge (first q).port, data.incidence.portEdge (second q).port)),
    R, start, finish, record, four, shapes, good⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
