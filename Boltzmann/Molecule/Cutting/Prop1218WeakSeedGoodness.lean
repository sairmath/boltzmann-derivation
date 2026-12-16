module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeWeakSeeds
public import Boltzmann.Molecule.Cutting.Prop1218LowerGoodThirtyThreeB

/-!
# Original-D goodness after removal of the actual current weak seeds

A later ThirtyThreeB pair has a bond still intact in the seed state.
Its weak atoms and any weak pair would therefore have been selected as
seeds. Prove zero weak degeneracies only on that actual two-atom piece,
then use the original physical goodness theorem with the same D. No
zero count on all raw remaining lower pairs or phase transport is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every later ThirtyThreeB in the lower carrier outside the original
current weak seeds is good under that same original splitting datum. -/
theorem p1218_after_weakSeeds_thirtyThreeB_good
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) {d : ℕ} (D : M.SplittingData d)
    (seedState L : Finset M.Atom) {S A : Finset M.Atom}
    (later : S ⊆ seedState)
    (outside : A ⊆ L \ M.proposition1218StageThreeWeakSeeds seedState D L)
    (shape : M.PieceIsThirtyThreeB S A) : M.IsGoodPiece S A D := by
  classical
  obtain ⟨m, n, different, carrier, bond, _, _⟩ := shape.1
  have live : M.proposition1218OvAdjacentIn seedState m n := by
    obtain ⟨p, _, owner, _, form, _, sees, _⟩ := bond
    have intact := section12_segmentIntact_of_piecePortForm_eq_bond form
    have originalIntact : M.SegmentIntact seedState (M.portEdge p) :=
      fun _ member => later (intact member)
    cases side : M.portSide p with
    | bottom => exact Or.inl ⟨p, owner, side, originalIntact, different.symm, sees⟩
    | top =>
        obtain ⟨q, qOwner, qSide, same, back⟩ := M.exists_bottom_port_of_seesAtom_top side sees
        exact Or.inr ⟨q, qOwner, qSide, (M.segmentIntact_congr seedState same).mp originalIntact,
          different, by simpa only [owner] using back⟩
  have noAtom : ∀ a ∈ A, ¬ M.definition1216WeaklyDegenerateAtom D a := by
    intro a member weak
    have retained := Finset.mem_sdiff.mp (outside member)
    exact retained.2 (p1218_stageThree_weakAtom_mem_seeds seedState D retained.1 weak)
  have noPair : ∀ a ∈ A, ∀ b ∈ A, ¬ M.definition1216WeaklyDegeneratePair D a b := by
    intro a first b second weak
    have adjacent : M.proposition1218OvAdjacentIn seedState a b := by
      rw [carrier, Finset.mem_insert, Finset.mem_singleton] at first second
      rcases first with rfl | rfl <;> rcases second with rfl | rfl
      · exact False.elim (weak.1 rfl)
      · exact live
      · exact live.symm
      · exact False.elim (weak.1 rfl)
    have retainedA := Finset.mem_sdiff.mp (outside first)
    have retainedB := Finset.mem_sdiff.mp (outside second)
    have selected := p1218_stageThree_weakPair_mem_pairs seedState D retainedA.1 retainedB.1
      ⟨weak, adjacent⟩
    exact retainedA.2 (p1218_stageThree_weakPair_subset_seeds seedState D selected (by simp))
  have emptyAtoms : M.definition1216WeaklyDegenerateAtoms D A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨inside, weak⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
    exact noAtom a inside weak
  have emptyPairs : M.definition1216WeaklyDegeneratePairs D A = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro pair member
    obtain ⟨⟨inside, _⟩, a, first, b, second, weak⟩ :=
      definition1216_mem_weaklyDegeneratePairs.mp member
    exact noPair a (inside first) b (inside second) weak
  have noWeak : M.definition1216WeakDegeneracyCount D A = 0 := by
    unfold definition1216WeakDegeneracyCount
    simp only [emptyAtoms, emptyPairs, Finset.card_empty, Nat.zero_add]
  exact p1218_lower_thirtyThreeB_isGoodPiece path acyclic regular noTwo top D noWeak
    (Finset.Subset.refl A) shape

end Boltzmann.Molecule.RawIncidence
