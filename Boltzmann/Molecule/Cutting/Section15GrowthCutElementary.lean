module

public import Boltzmann.Molecule.Cutting.Section15InitialCutChoice

/-!
# Singleton types after the activation partner has been removed

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), page 186.
The paired activation atom has no other surviving neighbor in the final
transversal base. Thus its removal does not change the degree of a later
recorded insertion. Every singleton in the growth phase is genuinely {3},
including those after the distinguished partner was cut. Fullness and the
standard NoTwo input remain explicit; no physical goodness is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- A degree-three exterior partner has only its selected live base
neighbor. The other side's two ports remain nonfixed by transversality. -/
theorem section15GrowthCut_partner_no_other_base_neighbor
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {B C : Finset M.Atom} (w : M.Section15TransversalWitness B) (inside : C ⊆ B)
    {m n : M.Atom} (outside : m ∉ B) (nB : n ∈ B) (nC : n ∉ C)
    (adjacent : M.BondAdjacent n m) (three : M.degreeIn (Finset.univ \ C) m = 3) :
    ∀ q ∈ B \ insert n C, ¬ M.BondAdjacent m q := by
  have mC : m ∉ C := fun member => outside (inside member)
  have mS : m ∈ Finset.univ \ C := by simp [mC]
  have nS : n ∈ Finset.univ \ C := by simp [nC]
  have original (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd).mp full _
  intro q hq adj
  obtain ⟨qB, qNot⟩ := Finset.mem_sdiff.mp hq
  have qC : q ∉ C := fun member => qNot (Finset.mem_insert_of_mem member)
  have qS : q ∈ Finset.univ \ C := by simp [qC]
  have qn : q ≠ n := fun equal => qNot (equal ▸ Finset.mem_insert_self n C)
  rcases w.mem_plus_or_minus outside with plus | minus
  · have noTop : M.NoCTopFixedEndIn (Finset.univ \ C) (w.plus \ C) :=
      M.section15Trans_noTop_cut_set path acyclic allC (Finset.subset_univ _)
        (fun p _ _ _ => original p)
        (fun a ha b hb => w.base_not_parent a (inside ha) b (Finset.mem_sdiff.mp hb).1)
    have mn : M.Parent m n := adjacent.resolve_left (w.base_not_parent n nB m plus)
    have mq : M.Parent m q := adj.resolve_right (w.base_not_parent q qB m plus)
    have equal := M.toy_child_unique_of_degree_three_noTop path acyclic allC top mS three
      (fun p atAtom side => noTop p (atAtom ▸ Finset.mem_sdiff.mpr ⟨plus, mC⟩) (allC _) side)
      nS qS mn mq
    exact qn equal.symm
  · have noBottom : M.NoCBottomFixedEndIn (Finset.univ \ C) (w.minus \ C) :=
      M.section15Trans_noBottom_cut_set path acyclic allC (Finset.subset_univ _)
        (fun p _ _ _ => original p)
        (fun a ha b hb => w.minus_not_parent b (Finset.mem_sdiff.mp hb).1
          a (Finset.mem_union_left _ (inside ha)))
    have nm : M.Parent n m := adjacent.resolve_right
      (w.minus_not_parent m minus n (Finset.mem_union_left _ nB))
    have qm : M.Parent q m := adj.resolve_left
      (w.minus_not_parent m minus q (Finset.mem_union_left _ qB))
    have reversed := (M.toyReverse_noCTopFixedEndIn allC _ _).mpr noBottom
    have equal := M.toyReverse.toy_child_unique_of_degree_three_noTop
      (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC
      (M.toyReverse_twoTopPorts bottom) mS
      ((M.toyReverse_degreeIn allC _ _).trans three)
      (fun p atAtom side => reversed p (atAtom ▸ Finset.mem_sdiff.mpr ⟨minus, mC⟩) (allC _) side)
      nS qS ((M.toyReverse_parent _ _).mpr nm) ((M.toyReverse_parent _ _).mpr qm)
    exact qn equal.symm

/-- The only extra removed atom is the fixed partner; once removed, it
has no live neighbor in the unprocessed base. This is a local geometric
invariant, subsequently derived from the actual execution. -/
def Section15GrowthCutElementaryState (M : RawIncidence)
    (m : M.Atom) (B C S : Finset M.Atom) : Prop :=
  S = Finset.univ \ C ∨
    (S = (Finset.univ \ C) \ {m} ∧ ∀ q ∈ B \ C, ¬ M.BondAdjacent m q)

/-- The complete recorded growth phase cuts only genuine {3} singletons
and {33A} pairs, after as well as before the activation partner is removed. -/
theorem Section15OneBondGrowth.cutPhase_piece_shapes_of_state
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {C B S : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation C added B)
    (w : M.Section15TransversalWitness B) {m : M.Atom} (outside : m ∉ B)
    (state : M.Section15GrowthCutElementaryState m B C S) :
    ∀ entry ∈ (M.section15GrowthCutPhase m S added).1,
      M.PieceIsThree entry.1 entry.2.atoms ∨ M.PieceIsThirtyThreeA entry.1 entry.2.atoms := by
  induction growth generalizing S with
  | nil => simp [section15GrowthCutPhase]
  | @cons C B rest n fresh bond attached unique trans tail ih =>
      let op := M.section15GrowthCutAction m n S
      have nB := tail.subset (Finset.mem_insert_self n C)
      have inBase : C ⊆ B := fun a ha => tail.subset (Finset.mem_insert_of_mem ha)
      have different : n ≠ m := fun equal => outside (equal ▸ nB)
      have initialThree := M.section15GrowthCut_degree_eq_three orientation path acyclic allC
        full top bottom noTwo fresh bond attached unique
      have nThree : M.degreeIn S n = 3 := by
        rcases state with first | ⟨second, remote⟩
        · simpa only [first] using initialThree
        · rw [second, Finset.sdiff_singleton_eq_erase]
          rw [M.toy_degree_erase_of_not_adjacent path allC
            (Finset.mem_erase.mpr ⟨different, by simp [fresh]⟩)
            (remote n (Finset.mem_sdiff.mpr ⟨nB, fresh⟩))]
          exact initialThree
      have weakState : S = Finset.univ \ C ∨ S = (Finset.univ \ C) \ {m} :=
        state.imp id And.left
      have headShape : M.PieceIsThree S op.atoms ∨ M.PieceIsThirtyThreeA S op.atoms := by
        by_cases pair : m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3
        · right
          have allPairs := (Section15OneBondGrowth.cons fresh bond attached unique trans tail).cutPhase_pair_shapes
            path acyclic allC full top bottom noTwo w outside weakState
          exact allPairs (S, op) List.mem_cons_self ⟨n, by simp only [op, section15GrowthCutAction, ite_eq_left pair]⟩
        · left
          simpa only [op, section15GrowthCutAction, ite_eq_right pair, ToyMainAction.atoms] using
            M.pieceIsThree_of_degreeIn_eq_three path (M.isRegular_of_isCMolecule allC) nThree
      have nextState : M.Section15GrowthCutElementaryState m B (insert n C) (S \ op.atoms) := by
        rcases state with first | ⟨second, remote⟩
        · by_cases pair : m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3
          · right
            refine ⟨?_, M.section15GrowthCut_partner_no_other_base_neighbor path acyclic allC full
              top bottom w inBase outside nB fresh pair.2.1 (first ▸ pair.2.2)⟩
            dsimp [op, section15GrowthCutAction]
            rw [ite_eq_left pair, first]
            ext q
            simp only [ToyMainAction.atoms, Finset.mem_sdiff, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            tauto
          · left
            dsimp [op, section15GrowthCutAction]
            rw [ite_eq_right pair, first]
            ext q
            simp only [ToyMainAction.atoms, Finset.mem_sdiff, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            tauto
        · have absent : m ∉ S := by rw [second]; simp
          have noPair : ¬ (m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3) :=
            fun pair => absent pair.1
          right
          refine ⟨?_, ?_⟩
          · dsimp [op, section15GrowthCutAction]
            rw [ite_eq_right noPair, second]
            ext q
            simp only [ToyMainAction.atoms, Finset.mem_sdiff, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            tauto
          · intro q hq
            exact remote q (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1,
              fun member => (Finset.mem_sdiff.mp hq).2 (Finset.mem_insert_of_mem member)⟩)
      intro entry member
      rcases List.mem_cons.mp member with rfl | later
      · exact headShape
      · exact ih w outside nextState entry later

/-- The source start state derives the invariant with no extra degree,
post-pair neighbor, terminal, or output-shape hypothesis. -/
theorem Section15OneBondGrowth.cutPhase_piece_shapes
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation C added B)
    (w : M.Section15TransversalWitness B) {m : M.Atom} (outside : m ∉ B) :
    ∀ entry ∈ (M.section15GrowthCutPhase m (Finset.univ \ C) added).1,
      M.PieceIsThree entry.1 entry.2.atoms ∨ M.PieceIsThirtyThreeA entry.1 entry.2.atoms :=
  growth.cutPhase_piece_shapes_of_state path acyclic allC full top bottom noTwo w outside (Or.inl rfl)

end
end Boltzmann.Molecule.RawIncidence
