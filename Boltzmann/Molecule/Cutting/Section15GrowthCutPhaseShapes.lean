module

public import Boltzmann.Molecule.Cutting.Section15GrowthCutPhasePair
public import Boltzmann.Molecule.Cutting.Section15GrowthCutPhaseActual

/-!
# The forced growth pair has actual {33A} shape

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), page 186.
The base insertion is degree three by its unique original prefix bond;
the distinguished partner is degree three by the literal selection test.
The final transversal puts that partner above or below the base, so its
two fixed ends after deleting the insertion lie on one side. All actual
output conclusions below refer to the unchanged complete-molecule replay.
Fullness and standard NoTwo remain explicit structural inputs. No physical
goodness or complete Proposition-15.1 conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem prefix_pair_shape
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull) (noTwo : M.NoTwoOvSegments)
    {B C : Finset M.Atom} (w : M.Section15TransversalWitness B) (inside : C ⊆ B)
    {n m : M.Atom} (nB : n ∈ B) (nC : n ∉ C) (mB : m ∉ B)
    (adjacent : M.BondAdjacent n m)
    (nThree : M.degreeIn (Finset.univ \ C) n = 3)
    (mThree : M.degreeIn (Finset.univ \ C) m = 3) :
    M.PieceIsThirtyThreeA (Finset.univ \ C) {n, m} := by
  have mC : m ∉ C := fun member => mB (inside member)
  have different : n ≠ m := fun equal => mB (equal ▸ nB)
  have nS : n ∈ Finset.univ \ C := by simp [nC]
  have mS : m ∈ Finset.univ \ C := by simp [mC]
  have h33 := M.toy_pieceIsThirtyThree_of_adjacent path acyclic allC
    nS mS different adjacent nThree mThree
  have drop := M.toy_adjacent_degree_erase path acyclic allC noTwo
    nS mS different.symm adjacent
  have two : M.degreeIn ((Finset.univ \ C).erase n) m = 2 := by omega
  have mNew : m ∈ (Finset.univ \ C).erase n := Finset.mem_erase.mpr ⟨different.symm, mS⟩
  have state : (Finset.univ \ C).erase n = Finset.univ \ insert n C := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert]
    tauto
  have cutInside : insert n C ⊆ B := Finset.insert_subset_iff.mpr ⟨nB, inside⟩
  have mNotCut : m ∉ insert n C := fun member => mB (cutInside member)
  have original (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact (M.isFull_iff_no_fixedEnd).mp full _
  refine ⟨h33, n, m, different, rfl,
    M.pieceIsTwoAt_of_degreeIn_two path acyclic (M.isRegular_of_isCMolecule allC)
      mNew two ?_⟩
  intro _
  rcases w.mem_plus_or_minus mB with plus | minus
  · have noTop : M.NoCTopFixedEndIn (Finset.univ \ insert n C) (w.plus \ insert n C) :=
      M.section15Trans_noTop_cut_set path acyclic allC (Finset.subset_univ _)
        (fun p _ _ _ => original p)
        (fun a ha q hq => w.base_not_parent a (cutInside ha) q (Finset.mem_sdiff.mp hq).1)
    refine ⟨.bottom, ?_⟩
    intro p atAtom fixed
    cases side : M.portSide p with
    | bottom => rfl
    | top =>
        apply False.elim
        apply noTop p (atAtom ▸ Finset.mem_sdiff.mpr ⟨plus, mNotCut⟩) (allC _) side
        simpa only [state] using fixed
  · have noBottom : M.NoCBottomFixedEndIn (Finset.univ \ insert n C) (w.minus \ insert n C) :=
      M.section15Trans_noBottom_cut_set path acyclic allC (Finset.subset_univ _)
        (fun p _ _ _ => original p)
        (fun a ha q hq => w.minus_not_parent q (Finset.mem_sdiff.mp hq).1
          a (Finset.mem_union_left _ (cutInside ha)))
    refine ⟨.top, ?_⟩
    intro p atAtom fixed
    cases side : M.portSide p with
    | top => rfl
    | bottom =>
        apply False.elim
        apply noBottom p (atAtom ▸ Finset.mem_sdiff.mpr ⟨minus, mNotCut⟩) (allC _) side
        simpa only [state] using fixed

/-- Every pair actually selected in this phase is {33A}, with its exact
recorded pre-state. The only possible extra removed atom is the same fixed
activation partner, whose absence prevents it from being selected again. -/
theorem Section15OneBondGrowth.cutPhase_pair_shapes
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {C B S : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation C added B)
    (w : M.Section15TransversalWitness B) {m : M.Atom} (outside : m ∉ B)
    (state : S = Finset.univ \ C ∨ S = (Finset.univ \ C) \ {m}) :
    ∀ entry ∈ (M.section15GrowthCutPhase m S added).1,
      (∃ n : M.Atom, entry.2 = .upperPair n m) →
      M.PieceIsThirtyThreeA entry.1 entry.2.atoms := by
  induction growth generalizing S with
  | nil => simp [section15GrowthCutPhase]
  | @cons C B rest n fresh bond attached unique _ tail ih =>
      let op := M.section15GrowthCutAction m n S
      have nextState : S \ op.atoms = Finset.univ \ insert n C ∨
          S \ op.atoms = (Finset.univ \ insert n C) \ {m} := by
        rcases state with first | second
        · rw [first]
          by_cases pair : m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3
          · right
            dsimp [op, section15GrowthCutAction]
            rw [ite_eq_left pair]
            ext q
            simp only [ToyMainAction.atoms, Finset.mem_sdiff, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            tauto
          · left
            dsimp [op, section15GrowthCutAction]
            rw [ite_eq_right pair]
            ext q
            simp only [ToyMainAction.atoms, Finset.mem_sdiff, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            tauto
        · have absent : m ∉ S := by rw [second]; simp
          right
          have notPair : ¬ (m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3) :=
            fun pair => absent pair.1
          dsimp [op, section15GrowthCutAction]
          rw [ite_eq_right notPair, second]
          ext q
          simp only [ToyMainAction.atoms, Finset.mem_sdiff, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton]
          tauto
      intro entry member isPair
      rcases List.mem_cons.mp member with rfl | later
      · by_cases pair : m ∈ S ∧ M.BondAdjacent n m ∧ M.degreeIn S m = 3
        · have exactState : S = Finset.univ \ C := by
            rcases state with first | second
            · exact first
            · have absent : m ∉ S := by rw [second]; simp
              exact (absent pair.1).elim
          have nB := tail.subset (Finset.mem_insert_self n C)
          have nThree := M.section15GrowthCut_degree_eq_three orientation path acyclic allC
            full top bottom noTwo fresh bond attached unique
          have result := prefix_pair_shape path acyclic allC full noTwo w
            (fun a ha => tail.subset (Finset.mem_insert_of_mem ha)) nB fresh outside
            pair.2.1 nThree (exactState ▸ pair.2.2)
          change M.PieceIsThirtyThreeA S (M.section15GrowthCutAction m n S).atoms
          rw [section15GrowthCutAction, ite_eq_left pair]
          change M.PieceIsThirtyThreeA S {n, m}
          rw [exactState]
          exact result
        · obtain ⟨k, equal⟩ := isPair
          simp only [section15GrowthCutAction, ite_eq_right pair] at equal
          cases equal
      · exact ih w outside nextState entry later isPair

/-- Actual complete output counts for one later phase: a forced {33A}
exists and no {4} is emitted. The full-working-carrier and final transversal
premises are explicit, and physical goodness is not identified with shape. -/
theorem Section15OneBondGrowth.cutPhase_actual_gain
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation (M.section15X orientation A ∪ A) added B)
    (w : M.Section15TransversalWitness B) {m : M.Atom}
    (active : m ∈ M.section15XZero orientation B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ (M.section15X orientation A ∪ A))
      (Finset.univ \ (M.section15X orientation A ∪ A))).ToyCutIncidenceMap data.incidence) :
    let outputs := (M.section15GrowthCutPhase_actual allC m
      (Finset.univ \ (M.section15X orientation A ∪ A)) added data wf stateMap).outputs
    1 ≤ section15ActualOutputCount (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ) outputs ∧
      section15ActualOutputCount (fun N => N.PieceIsFour Finset.univ Finset.univ) outputs = 0 := by
  have outside := ((M.mem_section15XZero orientation B m).mp active).1
  have removed : Disjoint (Finset.univ \ (M.section15X orientation A ∪ A))
      (M.section15X orientation A ∪ A) := Finset.disjoint_left.mpr
    (fun _ member inside => (Finset.mem_sdiff.mp member).2 inside)
  have live : B \ (M.section15X orientation A ∪ A) ⊆
      Finset.univ \ (M.section15X orientation A ∪ A) :=
    Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _)
  have noFour := growth.cutPhase_actual_no_four path acyclic allC top bottom outside removed live
    data wf stateMap
  refine ⟨?_, noFour.2⟩
  have valid := growth.cutPhase_valid_no_four path acyclic allC top bottom outside removed live
  have paired := M.section15GrowthCutPhase_actual_output_shapes path allC m _ added
    (fun entry member => (valid entry member).2.1) data wf stateMap
  have count := section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × ToyMainAction M => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)
    (paired.imp (fun _ _ h => h.2.2.2.1))
  rw [count]
  obtain ⟨entry, member, pair⟩ := growth.cutPhase_exists_activation_pair
    path acyclic allC full top bottom noTwo active
  have shape := growth.cutPhase_pair_shapes path acyclic allC full top bottom noTwo
    w outside (Or.inl rfl) entry member pair
  have inFilter : entry ∈ ((M.section15GrowthCutPhase m
      (Finset.univ \ (M.section15X orientation A ∪ A)) added).1.filter
      (fun entry => M.PieceIsThirtyThreeA entry.1 entry.2.atoms)) :=
    List.mem_filter.mpr ⟨member, decide_eq_true shape⟩
  exact List.length_pos_of_mem inFilter

end
end Boltzmann.Molecule.RawIncidence
