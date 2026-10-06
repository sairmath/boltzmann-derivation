module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesInvariant
public import Boltzmann.Molecule.Cutting.ToyCutMainActionShapes
public import Boltzmann.Molecule.Cutting.Section15TransFinalNoTwo

/-!
# Literal refinement shapes of the MAINTRUP central core

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(3)--(4),
pages 184--185, using Definition 13.12 and the existing Section 11 greedy
refinement. Every original refinement is a two/three singleton or a
thirty-three pair. Upper pairs are not split. The actual triple operation
retains its ordered three-singleton then thirty-three pair. No pair is
identified with physical goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The exact current original refinement positions, including the
post-first-singleton state of an actual greedy triple refinement. -/
def section15MaintrCoreRefinements
    (steps : List (Finset M.Atom × ToyMainAction M)) : List (UpState M × Finset M.Atom) :=
  steps.flatMap fun entry => entry.2.entries ⟨entry.1, ∅, ∅⟩

/-- All printed core actions have genuinely disjoint internal refinements. -/
theorem Section15MaintrCoreStep.refinement_pairwise
    {A U S T : Finset M.Atom} {op : ToyMainAction M}
    (step : M.Section15MaintrCoreStep A U S op T) : op.refinement.Pairwise Disjoint := by
  cases step with
  | @repair action _ legal =>
      cases action with
      | pair r s => simp [ToyMainAction.refinement, ToyGreedyAction.refinement]
      | triple r s t =>
          have hrs := legal.2.2.2.2.1
          have hrt := legal.2.2.2.2.2.2.1
          simp [ToyMainAction.refinement, ToyGreedyAction.refinement,
            Finset.disjoint_singleton_left, hrs, hrt]
  | _ => simp [ToyMainAction.refinement]

/-- The lowest upper member of an actual cross pair has exactly degree
three: its lower partner gives the third port, while its already removed
upper child excludes degree four. -/
theorem Section15MaintrCoreStep.upperPair_degree
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {n p : M.Atom}
    (step : M.Section15MaintrUpCoreStep orientation A S (.upperPair n p) T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A)) :
    M.degreeIn S n = 3 := by
  cases step with
  | upperPair _ lowest member adjacent _ =>
      have parent : M.Parent n p := adjacent.resolve_right
        (M.section15MaintrCore_noReverse orientation top bottom w p (Finset.mem_inter.mp member).2
          n (Finset.mem_inter.mp lowest.1).2)
      have lower := M.toy_three_le_degree_noTop_live_child path acyclic allC top noTop
        lowest.1 (Finset.mem_inter.mp lowest.1).1 (Finset.mem_inter.mp member).1 parent
      have upper := M.section15MaintrCore_lowest_degree_le_three path acyclic allC top bottom
        orientation lowest (fun seed => Finset.disjoint_left.mp seedGone
          (Finset.mem_inter.mp lowest.1).1 seed)
      omega

/-- Source classification of every literal local refinement. The
singleton-two alternative retains the same-side fixed-port requirement. -/
theorem Section15MaintrCoreStep.refinement_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {op : ToyMainAction M}
    (step : M.Section15MaintrUpCoreStep orientation A S op T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A)) :
    ∀ entry ∈ op.entries ⟨S, ∅, ∅⟩,
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsThirtyThree entry.1.remaining entry.2 := by
  have pairDegree {n p : M.Atom} (equal : op = .upperPair n p) : M.degreeIn S n = 3 :=
    (equal ▸ step).upperPair_degree path acyclic allC top bottom orientation w seedGone noTop
  cases step with
  | @upperSingle n _ lowest _ =>
      have lower := M.toy_two_le_degree_noTop_at allC top noTop lowest.1
      have upper := M.section15MaintrCore_lowest_degree_le_three path acyclic allC top bottom
        orientation lowest (fun seed => Finset.disjoint_left.mp seedGone
          (Finset.mem_inter.mp lowest.1).1 seed)
      have shapes : M.PieceIsTwo S {n} ∨ M.PieceIsThree S {n} := by
        by_cases two : M.degreeIn S n = 2
        · left
          refine ⟨n, rfl, M.pieceIsTwoAt_of_degreeIn_two path acyclic
            (M.isRegular_of_isCMolecule allC) (Finset.mem_inter.mp lowest.1).1 two ?_⟩
          intro _
          refine ⟨.bottom, ?_⟩
          intro p atAtom fixed
          cases side : M.portSide p with
          | bottom => rfl
          | top => exact False.elim (noTop p (atAtom ▸ lowest.1) (allC _) side fixed)
        · exact Or.inr (M.pieceIsThree_of_degreeIn_eq_three path
            (M.isRegular_of_isCMolecule allC) (by omega))
      simpa only [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq] using shapes.imp_right Or.inl
  | @upperPair n p _ lowest member adjacent three =>
      have different : n ≠ p := by
        intro equal
        exact Finset.disjoint_left.mp (M.section15MaintrSelectedState_disjoint orientation A)
          (equal ▸ (Finset.mem_inter.mp member).2) (Finset.mem_inter.mp lowest.1).2
      have shape := M.toy_pieceIsThirtyThree_of_adjacent path acyclic allC
        (Finset.mem_inter.mp lowest.1).1 (Finset.mem_inter.mp member).1 different adjacent
        (pairDegree rfl) three
      simpa only [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq] using
        (Or.inr (Or.inr shape) : M.PieceIsTwo S {n,p} ∨ M.PieceIsThree S {n,p} ∨ _)
  | @repair action _ legal =>
      cases action with
      | pair r s =>
          have shape := M.toy_greedyPair_shape path acyclic allC legal
          simpa only [ToyMainAction.entries, ToyMainAction.refinement, ToyGreedyAction.refinement,
            toyRefinementEntries, List.mem_cons, List.not_mem_nil, or_false, forall_eq] using
            (Or.inr (Or.inr shape) : M.PieceIsTwo S {r,s} ∨ M.PieceIsThree S {r,s} ∨ _)
      | triple r s t =>
          obtain ⟨first, second⟩ := M.toy_greedyTriple_refinement_shape path acyclic allC noTwo legal
          intro entry member
          simp only [ToyMainAction.entries, ToyMainAction.refinement, ToyGreedyAction.refinement,
            toyRefinementEntries, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact Or.inr (Or.inl first)
          · exact Or.inr (Or.inr (by simpa only [Finset.sdiff_singleton_eq_erase] using second))
  | @finalSingle n _ _ _ three =>
      have shape := M.pieceIsThree_of_degreeIn_eq_three path (M.isRegular_of_isCMolecule allC) three
      simpa only [ToyMainAction.entries, ToyMainAction.refinement, toyRefinementEntries,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq] using
        (Or.inr (Or.inl shape) : M.PieceIsTwo S {n} ∨ M.PieceIsThree S {n} ∨ M.PieceIsThirtyThree S {n})

/-- Original two/three/thirty-three pieces cannot be degree-four
singletons. This uses actual degrees and cardinalities, not names. -/
theorem section15MaintrCore_shapes_noFour {S A : Finset M.Atom}
    (shape : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨ M.PieceIsThirtyThree S A) :
    M.PieceIsElementary S A ∧ ¬ M.PieceIsFour S A := by
  rcases shape with two | three | pair
  · refine ⟨M.pieceIsElementary_of_pieceIsTwo two, ?_⟩
    obtain ⟨n, rfl, degree, _⟩ := two
    rintro ⟨m, equal, four⟩
    have same := Finset.singleton_injective equal
    subst m
    omega
  · exact ⟨M.pieceIsElementary_of_pieceIsThree three, M.toy_three_not_four three⟩
  · exact ⟨M.pieceIsElementary_of_pieceIsThirtyThree pair,
      (M.toy_thirtyThree_not_singleton_shapes pair).2⟩

end
end Boltzmann.Molecule.RawIncidence
