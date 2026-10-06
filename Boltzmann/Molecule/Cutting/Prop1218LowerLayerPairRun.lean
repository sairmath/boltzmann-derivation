module

public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerPair
public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerCut
public import Boltzmann.Molecule.Cutting.Prop1218LowerPairRun

/-!
# Actual lower pair repair with upper atoms still present

The legal pair internally supplies the changed pivot and four-degree
reference boundary. The original whole-state Run records its literal
single pair cut. The same reference layer geometry survives, with zero
Four, one actual general 33 and no degree-two lower survivor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Execute the same adjacent-pair repair as one actual original Run.
The next single-loss invariant and absence of degree two follow from
source geometry; neither is an input certificate. -/
theorem p1218_lowerLayer_nearProper_pair_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R : Finset M.Atom} {U : M.proposition1217UD}
    (state : M.proposition1218LowerLayerNearProper hbond R U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {a b : M.Atom} (ha : a ∈ U.lower) (hb : b ∈ U.lower) (distinct : a ≠ b)
    (edge : M.proposition1218OvAdjacentIn U.state a b)
    (aThree : M.degreeIn U.state a = 3) (bThree : M.degreeIn U.state b = 3) :
    ∃ P : M.proposition1217Run,
      P.start = U.state ∧ P.steps = [(U.state, {a, b})] ∧ P.remaining = U.state \ {a, b} ∧
      M.PieceIsThirtyThree U.state {a, b} ∧ P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 ∧
      M.proposition1218LowerLayerNearProper hbond R P.remaining (U.lower \ {a, b}) ∧
      ∀ q ∈ U.lower \ {a, b}, M.degreeIn P.remaining q = 3 ∨ M.degreeIn P.remaining q = 4 := by
  classical
  have inside : ({a, b} : Finset M.Atom) ⊆ U.lower :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have connected : ∀ x y : M.AtomIn ({a, b} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin U.state {a, b} x y := by
    have reach (x : M.AtomIn ({a, b} : Finset M.Atom)) :
        M.proposition1218SameOvComponentWithin U.state {a, b} x ⟨a, by simp⟩ := by
      rcases Finset.mem_insert.mp x.property with same | singleton
      · have equal : x = (⟨a, by simp⟩ : M.AtomIn ({a, b} : Finset M.Atom)) := Subtype.ext same
        rw [equal]
        exact Relation.EqvGen.refl _
      · apply Relation.EqvGen.rel
        change M.proposition1218OvAdjacentIn U.state x.val a
        rw [Finset.mem_singleton.mp singleton]
        exact edge.symm
    intro x y
    exact Relation.EqvGen.trans _ _ _ (reach x) (Relation.EqvGen.symm _ _ (reach y))
  have boundary := p1218_lowerLayer_nearProper_pair_boundary_four path state noReverse ha hb distinct
    edge aThree bThree
  have next : M.proposition1218LowerLayerNearProper hbond R (U.state \ {a, b}) (U.lower \ {a, b}) := by
    rcases p1218_lowerLayer_nearProper_pair_has_changed state ha hb distinct edge aThree bThree
        with changed | changed
    · exact p1218_lowerLayer_nearProper_cut_connected path acyclic regular noTwo state noReverse inside
        connected ⟨a, by simp⟩ changed (fun q member => (boundary q member).1)
    · exact p1218_lowerLayer_nearProper_cut_connected path acyclic regular noTwo state noReverse inside
        connected ⟨b, by simp⟩ changed (fun q member => (boundary q member).1)
  have shape := p1218_pieceIsThirtyThree_of_ovAdjacent path regular edge aThree bThree
  let P : M.proposition1217Run := {
    start := U.state
    steps := [(U.state, {a, b})]
    piece_subset := by simpa only [List.mem_singleton, forall_eq] using inside.trans (proposition1217_lower_subset_state U)
    elementary := by simpa only [List.mem_singleton, forall_eq] using
      M.pieceIsElementary_of_pieceIsThirtyThree shape
    chain := by simp
    head := by simp }
  have remaining : P.remaining = U.state \ {a, b} := rfl
  have notFour : ¬ M.PieceIsFour U.state {a, b} := by
    intro four
    have one := M.card_eq_one_of_pieceIsFour four
    have two := M.card_eq_two_of_pieceIsThirtyThree shape
    omega
  refine ⟨P, rfl, rfl, remaining, shape, ?_, ?_, ?_, ?_⟩
  · change ([(U.state, {a, b})].countP fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0
    simp [notFour]
  · simp [P, shape]
  · exact remaining ▸ next
  · rw [remaining]
    exact p1218_lowerLayer_nearProper_degrees next

end Boltzmann.Molecule.RawIncidence
