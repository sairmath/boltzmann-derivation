module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNearProperPair
public import Boltzmann.Molecule.Cutting.Prop1218LowerNearProperCut
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# The actual lower adjacent-pair repair of Definition 13.12(4)

The current ov-adjacency supplies literal facing piece ports, hence an
actual 33 piece for general C/O atoms. Record that cut in the original Run.
The source pair geometry supplies the connected-cut invariant internally:
its actual remainder remains a forest with only degrees three and four.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Two current ov-adjacent degree-three atoms form the original 33 piece.
No fixed-end side assumption chooses between the A and B subtypes. -/
theorem p1218_pieceIsThirtyThree_of_ovAdjacent
    (path : M.LinePathWellFormed) (regular : M.IsRegular)
    {S : Finset M.Atom} {a b : M.Atom}
    (edge : M.proposition1218OvAdjacentIn S a b)
    (aThree : M.degreeIn S a = 3) (bThree : M.degreeIn S b = 3) :
    M.PieceIsThirtyThree S {a, b} := by
  have one {m k : M.Atom} (parent : M.OvParentIn S m k)
      (mThree : M.degreeIn S m = 3) (kThree : M.degreeIn S k = 3) :
      M.PieceIsThirtyThree S {m, k} := by
    obtain ⟨p, owner, side, intact, different, sees⟩ := parent
    obtain ⟨q, qOwner, _, same, qSees⟩ := M.exists_top_port_of_seesAtom_bottom side sees
    have qIntact : M.SegmentIntact S (M.portEdge q) := (M.segmentIntact_congr S same).mp intact
    have qSees' : M.SeesAtom q m := by rw [← owner]; exact qSees
    have mMember : m ∈ ({m, k} : Finset M.Atom) := by simp
    have kMember : k ∈ ({m, k} : Finset M.Atom) := by simp
    have bond : M.PieceBondBetween S {m, k} m k := by
      refine ⟨p, q, owner, qOwner, ?_, ?_, sees, qSees'⟩
      · exact M.piecePortForm_eq_bond_of_seesAtom path intact kMember
          (by rw [owner]; exact different) sees
      · exact M.piecePortForm_eq_bond_of_seesAtom path qIntact mMember
          (by rw [qOwner]; exact different.symm) qSees'
    refine ⟨m, k, different.symm, rfl, bond, ?_, ?_⟩
    · rw [M.pieceDegree_eq_degreeIn path regular mMember]
      exact mThree
    · rw [M.pieceDegree_eq_degreeIn path regular kMember]
      exact kThree
  rcases edge with parent | child
  · exact one parent aThree bThree
  · rw [Finset.pair_comm]
    exact one child bThree aThree

/-- Execute the same adjacent-pair repair as one actual original Run.
The next single-loss invariant and absence of degree two follow from
source geometry; neither is an input certificate. -/
theorem p1218_lower_nearProper_pair_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R S : Finset M.Atom}
    (state : M.proposition1218LowerNearProper hbond R S)
    {a b : M.Atom} (ha : a ∈ S) (hb : b ∈ S) (distinct : a ≠ b)
    (edge : M.proposition1218OvAdjacentIn S a b)
    (aThree : M.degreeIn S a = 3) (bThree : M.degreeIn S b = 3) :
    ∃ P : M.proposition1217Run,
      P.start = S ∧ P.steps = [(S, {a, b})] ∧ P.remaining = S \ {a, b} ∧
      M.PieceIsThirtyThree S {a, b} ∧ P.fourCount = 0 ∧
      P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) = 1 ∧
      M.proposition1218LowerNearProper hbond R P.remaining ∧
      ∀ q ∈ P.remaining, M.degreeIn P.remaining q = 3 ∨ M.degreeIn P.remaining q = 4 := by
  classical
  have inside : ({a, b} : Finset M.Atom) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have connected : ∀ x y : M.AtomIn ({a, b} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin S {a, b} x y := by
    have reach (x : M.AtomIn ({a, b} : Finset M.Atom)) :
        M.proposition1218SameOvComponentWithin S {a, b} x ⟨a, by simp⟩ := by
      rcases Finset.mem_insert.mp x.property with same | singleton
      · have equal : x = (⟨a, by simp⟩ : M.AtomIn ({a, b} : Finset M.Atom)) := Subtype.ext same
        rw [equal]
        exact Relation.EqvGen.refl _
      · apply Relation.EqvGen.rel
        change M.proposition1218OvAdjacentIn S x.val a
        rw [Finset.mem_singleton.mp singleton]
        exact edge.symm
    intro x y
    exact Relation.EqvGen.trans _ _ _ (reach x) (Relation.EqvGen.symm _ _ (reach y))
  have boundary := p1218_lower_nearProper_pair_boundary_four path state ha hb distinct
    edge aThree bThree
  have next : M.proposition1218LowerNearProper hbond R (S \ {a, b}) := by
    rcases p1218_lower_nearProper_pair_has_changed state ha hb distinct edge aThree bThree
        with changed | changed
    · exact p1218_lower_nearProper_cut_connected path acyclic regular noTwo state inside
        connected ⟨a, by simp⟩ changed (fun q member => (boundary q member).1)
    · exact p1218_lower_nearProper_cut_connected path acyclic regular noTwo state inside
        connected ⟨b, by simp⟩ changed (fun q member => (boundary q member).1)
  have shape := p1218_pieceIsThirtyThree_of_ovAdjacent path regular edge aThree bThree
  let P : M.proposition1217Run := {
    start := S
    steps := [(S, {a, b})]
    piece_subset := by simpa only [List.mem_singleton, forall_eq] using inside
    elementary := by simpa only [List.mem_singleton, forall_eq] using
      M.pieceIsElementary_of_pieceIsThirtyThree shape
    chain := by simp
    head := by simp }
  have remaining : P.remaining = S \ {a, b} := rfl
  have notFour : ¬ M.PieceIsFour S {a, b} := by
    intro four
    have one := M.card_eq_one_of_pieceIsFour four
    have two := M.card_eq_two_of_pieceIsThirtyThree shape
    omega
  refine ⟨P, rfl, rfl, remaining, shape, ?_, ?_, ?_, ?_⟩
  · change ([(S, {a, b})].countP fun sa => decide (M.PieceIsFour sa.1 sa.2)) = 0
    simp [notFour]
  · simp [P, shape]
  · exact remaining ▸ next
  · rw [remaining]
    exact p1218_lower_nearProper_degrees next

end Boltzmann.Molecule.RawIncidence
