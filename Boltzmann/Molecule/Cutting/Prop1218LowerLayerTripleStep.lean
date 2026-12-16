module

public import Boltzmann.Molecule.Cutting.Prop1218LowerLayerTriple
public import Boltzmann.Molecule.Cutting.Prop1218LowerTripleStep

/-!
# Both actual lower triple intermediate states with the upper retained

The singleton is cut in the original whole state and its remaining pair
in the literal next whole state. Pair priority excludes a second old mark
at the singleton boundary. Lower survivors therefore remain degree three
or four, and the final lower reference geometry is preserved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The literal singleton followed by the remaining pair is valid in its
actual intermediate whole state, with no degree-two intermediate survivor. -/
theorem p1218_lowerLayer_triple_intermediate
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {R : Finset M.Atom} {U : M.proposition1217UD}
    (state : M.proposition1218LowerLayerNearProper hbond R U.state U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noPair : ∀ x ∈ U.lower, ∀ y ∈ U.lower, M.degreeIn U.state x = 3 → M.degreeIn U.state y = 3 →
      M.proposition1218OvAdjacentIn U.state x y → x = y)
    {a b c : M.Atom} (ha : a ∈ U.lower) (hb : b ∈ U.lower) (hc : c ∈ U.lower) (distinct : a ≠ c)
    (first : M.proposition1218OvAdjacentIn U.state a b)
    (last : M.proposition1218OvAdjacentIn U.state b c)
    (aThree : M.degreeIn U.state a = 3) (bFour : M.degreeIn U.state b = 4) (cThree : M.degreeIn U.state c = 3) :
    M.PieceIsThree U.state {a} ∧ M.PieceIsThirtyThree (U.state \ {a}) {b, c} ∧
      (∀ q ∈ U.lower \ {a}, M.degreeIn (U.state \ {a}) q = 3 ∨ M.degreeIn (U.state \ {a}) q = 4) ∧
      M.proposition1218LowerLayerNearProper hbond R (U.state \ {a, b, c}) (U.lower \ {a, b, c}) := by
  classical
  have ba : b ≠ a := by intro equal; rw [equal] at bFour; omega
  have unrelated : ¬ M.proposition1218OvAdjacentIn U.state a c :=
    fun edge => distinct (noPair a ha c hc aThree cThree edge)
  have cAlive : c ∈ U.lower \ {a} := Finset.mem_sdiff.mpr ⟨hc, by simpa using distinct.symm⟩
  have cOutside : c ∉ M.proposition1218StageTwoOvBoundary U.state U.lower {a} := by
    intro boundary
    obtain ⟨_, x, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary U.state U.lower {a} c).mp boundary
    have equal : x = a := Finset.mem_singleton.mp singleton
    exact unrelated ((equal ▸ near).symm)
  have cDegree := p1218_boundary_degree_eq_of_not_mem path regular (proposition1217_lower_subset_state U) cAlive cOutside
  have bDrop := M.degreeIn_erase_of_ovAdjacentIn path acyclic regular noTwo (state.carrier hb) ba first.symm
  rw [← Finset.sdiff_singleton_eq_erase, bFour] at bDrop
  have bThree : M.degreeIn (U.state \ {a}) b = 3 := by omega
  have pair := p1218_pieceIsThirtyThree_of_ovAdjacent path regular
    (p1218_ovAdjacent_sdiff_singleton_of_unrelated path last distinct unrelated) bThree
    (cDegree.trans cThree)
  refine ⟨M.pieceIsThree_of_degreeIn_eq_three path regular aThree, pair, ?_,
    p1218_lowerLayer_nearProper_triple_cut path acyclic regular noTwo state noReverse noPair
      ha hb hc distinct first last aThree cThree⟩
  have connected : ∀ x y : M.AtomIn ({a} : Finset M.Atom),
      M.proposition1218SameOvComponentWithin U.state {a} x y := by
    intro x y
    have equal : x = y := Subtype.ext ((Finset.mem_singleton.mp x.property).trans
      (Finset.mem_singleton.mp y.property).symm)
    subst y
    exact Relation.EqvGen.refl _
  intro q alive
  have law := p1218_boundary_degree_law path acyclic regular noTwo hbond (U := U)
    state.proper.1 noReverse (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_nonempty a) connected alive
  change M.degreeIn (U.state \ {a}) q +
    (if q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower {a} then 1 else 0) = M.degreeIn U.state q at law
  by_cases boundary : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower {a}
  · obtain ⟨_, x, singleton, near⟩ := (p1218_mem_stageTwoOvBoundary U.state U.lower {a} q).mp boundary
    have qa : q ≠ a := fun equal => (Finset.mem_sdiff.mp alive).2 (by simp [equal])
    have edge : M.proposition1218OvAdjacentIn U.state q a := (Finset.mem_singleton.mp singleton) ▸ near
    have four : M.degreeIn U.state q = 4 := by
      rcases p1218_lowerLayer_nearProper_degrees state q (Finset.mem_sdiff.mp alive).1 with three | four
      · exact False.elim (qa (noPair q (Finset.mem_sdiff.mp alive).1 a ha three aThree edge))
      · exact four
    rw [ite_eq_left boundary, four] at law
    exact Or.inl (by omega)
  · rw [ite_eq_right boundary, Nat.add_zero] at law
    rw [law]
    exact p1218_lowerLayer_nearProper_degrees state q (Finset.mem_sdiff.mp alive).1

end Boltzmann.Molecule.RawIncidence
