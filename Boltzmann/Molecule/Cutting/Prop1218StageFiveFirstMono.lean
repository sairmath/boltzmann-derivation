module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveFirstCut
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLiveOrder

/-!
# Local MONO after the actual first Stage 5 cut

The original live descendant focus remains fixed. A first partner must
be an ov-parent of the lowest marked anchor. Its degree-three bottom-port
geometry sends every extra top boundary back into that same live focus.
The two fixed-end conditions are proved in the actual whole remainder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- An intact ov-parent gives an actual downward bond path, including all
serial O intermediates in the current whole state. -/
theorem p1218_liveDown_of_ovParentIn
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {a b : M.Atom}
    (parent : M.OvParentIn S a b) :
    Relation.TransGen (M.proposition1218LiveParent S) a b := by
  classical
  let V : M.proposition1217UD := ⟨S, ∅, S, Finset.empty_union _, Finset.disjoint_empty_left _⟩
  have noReverse : ∀ x ∈ V.lower, ∀ y ∈ V.upper, ¬ M.Parent x y := by
    intro _ _ y empty
    exact False.elim (Finset.notMem_empty y empty)
  obtain ⟨_, chain⟩ := p1218_liveUp_of_ovParentIn path (U := V) noReverse
    (M.mem_of_ovParentIn parent).1 parent
  have reverse {x y : M.Atom}
      (up : Relation.TransGen (M.proposition1218StageTwoLiveUp S S) x y) :
      Relation.TransGen (M.proposition1218LiveParent S) y x := by
    induction up with
    | single edge => exact Relation.TransGen.single edge.2.2
    | tail _ edge ih => exact Relation.TransGen.trans (Relation.TransGen.single edge.2.2) ih
  exact reverse chain

/-- The frozen initial live focus contains every current ov-child of any
of its atoms, with intactness measured in that same initial state. -/
theorem p1218_stageFive_focus_of_ovChildIn
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {n a b : M.Atom}
    (member : a ∈ M.proposition1218StageFiveLiveFocus S n)
    (child : M.OvParentIn S a b) : b ∈ M.proposition1218StageFiveLiveFocus S n := by
  classical
  exact Finset.mem_filter.mpr ⟨(M.mem_of_ovParentIn child).2,
    Relation.ReflTransGen.trans (Finset.mem_filter.mp member).2
      (p1218_liveDown_of_ovParentIn path child).to_reflTransGen⟩

/-- The anchor is highest in its live descendant focus. -/
theorem p1218_stageFive_anchor_highest
    (acyclic : M.ParentAcyclic) {S : Finset M.Atom} {n : M.Atom} (alive : n ∈ S) :
    M.IsHighestIn (M.proposition1218StageFiveLiveFocus S n) n := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨alive, Relation.ReflTransGen.refl⟩, ?_⟩
  intro m member contrary
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp (Finset.mem_filter.mp member).2 with equal | strict
  · subst m
    exact acyclic n contrary
  · exact acyclic n (Relation.TransGen.trans (p1218_precedes_of_liveDown strict) contrary)

/-- A first degree-three partner must be an ov-parent: an ov-child would
belong to the original focus, where every other atom has degree four. -/
theorem p1218_stageFive_first_pair_is_parent
    (path : M.LinePathWellFormed) {S : Finset M.Atom} {n k : M.Atom} (alive : n ∈ S)
    (fullFocus : ∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4)
    (different : k ≠ n) (degree : M.degreeIn S k = 3)
    (adjacent : M.OvParentIn S k n ∨ M.OvParentIn S n k) : M.OvParentIn S k n := by
  classical
  rcases adjacent with parent | child
  · exact parent
  · have member := p1218_stageFive_focus_of_ovChildIn path
      (Finset.mem_filter.mpr ⟨alive, Relation.ReflTransGen.refl⟩) child
    have full := fullFocus k (Finset.mem_sdiff.mpr
      ⟨member, fun equal => different (Finset.mem_singleton.mp equal)⟩)
    omega

/-- The actual first cut produces both local fixed-end conditions for
the subsequent fixed-focus sweep. No post-cut MONO certificate is assumed. -/
theorem p1218_stageFive_firstCut_mono
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S B : Finset M.Atom}
    (noTop : M.NoCTopFixedEndIn S S) {n : M.Atom} (alive : n ∈ S)
    (fullFocus : ∀ m ∈ M.proposition1218StageFiveLiveFocus S n \ {n}, M.degreeIn S m = 4)
    (cut : M.proposition1218StageFiveFirstCut S n B) :
    M.NoCBottomFixedEndIn (S \ B) (M.proposition1218StageFiveLiveFocus S n \ B) ∧
      M.NoCTopFixedEndIn (S \ B) ((S \ B) \ (M.proposition1218StageFiveLiveFocus S n \ B)) := by
  classical
  have nCut : n ∈ B := by cases cut <;> simp
  have removed (b : M.Atom) (member : b ∈ B) :
      b = n ∨ (M.degreeIn S b = 3 ∧ M.OvParentIn S b n) := by
    cases cut with
    | single _ => exact Or.inl (Finset.mem_singleton.mp member)
    | pair _ different degree adjacent =>
        rcases Finset.mem_insert.mp member with equal | member
        · exact Or.inl equal
        · have equal := Finset.mem_singleton.mp member
          subst b
          exact Or.inr ⟨degree,
            p1218_stageFive_first_pair_is_parent path alive fullFocus different degree adjacent⟩
  have highest := p1218_stageFive_anchor_highest acyclic alive
  have cutMember {b : M.Atom} (original : b ∈ S) (gone : b ∉ S \ B) : b ∈ B := by
    by_contra outside
    exact gone (Finset.mem_sdiff.mpr ⟨original, outside⟩)
  constructor
  · intro p member kind side fixed
    obtain ⟨inFocus, notCut⟩ := Finset.mem_sdiff.mp member
    have current : M.portAtom p ∈ S \ B := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp inFocus).1, notCut⟩
    have full := fullFocus (M.portAtom p) (Finset.mem_sdiff.mpr
      ⟨inFocus, fun equal => notCut (Finset.mem_singleton.mp equal ▸ nCut)⟩)
    have old : M.portForm S p ≠ .nonemptyEnd .fixed := by
      intro fixedOld
      have bound := M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty top bottom
        ⟨p, (M.mem_fixedPortsIn S (M.portAtom p) p).mpr ⟨rfl, fixedOld⟩⟩
      omega
    obtain ⟨b, original, gone, parent, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path Finset.sdiff_subset kind side current old fixed
    have above : M.Precedes n (M.portAtom p) := by
      rcases removed b (cutMember original gone) with equal | ⟨_, parentN⟩
      · subst b
        exact M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
      · exact Relation.TransGen.trans
          (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent))
          (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parentN))
    exact highest.2 (M.portAtom p) inFocus above
  · intro p member kind side fixed
    obtain ⟨current, outside⟩ := Finset.mem_sdiff.mp member
    obtain ⟨original, notCut⟩ := Finset.mem_sdiff.mp current
    have notFocus : M.portAtom p ∉ M.proposition1218StageFiveLiveFocus S n :=
      fun inFocus => outside (Finset.mem_sdiff.mpr ⟨inFocus, notCut⟩)
    obtain ⟨b, bAlive, gone, parent, intact, _, sees⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path Finset.sdiff_subset kind side current
        (noTop p original kind side) fixed
    have bCut := cutMember bAlive gone
    have parentN : M.OvParentIn S n (M.portAtom p) := by
      rcases removed b bCut with equal | ⟨degree, parentN⟩
      · exact equal ▸ parent
      · have distinct : b ≠ M.portAtom p := fun equal => notCut (equal ▸ bCut)
        have nDistinct : n ≠ M.portAtom p := fun equal => notCut (equal ▸ nCut)
        have noTopB : M.atomKind b = .C → ∀ q : M.Port, M.portAtom q = b →
            M.portSide q = .top → M.portForm S q ≠ .nonemptyEnd .fixed := by
          intro bKind q owner qSide
          exact noTop q (owner ▸ bAlive) (owner ▸ bKind) qSide
        have onSegment := M.mem_segmentAtoms_of_two_ovChildIn path regular top bottom
          bAlive degree noTopB rfl side intact sees distinct parentN
        have seesN := M.seesAtom_of_cAtom_top path side kind onSegment nDistinct
        obtain ⟨q, owner, qSide, same, qSees⟩ := M.exists_bottom_port_of_seesAtom_top side seesN
        exact ⟨q, owner, qSide, (M.segmentIntact_congr S same).mp intact, nDistinct.symm, qSees⟩
    exact notFocus (p1218_stageFive_focus_of_ovChildIn path highest.1 parentN)

end Boltzmann.Molecule.RawIncidence
