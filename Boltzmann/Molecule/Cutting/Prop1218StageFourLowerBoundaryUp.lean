module

public import Boltzmann.Molecule.Cutting.Prop1218PostCutComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFixedUp

/-!
# Stage 4(iii): an actual full upper-component UP branch

A genuine UD partition forces the single lower boundary to point outwards.
Its upper endpoint selects a full actual component with that same boundary;
one existing fixed-UP branch processes it while retaining its literal complement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem lowerBoundary_upper_membership_iff
    {hbond : M.BondOrientationWellFormed} {W : M.proposition1217UD}
    {A : Finset M.Atom} {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond W.state A (W.state \ A) = {e})
    (lower : hbond.childAtom e ∈ W.lower)
    {x y : M.AtomIn W.upper}
    (adjacent : M.PostCutBondAdjacent W.state x.1 y.1) :
    x.1 ∈ A ↔ y.1 ∈ A := by
  classical
  have orientedStable {p c : M.AtomIn W.upper} {f : M.Edge}
      (via : M.ParentVia f p.1 c.1) (intact : M.SegmentIntact W.state f) :
      p.1 ∈ A ↔ c.1 ∈ A := by
    let q : M.BondEdge := ⟨f, via.1⟩
    have parentEq : p.1 = hbond.parentAtom q := hbond.eq_parentAtom_of_parentVia via
    have childEq : c.1 = hbond.childAtom q := hbond.eq_childAtom_of_parentVia via
    have absent : q ∉ M.udIntactBondsBetween hbond W.state A (W.state \ A) := by
      intro member
      rw [boundary] at member
      have equal : q = e := Finset.mem_singleton.mp member
      have childUpper : hbond.childAtom e ∈ W.upper := by
        rw [← equal, ← childEq]
        exact c.2
      exact Finset.disjoint_left.mp W.disjoint_parts childUpper lower
    constructor
    · intro member
      by_contra outside
      apply absent
      apply (M.ud_mem_udIntactBondsBetween hbond W.state A (W.state \ A) q).mpr
      refine ⟨Or.inl ⟨?_, ?_⟩, intact⟩
      · rw [← parentEq]
        exact member
      · rw [← childEq]
        exact Finset.mem_sdiff.mpr
          ⟨proposition1217_upper_subset_state W c.2, outside⟩
    · intro member
      by_contra outside
      apply absent
      apply (M.ud_mem_udIntactBondsBetween hbond W.state A (W.state \ A) q).mpr
      refine ⟨Or.inr ⟨?_, ?_⟩, intact⟩
      · rw [← parentEq]
        exact Finset.mem_sdiff.mpr
          ⟨proposition1217_upper_subset_state W p.2, outside⟩
      · rw [← childEq]
        exact member
  obtain ⟨f, intact, direct | reverse⟩ := adjacent
  · exact orientedStable direct intact
  · exact (orientedStable reverse intact).symm

private theorem lowerBoundary_full_component
    (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {W : M.proposition1217UD}
    {A : Finset M.Atom} (inside : A ⊆ W.upper)
    (full : M.r106IsFullIn W.state A) {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond W.state A (W.state \ A) = {e})
    (outgoing : hbond.parentAtom e ∈ A)
    (lower : hbond.childAtom e ∈ W.lower) :
    ∃ a : M.AtomIn W.upper,
      a.1 = hbond.parentAtom e ∧
      let C := M.postCutComponentOfAtomIn W.state W.upper a
      C ⊆ A ∧ C = M.componentOfAtomIn W.upper a ∧
      M.r106IsFullIn W.state C ∧
      M.udIntactBondsBetween hbond W.state C (W.state \ C) = {e} := by
  classical
  let a : M.AtomIn W.upper := ⟨hbond.parentAtom e, inside outgoing⟩
  let C := M.postCutComponentOfAtomIn W.state W.upper a
  have stable {x y : M.AtomIn W.upper}
      (same : M.PostCutSameComponentWithin W.state W.upper x y) :
      (x.1 ∈ A ↔ y.1 ∈ A) := by
    induction same with
    | rel x y adjacent =>
        exact lowerBoundary_upper_membership_iff boundary lower adjacent
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have subsetC : C ⊆ A := by
    intro x hx
    obtain ⟨hxUpper, same⟩ :=
      (M.mem_postCutComponentOfAtomIn W.state W.upper a x).mp hx
    exact (stable same).mpr outgoing
  have fullC : M.r106IsFullIn W.state C := by
    intro x hx
    exact full x (subsetC hx)
  have component : C = M.componentOfAtomIn W.upper a :=
    p1218_postCutComponent_eq_of_postCutFull hpath htop hbottom fullC
  have closed {x y : M.Atom} (hx : x ∈ C) (hy : y ∈ W.upper)
      (adjacent : M.PostCutBondAdjacent W.state x y) : y ∈ C := by
    obtain ⟨hxUpper, same⟩ :=
      (M.mem_postCutComponentOfAtomIn W.state W.upper a x).mp hx
    exact (M.mem_postCutComponentOfAtomIn W.state W.upper a y).mpr
      ⟨hy, M.postCutSameComponentWithin_trans
        (M.postCutSameComponentWithin_rel ⟨y, hy⟩ ⟨x, hxUpper⟩
          (M.postCutBondAdjacent_symm adjacent)) same⟩
  have outsideA {x y : M.Atom} (hx : x ∈ C)
      (hy : y ∈ W.state \ C)
      (adjacent : M.PostCutBondAdjacent W.state x y) :
      y ∈ W.state \ A := by
    obtain ⟨hyState, hyC⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr
      ⟨hyState, fun hyA => hyC (closed hx (inside hyA) adjacent)⟩
  refine ⟨a, rfl, subsetC, component, fullC, ?_⟩
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨endpoints, intact⟩ :=
      (M.ud_mem_udIntactBondsBetween hbond W.state C (W.state \ C) q).mp hq
    have adjacent : M.PostCutBondAdjacent W.state
        (hbond.parentAtom q) (hbond.childAtom q) :=
      ⟨q.1, intact, Or.inl (hbond.parentVia_endpoints q)⟩
    have oldBoundary : q ∈ M.udIntactBondsBetween hbond W.state A
        (W.state \ A) := by
      apply (M.ud_mem_udIntactBondsBetween hbond W.state A (W.state \ A) q).mpr
      refine ⟨?_, intact⟩
      rcases endpoints with ⟨parentC, childOutside⟩ | ⟨parentOutside, childC⟩
      · exact Or.inl ⟨subsetC parentC, outsideA parentC childOutside adjacent⟩
      · exact Or.inr
          ⟨outsideA childC parentOutside (M.postCutBondAdjacent_symm adjacent),
            subsetC childC⟩
    rw [boundary] at oldBoundary
    exact oldBoundary
  · intro q hq
    have qe : q = e := Finset.mem_singleton.mp hq
    subst q
    have oldBoundary : e ∈ M.udIntactBondsBetween hbond W.state A
        (W.state \ A) := by
      rw [boundary]
      exact Finset.mem_singleton_self e
    have intact :=
      ((M.ud_mem_udIntactBondsBetween hbond W.state A (W.state \ A) e).mp
        oldBoundary).2
    have parentC : hbond.parentAtom e ∈ C :=
      M.mem_postCutComponentOfAtomIn_self W.state W.upper a
    have childOutside : hbond.childAtom e ∈ W.state \ C := by
      apply Finset.mem_sdiff.mpr
      refine ⟨proposition1217_lower_subset_state W lower, ?_⟩
      intro childC
      exact Finset.disjoint_left.mp W.disjoint_parts (inside (subsetC childC)) lower
    exact (M.ud_mem_udIntactBondsBetween hbond W.state C (W.state \ C) e).mpr
      ⟨Or.inl ⟨parentC, childOutside⟩, intact⟩

/-- A single lower boundary selects an actual full upper component and
determines its genuine fixed-UP operation, retaining the literal complement. -/
theorem p1218_stageFour_lower_boundary_component_up_branch
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hNoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {W : M.proposition1217UD}
    (ud : M.proposition1217IsUDMolecule hbond W)
    {A : Finset M.Atom} (inside : A ⊆ W.upper)
    (full : ∀ a ∈ A, M.degreeIn W.state a = 4)
    {e : M.BondEdge}
    (boundary : M.udIntactBondsBetween hbond W.state A (W.state \ A) = {e})
    (lowerEnd : hbond.parentAtom e ∈ W.lower ∨ hbond.childAtom e ∈ W.lower)
    {X : Type} (restriction : Set X) :
    ∃ (a : M.AtomIn W.upper) (cuts : List (Finset M.Atom))
        (outputs : M.CutMolecule),
      a.1 = hbond.parentAtom e ∧ hbond.childAtom e ∈ W.lower ∧
      let C := M.postCutComponentOfAtomIn W.state W.upper a
      C ⊆ A ∧ C = M.componentOfAtomIn W.upper a ∧
      M.r106IsFullIn W.state C ∧
      M.udIntactBondsBetween hbond W.state C (W.state \ C) = {e} ∧
      let branch : OperationTree.Branch
          (OperationTree.cut 0 (W.state \ C)
            (OperationTree.ofCuts M X cuts 1)) :=
        OperationTree.Branch.cut (OperationTree.branchOfCuts M X cuts 1)
      let initial : OperationTree.State M X :=
        ⟨CutMolecule.optional (CutComponent.remainderOf M W.state), restriction⟩
      branch.Legal initial ∧
      branch.run initial =
        ⟨[(CutComponent.remainderOf M W.state).piece (W.state \ C)] ++
          outputs, restriction⟩ ∧
      (∀ D ∈ outputs, D.IsElementary) := by
  classical
  have edgeMember : e ∈ M.udIntactBondsBetween hbond W.state A (W.state \ A) := by
    rw [boundary]
    exact Finset.mem_singleton_self e
  have direction : hbond.parentAtom e ∈ A ∧ hbond.childAtom e ∈ W.lower := by
    rcases ((M.ud_mem_udIntactBondsBetween hbond W.state A (W.state \ A) e).mp
      edgeMember).1 with direct | reverse
    · refine ⟨direct.1, ?_⟩
      rcases lowerEnd with parentLower | childLower
      · exact False.elim
          (Finset.disjoint_left.mp W.disjoint_parts (inside direct.1) parentLower)
      · exact childLower
    · have parentLower : hbond.parentAtom e ∈ W.lower := by
        rcases lowerEnd with parentLower | childLower
        · exact parentLower
        · exact False.elim
            (Finset.disjoint_left.mp W.disjoint_parts (inside reverse.2) childLower)
      exact False.elim
        (ud.2.2.2.2 _ parentLower _ (inside reverse.2)
          ⟨e.1, hbond.parentVia_endpoints e⟩)
  obtain ⟨a, anchor, subset, ambient, fullComponent, componentBoundary⟩ :=
    lowerBoundary_full_component hpath htop hbottom inside full boundary
      direction.1 direction.2
  let C := M.postCutComponentOfAtomIn W.state W.upper a
  have outgoing : hbond.parentAtom e ∈ C := by
    rw [← anchor]
    exact M.mem_postCutComponentOfAtomIn_self W.state W.upper a
  obtain ⟨steps, fin, trace, terminal, legal, run, elementary⟩ :=
    p1218_stageFour_fixed_upper_up_branch hpath hacyclic hreg htop hbottom hNoTwo
      (W := W) (A := C) (M.postCutComponentOfAtomIn_subset W.state W.upper a)
      fullComponent componentBoundary outgoing restriction
  exact ⟨a, M.upRunCuts steps, M.upRunPieces steps, anchor, direction.2,
    subset, ambient, fullComponent, componentBoundary, legal, run, elementary⟩

end Boltzmann.Molecule.RawIncidence
