module

public import Boltzmann.Molecule.Cutting.Prop1215SelectedLineCrossing

/-!
# A particle line exits its original lower component through its own bond

Follow the certified original particle-line traversal from an atom in a
lower-thin component to a higher atom in the same closed band. Every step
remaining in the lower layer remains in that same original component.
The first step leaving it is an original bond on the given line, with
child in that component and parent in the upper-or-middle target.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} (R : data.Refinement)

private theorem ancestor_order
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {a b : M.Atom} (chain : M.IsAncestor a b) : (R.thinLayer b).Le (R.thinLayer a) := by
  induction chain with
  | refl => exact ThinLayer.le_refl _
  | tail _ step ih => exact ThinLayer.le_trans (ordered _ _ step) ih

private theorem target_order
    (lower upper : ThinLayer data.bounds) (loHi : lower.Lt upper)
    {a : M.Atom} (member : a ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) :
    lower.Lt (R.thinLayer a) ∧ (R.thinLayer a).Le upper := by
  rcases Finset.mem_union.mp member with atUpper | middle
  · rw [((R.mem_atomsAtThin upper a).mp atUpper).2]
    exact ⟨loHi, ThinLayer.le_refl _⟩
  · have info := (R.mem_atomsThinIoo lower upper a).mp middle
    exact ⟨info.2.1, ThinLayer.le_of_lt info.2.2⟩

private theorem exit_in_traversal
    (hbond : M.BondOrientationWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.bounds) (loHi : lower.Lt upper) (p : M.Line)
    (c : M.BondComponent (R.atomsAtThin lower)) :
    ∀ {incoming top : M.Edge} {start : M.Atom} (walk : M.LineTraversal incoming start top),
      M.lineOfEdge incoming = p → start ∈ M.componentOfClass (R.atomsAtThin lower) c →
      ∀ u ∈ walk.atoms, u ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper →
        ∃ e : M.BondEdge, M.lineOfEdge e.val = p ∧
          hbond.childAtom e ∈ M.componentOfClass (R.atomsAtThin lower) c ∧
          hbond.parentAtom e ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper := by
  intro incoming top start walk
  induction walk with
  | @finish incoming top start serial =>
      intro _ startComp u member uTarget
      have same : u = start := List.mem_singleton.mp member
      have startLayer := ((R.mem_atomsAtThin lower start).mp (M.componentOfClass_subset _ c startComp)).2
      have strict := (target_order R lower upper loHi uTarget).1
      rw [same, startLayer] at strict
      exact False.elim (ThinLayer.lt_irrefl lower strict)
  | @step incoming bond top child parent serial via rest ih =>
      intro owner childComp u member uTarget
      have childLayer := ((R.mem_atomsAtThin lower child).mp (M.componentOfClass_subset _ c childComp)).2
      have target := target_order R lower upper loHi uTarget
      rcases List.mem_cons.mp member with same | inRest
      · have strict := target.1
        rw [same, childLayer] at strict
        exact False.elim (ThinLayer.lt_irrefl lower strict)
      have bondLine : M.lineOfEdge bond = p := serial.2.2.symm.trans owner
      have lowLE := ordered parent child ⟨bond, via⟩
      rw [childLayer] at lowLE
      have highLE := ThinLayer.le_trans
        (ancestor_order R ordered (rest.isAncestor_start_of_mem_atoms inRest)) target.2
      by_cases atLow : R.thinLayer parent = lower
      · have parentLower := (R.mem_atomsAtThin lower parent).mpr ⟨by simp [empty], atLow⟩
        obtain ⟨childLower, childClass⟩ := (M.mem_componentOfClass _ c child).mp childComp
        have parentComp := (M.mem_componentOfClass _ c parent).mpr ⟨parentLower,
          ((M.bondComponentMk_eq_iff _ ⟨parent, parentLower⟩ ⟨child, childLower⟩).mpr
            (Relation.EqvGen.rel _ _ (Or.inl ⟨bond, via⟩))).trans childClass⟩
        exact ih bondLine parentComp u inRest uTarget
      have strictLow : lower.Lt (R.thinLayer parent) := by
        simp only [ThinLayer.ext_iff'] at atLow
        simp only [ThinLayer.Le] at lowLE
        simp only [ThinLayer.Lt]
        omega
      have parentTarget : parent ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper := by
        by_cases atHigh : R.thinLayer parent = upper
        · exact Finset.mem_union_left _ ((R.mem_atomsAtThin upper parent).mpr ⟨by simp [empty], atHigh⟩)
        · have strictHigh : (R.thinLayer parent).Lt upper := by
            simp only [ThinLayer.ext_iff'] at atHigh
            simp only [ThinLayer.Le] at highLE
            simp only [ThinLayer.Lt]
            omega
          exact Finset.mem_union_right _ ((R.mem_atomsThinIoo lower upper parent).mpr
            ⟨by simp [empty], strictLow, strictHigh⟩)
      let e : M.BondEdge := ⟨bond, via.1⟩
      exact ⟨e, bondLine, (hbond.eq_childAtom_of_parentVia via) ▸ childComp,
        (hbond.eq_parentAtom_of_parentVia via) ▸ parentTarget⟩

/-- Any original line meeting a lower component and the upper-or-middle
target has its own original exit bond from that very lower component. -/
theorem q1215_actual_lower_component_line_exit
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.bounds) (loHi : lower.Lt upper)
    (c : M.BondComponent (R.atomsAtThin lower)) (p : M.Line)
    (meetsLower : M.LineIntersectsAtomSet (M.componentOfClass (R.atomsAtThin lower) c) p)
    (meetsTarget : M.LineIntersectsAtomSet (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) p) :
    ∃ e : M.BondEdge, M.lineOfEdge e.val = p ∧
      hbond.childAtom e ∈ M.componentOfClass (R.atomsAtThin lower) c ∧
      hbond.parentAtom e ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper := by
  obtain ⟨a, aComp, aLine⟩ := meetsLower
  obtain ⟨u, uTarget, uLine⟩ := meetsTarget
  obtain ⟨incoming, top, start, walk, owner, covers⟩ := M.r105_exists_lineTraversal path aLine
  rcases LineTraversal.r105Split walk owner (covers a aLine) (covers u uLine) with
    ⟨inc, sub, incLine, uMember⟩ | ⟨inc, sub, _, aMember⟩
  · exact exit_in_traversal R hbond empty ordered lower upper loHi p c sub incLine aComp u uMember uTarget
  · have le := ancestor_order R ordered (sub.isAncestor_start_of_mem_atoms aMember)
    rw [((R.mem_atomsAtThin lower a).mp (M.componentOfClass_subset _ c aComp)).2] at le
    exact False.elim (ThinLayer.lt_irrefl lower (ThinLayer.lt_of_lt_of_le (target_order R lower upper loHi uTarget).1 le))

end Boltzmann.Molecule.RawIncidence
