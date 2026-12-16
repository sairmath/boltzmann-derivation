module

public import Boltzmann.Molecule.Cutting.Prop1215LowerComponentLineExit

/-!
# A one-boundary lower component has only its boundary line above

An original particle line that meets a lower component and the
upper-or-middle target supplies its own original exit bond. When the
component has at most one boundary bond, that bond must be the specified
boundary bond, so the particle line is its original owner. This is the
source exclusion needed for lower components outside the G predicate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} (R : data.Refinement)

/-- For an original lower component with at most one boundary bond, every
line meeting both that component and the upper-or-middle target is the
original line of the specified boundary bond. -/
theorem q1215_one_boundary_lower_component_line_owner
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.bounds) (loHi : lower.Lt upper)
    (c : M.BondComponent (R.atomsAtThin lower)) (e : M.BondEdge)
    (boundary : e ∈ M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper))
    (one : (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)).card ≤ 1)
    (p : M.Line)
    (meetsLower : M.LineIntersectsAtomSet (M.componentOfClass (R.atomsAtThin lower) c) p)
    (meetsTarget : M.LineIntersectsAtomSet (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) p) :
    M.lineOfEdge e.val = p := by
  obtain ⟨exit, line, child, parent⟩ := q1215_actual_lower_component_line_exit R path hbond empty ordered
    lower upper loHi c p meetsLower meetsTarget
  have exitBoundary := (M.ud_mem_udBondsBetween hbond _ _ exit).mpr (Or.inr ⟨parent, child⟩)
  have equal : e = exit := Finset.card_le_one.mp one e boundary exit exitBoundary
  exact (congrArg (fun b : M.BondEdge => M.lineOfEdge b.val) equal).trans line

/-- Once a lower component has a bond to upper-thin union Y but fails
the two-boundary-bond test of G, that very bond is its entire boundary to
the original upper-or-middle target. -/
theorem q1215_noncounted_lower_boundary_singleton
    (hbond : M.BondOrientationWellFormed) (lower upper : ThinLayer data.bounds)
    (Y : Finset M.Atom) (inside : Y ⊆ R.atomsThinIoo lower upper)
    (c : M.BondComponent (R.atomsAtThin lower)) (e : M.BondEdge)
    (parent : hbond.parentAtom e ∈ R.atomsAtThin upper ∪ Y)
    (child : hbond.childAtom e ∈ M.componentOfClass (R.atomsAtThin lower) c)
    (notCounted : ¬ 2 ≤ (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)).card) :
    M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) = {e} := by
  have target : hbond.parentAtom e ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper := by
    rcases Finset.mem_union.mp parent with atUpper | y
    · exact Finset.mem_union_left _ atUpper
    · exact Finset.mem_union_right _ (inside y)
  have member := (M.ud_mem_udBondsBetween hbond _ _ e).mpr (Or.inr ⟨target, child⟩)
  have one : (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
      (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)).card ≤ 1 := by omega
  apply Finset.eq_singleton_iff_unique_mem.mpr
  exact ⟨member, fun b bMember => Finset.card_le_one.mp one b bMember e member⟩

end Boltzmann.Molecule.RawIncidence
