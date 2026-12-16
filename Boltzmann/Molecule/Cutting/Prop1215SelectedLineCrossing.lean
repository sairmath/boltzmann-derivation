module

public import Boltzmann.Molecule.Cutting.Prop1215ActualSelectedLines

/-!
# The original same-line lower-to-upper crossing bond

If an original particle line meets the lower and upper thin layers but
misses the strict middle, its certified traversal has a step directly
between the two layers. The step is an original bond on that same line,
with its original child and parent endpoints. The empty actual deletion
view and original thin order prevent a missing intermediate atom.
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

private theorem crossing_in_traversal
    (hbond : M.BondOrientationWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.bounds) (loHi : lower.Lt upper) (p : M.Line)
    (misses : ¬ M.LineIntersectsAtomSet (R.atomsThinIoo lower upper) p) :
    ∀ {incoming top : M.Edge} {start : M.Atom} (walk : M.LineTraversal incoming start top),
      M.lineOfEdge incoming = p → R.thinLayer start = lower →
      ∀ u ∈ walk.atoms, R.thinLayer u = upper → vacLineCrossesToUp M hbond R lower upper p := by
  intro incoming top start walk
  induction walk with
  | @finish incoming top start serial =>
      intro _ startLayer u member upperLayer
      have equal : u = start := List.mem_singleton.mp member
      have bad : lower = upper := startLayer.symm.trans (equal ▸ upperLayer)
      exact False.elim (ThinLayer.lt_irrefl upper (bad ▸ loHi))
  | @step incoming bond top child parent serial via rest ih =>
      intro owner childLayer u member upperLayer
      rcases List.mem_cons.mp member with same | inRest
      · have bad : lower = upper := childLayer.symm.trans (same ▸ upperLayer)
        exact False.elim (ThinLayer.lt_irrefl upper (bad ▸ loHi))
      have bondLine : M.lineOfEdge bond = p := serial.2.2.symm.trans owner
      have lowLE := ordered parent child ⟨bond, via⟩
      rw [childLayer] at lowLE
      have highLE := ancestor_order R ordered (rest.isAncestor_start_of_mem_atoms inRest)
      rw [upperLayer] at highLE
      by_cases atLow : R.thinLayer parent = lower
      · exact ih bondLine atLow u inRest upperLayer
      have atHigh : R.thinLayer parent = upper := by
        by_contra notHigh
        have strictLow : lower.Lt (R.thinLayer parent) := by
          simp only [ThinLayer.ext_iff'] at atLow
          simp only [ThinLayer.Le] at lowLE
          simp only [ThinLayer.Lt]
          omega
        have strictHigh : (R.thinLayer parent).Lt upper := by
          simp only [ThinLayer.ext_iff'] at notHigh
          simp only [ThinLayer.Le] at highLE
          simp only [ThinLayer.Lt]
          omega
        have parentLine := (M.parentVia_atomsOnLine via).1
        rw [bondLine] at parentLine
        exact misses ⟨parent, (R.mem_atomsThinIoo lower upper parent).mpr
          ⟨by simp [empty], strictLow, strictHigh⟩, parentLine⟩
      let e : M.BondEdge := ⟨bond, via.1⟩
      refine ⟨e, bondLine, ?_, ?_⟩
      · rw [← hbond.eq_childAtom_of_parentVia via]
        exact (R.mem_atomsAtThin lower child).mpr ⟨by simp [empty], childLayer⟩
      · rw [← hbond.eq_parentAtom_of_parentVia via]
        exact (R.mem_atomsAtThin upper parent).mpr ⟨by simp [empty], atHigh⟩

/-- The no-middle alternative has an original crossing bond on the same
selected particle line, derived from the original certified traversal. -/
theorem q1215_actual_line_crosses_from_lower_to_upper
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed)
    (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.bounds) (loHi : lower.Lt upper) (p : M.Line)
    (lowerMeet : M.LineIntersectsAtomSet (R.atomsAtThin lower) p)
    (upperMeet : M.LineIntersectsAtomSet (R.atomsAtThin upper) p)
    (misses : ¬ M.LineIntersectsAtomSet (R.atomsThinIoo lower upper) p) :
    vacLineCrossesToUp M hbond R lower upper p := by
  obtain ⟨a, aLower, aLine⟩ := lowerMeet
  obtain ⟨u, uUpper, uLine⟩ := upperMeet
  have aLayer := ((R.mem_atomsAtThin lower a).mp aLower).2
  have uLayer := ((R.mem_atomsAtThin upper u).mp uUpper).2
  obtain ⟨incoming, top, start, walk, owner, covers⟩ := M.r105_exists_lineTraversal path aLine
  rcases LineTraversal.r105Split walk owner (covers a aLine) (covers u uLine) with
    ⟨inc, sub, incLine, uMember⟩ | ⟨inc, sub, _, aMember⟩
  · exact crossing_in_traversal R hbond empty ordered lower upper loHi p misses sub incLine aLayer u uMember uLayer
  · have le := ancestor_order R ordered (sub.isAncestor_start_of_mem_atoms aMember)
    rw [aLayer, uLayer] at le
    exact False.elim (ThinLayer.lt_irrefl lower (ThinLayer.lt_of_lt_of_le loHi le))

end Boltzmann.Molecule.RawIncidence
