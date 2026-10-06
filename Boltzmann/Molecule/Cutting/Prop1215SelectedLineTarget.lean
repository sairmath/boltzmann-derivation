module

public import Boltzmann.Molecule.Cutting.Prop1213SelectedLineCapture

/-!
# The original selected-line physical separation and partner target

A nonempty S3 line meets the selected closed lower band and avoids every
earlier thin index in the physical upper layer. Therefore the selected
lower layer is physically below that upper layer. Any original crossing
line outside S1 meets one of the upper physical layer's thin indices at
or below the selected upper index, hence meets the original upper-or-middle
target. These facts locate the partner line used in the density argument.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} {R : data.Refinement}
  {hbond : M.BondOrientationWellFormed} {gamma : ℕ} {K : LayerSelectionConstants}

/-- A line in original S3 forces its selected lower layer to be physically
below Definition 12.12's upper physical layer, by selected-line avoidance. -/
theorem q1215_S3_lower_physical_lt
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (p : M.Line) (selected : p ∈ c1215S3 sel lower) : lower.layer.val < sel.layerOne.val := by
  have selectedS2 := c1215S3_subset_S2 sel lower selected
  have pSelected := c1215S2_subset_lineSet sel lower selectedS2
  have meets : M.LineIntersectsAtomSet (R.atomsThinIcc lower sel.zetaZero) p := by
    have candidate := ((c1215mem_connectedSet sel lower p).mp ((c1215mem_S2 sel lower p).mp selectedS2).1).2
    rcases candidate with ⟨a, aLine, _⟩ | ⟨_, _, _, a, _, aB, _, aLine, _, _⟩
    · exact ⟨a.val, a.property, aLine⟩
    · exact ⟨a, aB, aLine⟩
  obtain ⟨a, aBand, aLine⟩ := meets
  have info := (R.mem_atomsThinIcc lower sel.zetaZero a).mp aBand
  have thinLt := ThinLayer.lt_of_le_of_lt info.2.2 sel.zetaZero_lt
  have atomBelow : (data.atomLayer a).val < sel.layerOne.val := by
    have alternatives : (data.atomLayer a).val < sel.layerOne.val ∨
        (data.atomLayer a).val = sel.layerOne.val ∧ R.index a < sel.thinIndex := thinLt
    by_contra absent
    have layerEq : data.atomLayer a = sel.layerOne := Subtype.ext (by omega)
    have indexLt : R.index a < sel.thinIndex := by omega
    have atThin : a ∈ R.atomsAtThin (ThinLayer.mk sel.layerOne (R.index a)) := by
      apply (R.mem_atomsAtThin _ a).mpr
      refine ⟨info.1, ?_⟩
      change ThinLayer.mk (data.atomLayer a) (R.index a) = _
      rw [layerEq]
    have avoided : ∀ k < sel.thinIndex,
        ¬ M.LineIntersectsAtomSet (R.atomsAtThin (ThinLayer.mk sel.layerOne k)) p :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp pSelected).1).2
    exact avoided (R.index a) indexLt ⟨a, atThin, aLine⟩
  have lowerLE := info.2.1
  change lower.layer.val < (data.atomLayer a).val ∨
    lower.layer.val = (data.atomLayer a).val ∧ lower.index ≤ R.index a at lowerLE
  omega

/-- An original crossing line excluded from S1 meets the upper-or-middle
target whenever the selected lower layer is physically below the upper. -/
theorem q1215_not_S1_meets_upper_middle
    (sel : Definition1212Upper data hbond R gamma K) (lower : ThinLayer data.bounds)
    (below : lower.layer.val < sel.layerOne.val)
    (q : M.Line) (crossing : q ∈ data.linesCrossingAt sel.layerBelow) (outside : q ∉ c1215S1 sel) :
    M.LineIntersectsAtomSet (R.atomsAtThin sel.zetaU ∪ R.atomsThinIoo lower sel.zetaU) q := by
  have notAvoided : ¬ ∀ k < sel.thinIndex + 1,
      ¬ M.LineIntersectsAtomSet (R.atomsAtThin (ThinLayer.mk sel.layerOne k)) q := by
    intro avoids
    exact outside (Finset.mem_filter.mpr ⟨crossing, avoids⟩)
  push Not at notAvoided
  obtain ⟨k, bounded, a, atThin, onLine⟩ := notAvoided
  refine ⟨a, ?_, onLine⟩
  by_cases equal : k = sel.thinIndex
  · subst k
    exact Finset.mem_union_left _ atThin
  · have info := (R.mem_atomsAtThin (ThinLayer.mk sel.layerOne k) a).mp atThin
    apply Finset.mem_union_right
    apply (R.mem_atomsThinIoo lower sel.zetaU a).mpr
    refine ⟨info.1, ?_, ?_⟩
    · rw [info.2]
      exact Or.inl below
    · rw [info.2]
      exact Or.inr ⟨rfl, by change k < sel.thinIndex; omega⟩

end Boltzmann.Molecule.RawIncidence
