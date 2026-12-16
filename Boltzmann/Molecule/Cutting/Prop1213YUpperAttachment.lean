module

public import Boltzmann.Molecule.Cutting.Prop1213YComponents
public import Boltzmann.Molecule.Cutting.Prop1213ActualThinLineConvex

/-!
# Actual selected Y components are attached to the upper thin layer

A selected Y component contains an atom on its selected particle line,
and that line meets the upper thin layer. The certified original line
joins the two atoms inside the actual half-open band. Since Y consists of
whole middle components, leaving its component in that band must cross a
bond into the upper thin layer. No attachment certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M}

private theorem half_open_eq (R : data.Refinement)
    (lower : Option (ThinLayer data.bounds)) (upper : ThinLayer data.bounds)
    (loHi : ∀ z, lower = some z → z.Lt upper) :
    layerSelectionHalfOpenBelow R lower upper =
      layerSelectionMiddle R lower upper ∪ R.atomsAtThin upper := by
  cases lower with
  | none =>
      ext a
      simp only [layerSelectionHalfOpenBelow, layerSelectionAtomsThinIic, layerSelectionMiddle,
        Finset.mem_union, Finset.mem_filter, R.mem_survivors, R.mem_atomsThinIio,
        R.mem_atomsAtThin, ThinLayer.ext_iff', ThinLayer.Le, ThinLayer.Lt]
      by_cases alive : a ∈ R.deleted <;> simp only [alive, not_true_eq_false, not_false_eq_true, false_and, true_and, false_or]
      omega
  | some lower =>
      have lt := loHi lower rfl
      ext a
      simp only [layerSelectionHalfOpenBelow, layerSelectionAtomsThinIoc, layerSelectionMiddle,
        Finset.mem_union, Finset.mem_filter, R.mem_survivors, R.mem_atomsThinIoo,
        R.mem_atomsAtThin, ThinLayer.ext_iff', ThinLayer.Le, ThinLayer.Lt]
      simp only [ThinLayer.Lt] at lt
      by_cases alive : a ∈ R.deleted <;> simp only [alive, not_true_eq_false, not_false_eq_true, false_and, true_and, false_or]
      omega

private theorem middle_lt_upper (R : data.Refinement)
    (lower : Option (ThinLayer data.bounds)) (upper : ThinLayer data.bounds)
    {a : M.Atom} (member : a ∈ layerSelectionMiddle R lower upper) :
    (R.thinLayer a).Lt upper := by
  cases lower with
  | none => exact ((R.mem_atomsThinIio upper a).mp member).2
  | some lower => exact ((R.mem_atomsThinIoo lower upper a).mp member).2.2

/-- Each actual Y component has an original bond to the upper thin layer
as soon as its selected particle line meets that layer. The line path,
empty further-deletion set and original thin order supply the path. -/
theorem q1213_actual_Y_upper_attachment
    (R : data.Refinement) (path : M.LinePathWellFormed)
    (hbond : M.BondOrientationWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (crossingSet lineSet : Finset M.Line)
    (lower : Option (ThinLayer data.bounds)) (upper : ThinLayer data.bounds)
    (loHi : ∀ z, lower = some z → z.Lt upper)
    (meetsUpper : ∀ p ∈ lineSet, M.LineIntersectsAtomSet (R.atomsAtThin upper) p)
    (anchor : M.AtomIn (proposition1213Y R hbond crossingSet lineSet lower upper)) :
    (M.udBondsBetween hbond
      (M.componentOfAtomIn (proposition1213Y R hbond crossingSet lineSet lower upper) anchor)
      (R.atomsAtThin upper)).Nonempty := by
  let Y := proposition1213Y R hbond crossingSet lineSet lower upper
  let middle := layerSelectionMiddle R lower upper
  let halfOpen := layerSelectionHalfOpenBelow R lower upper
  obtain ⟨c, selected, componentEq⟩ :=
    q1213_actual_Y_component_selected R hbond crossingSet lineSet lower upper anchor
  have componentReader : M.componentOfAtomIn Y anchor = M.connectedComponentAtomsAt Y anchor := by
    ext a
    rw [M.mem_componentOfAtomIn, M.mem_connectedComponentAtomsAt]
    constructor <;> rintro ⟨alive, connected⟩ <;> exact ⟨alive, Relation.EqvGen.symm _ _ connected⟩
  rw [componentReader, componentEq]
  let K := M.componentOfClass middle c
  obtain ⟨p, pSelected, onlyLine⟩ := selected.1
  have pCross : p ∈ crossingSet.filter (fun q => M.LineIntersectsAtomSet K q) := by
    rw [onlyLine]
    exact Finset.mem_singleton_self p
  obtain ⟨a, aK, aLine⟩ := (Finset.mem_filter.mp pCross).2
  obtain ⟨u, uUpper, uLine⟩ := meetsUpper p pSelected
  have partition : halfOpen = middle ∪ R.atomsAtThin upper := half_open_eq R lower upper loHi
  have aHalf : a ∈ halfOpen := by
    rw [partition]
    exact Finset.mem_union_left _ (M.componentOfClass_subset middle c aK)
  have uHalf : u ∈ halfOpen := by
    rw [partition]
    exact Finset.mem_union_right _ uUpper
  have joined := M.r105Remark105i path
    (q1213_actual_half_open_line_convex R path empty ordered lower upper) p ⟨a, aHalf⟩ ⟨u, uHalf⟩ aLine uLine
  by_contra absent
  have closed : ∀ x ∈ K, ∀ y ∈ halfOpen, M.BondAdjacent x y → y ∈ K := by
    intro x xK y yHalf adjacent
    rw [partition] at yHalf
    rcases Finset.mem_union.mp yHalf with yMiddle | yUpper
    · obtain ⟨xMiddle, xClass⟩ := (M.mem_componentOfClass middle c x).mp xK
      exact (M.mem_componentOfClass middle c y).mpr ⟨yMiddle,
        ((M.bondComponentMk_eq_iff middle ⟨y, yMiddle⟩ ⟨x, xMiddle⟩).mpr
          (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm adjacent))).trans xClass⟩
    · exfalso
      apply absent
      rcases adjacent with ⟨e, via⟩ | ⟨e, via⟩
      · let bond : M.BondEdge := ⟨e, via.1⟩
        refine ⟨bond, (M.ud_mem_udBondsBetween hbond K _ bond).mpr (Or.inl ?_)⟩
        exact ⟨(hbond.eq_parentAtom_of_parentVia via) ▸ xK,
          (hbond.eq_childAtom_of_parentVia via) ▸ yUpper⟩
      · let bond : M.BondEdge := ⟨e, via.1⟩
        refine ⟨bond, (M.ud_mem_udBondsBetween hbond K _ bond).mpr (Or.inr ?_)⟩
        exact ⟨(hbond.eq_parentAtom_of_parentVia via) ▸ yUpper,
          (hbond.eq_childAtom_of_parentVia via) ▸ xK⟩
  have uK := (M.opt1_mem_of_sameBondComponent closed joined).mp aK
  have lt := middle_lt_upper R lower upper (M.componentOfClass_subset middle c uK)
  rw [((R.mem_atomsAtThin upper u).mp uUpper).2] at lt
  exact ThinLayer.lt_irrefl upper lt

end Boltzmann.Molecule.RawIncidence
