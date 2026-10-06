module

public import Boltzmann.Molecule.Cutting.Remark105

/-!
# Line convexity in the actual thin molecule

The actual thin molecule has already carried out the O deletions, so its
refinement view has no further deleted atoms. Original parent-bond thin
order and the certified original particle-line traversal therefore prove
line convexity of its thin intervals directly. No survivor convexity or
all-layer forest certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence} {data : LayerData M} (R : data.Refinement)

private theorem chain_order
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {P : M.Atom → Prop} {a b : M.Atom}
    (chain : Relation.ReflTransGen (fun a b => M.Parent a b ∧ P a ∧ P b) a b) :
    (R.thinLayer b).Le (R.thinLayer a) := by
  induction chain with
  | refl => exact ThinLayer.le_refl _
  | tail _ step ih => exact ThinLayer.le_trans (ordered _ _ step.1) ih

/-- Any order-convex thin-layer predicate gives a line-convex set in the
actual molecule with no further deletions. -/
theorem q1213_actual_thin_line_convex
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (A : Finset M.Atom) (P : ThinLayer data.bounds → Prop)
    (member : ∀ a, a ∈ A ↔ a ∉ R.deleted ∧ P (R.thinLayer a))
    (convex : ∀ z x u, P z → P u → z.Le x → x.Le u → P x) :
    M.r105LineConvex A := by
  intro line n m u nA uA between
  obtain ⟨en, em, eu, enLine, bottomN, bottomM, bottomU, nm, mu⟩ := between
  have emLine : M.lineOfEdge em = line :=
    (M.lineOfEdge_eq_of_edgePrecedes nm).symm.trans enLine
  have lower := chain_order R ordered
    (M.r105ParentChain_of_edgePrecedes path bottomN bottomM enLine nm)
  have upper := chain_order R ordered
    (M.r105ParentChain_of_edgePrecedes path bottomM bottomU emLine mu)
  exact (member m).mpr ⟨by simp [empty],
    convex _ _ _ ((member n).mp nA).2 ((member u).mp uA).2 lower upper⟩

/-- The actual half-open band used to join a selected Y line to the upper
thin layer is line convex, including the absent-lower-layer case. -/
theorem q1213_actual_half_open_line_convex
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower : Option (ThinLayer data.bounds)) (upper : ThinLayer data.bounds) :
    M.r105LineConvex (layerSelectionHalfOpenBelow R lower upper) := by
  cases lower with
  | none =>
      apply q1213_actual_thin_line_convex R path empty ordered _ (fun z => z.Le upper)
      · intro a
        simp only [layerSelectionHalfOpenBelow, layerSelectionAtomsThinIic,
          Finset.mem_filter, R.mem_survivors]
      · intro z x u _ uUpper _ xu
        exact ThinLayer.le_trans xu uUpper
  | some lower =>
      apply q1213_actual_thin_line_convex R path empty ordered _ (fun z => lower.Lt z ∧ z.Le upper)
      · intro a
        simp only [layerSelectionHalfOpenBelow, layerSelectionAtomsThinIoc,
          Finset.mem_filter, R.mem_survivors]
      · intro z x u zLower uUpper zx xu
        exact ⟨ThinLayer.lt_of_lt_of_le zLower.1 zx, ThinLayer.le_trans xu uUpper.2⟩

/-- The actual middle band of Definition 12.13 is line convex directly
from the original parent thin order. -/
theorem q1213_actual_middle_line_convex
    (path : M.LinePathWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower : Option (ThinLayer data.bounds)) (upper : ThinLayer data.bounds) :
    M.r105LineConvex (layerSelectionMiddle R lower upper) := by
  cases lower with
  | none =>
      apply q1213_actual_thin_line_convex R path empty ordered _ (fun z => z.Lt upper)
      · intro a
        exact R.mem_atomsThinIio upper a
      · intro z x u _ uUpper _ xu
        exact ThinLayer.lt_of_le_of_lt xu uUpper
  | some lower =>
      apply q1213_actual_thin_line_convex R path empty ordered _ (fun z => lower.Lt z ∧ z.Lt upper)
      · intro a
        exact R.mem_atomsThinIoo lower upper a
      · intro z x u zLower uUpper zx xu
        exact ⟨ThinLayer.lt_of_lt_of_le zLower.1 zx, ThinLayer.lt_of_le_of_lt xu uUpper.2⟩

end Boltzmann.Molecule.RawIncidence
