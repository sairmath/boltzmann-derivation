module

public import Boltzmann.Estimates.Prop1213ActualAscentContext

/-!
# The PL ascent on the same actual O-deletion target

The literal counting partition constructs an ordinary ascContext, so the
existing recursion proves the ascent. Its exceptional inventory is bounded
by the disjoint actual root defects and actual positive-fiber counts, with
the original coefficient (2 Gamma + 4) R. No target Clause (1b) is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

private theorem sum_layers_le (data : MoleculeData) (lo hi : AtomLayer data.layers.bounds)
    (f : AtomLayer data.layers.bounds → ℕ) :
    (∑ k ∈ Finset.Icc lo.val hi.val, f (ascLayerOf data.layers lo k)) ≤ ∑ layer, f layer := by
  classical
  have injective : ∀ first ∈ Finset.Icc lo.val hi.val, ∀ second ∈ Finset.Icc lo.val hi.val,
      ascLayerOf data.layers lo first = ascLayerOf data.layers lo second → first = second := by
    intro first firstIn second secondIn equal
    have firstBounds := Finset.mem_Icc.mp firstIn
    have secondBounds := Finset.mem_Icc.mp secondIn
    have firstValue := ascLayerOf_val lo (ascMemIcc lo hi firstBounds.1 firstBounds.2)
    have secondValue := ascLayerOf_val lo (ascMemIcc lo hi secondBounds.1 secondBounds.2)
    rw [← firstValue, ← secondValue, equal]
  rw [← Finset.sum_image injective]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The exact ascContext built from the SAME target and region consumes
at most the printed (2 Gamma + 4) R exceptional budget. -/
theorem q1213_actual_ascent_charge_bound
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (ground : Finset N.data.incidence.Atom) (lo hi : AtomLayer N.data.layers.bounds) (cut : ℕ)
    (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo hi cut) :
    let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut cap region
    (∑ k ∈ Finset.Icc C.lo C.hi,
      ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤
      (2 * parameters.recollisionCap + 4) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  classical
  let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut cap region
  let first := fun layer : AtomLayer N.data.layers.bounds => max (pabFloorIndex lo.val cut layer.val) 1
  let inventory := fun layer : AtomLayer N.data.layers.bounds =>
    (N.data.incidence.tr129ClauseSevenExceptions R parameters.recollisionCap layer).card +
      2 * (N.data.incidence.bondComponentNumber
        ((Finset.Icc (first layer) (parameters.recollisionCap + 1)).biUnion
          fun index => R.atomsAtThin ⟨layer, index⟩) + q1213ZeroRootDefect N.data R layer)
  have charged : ∀ k, N.data.incidence.bondComponentNumber (C.posThin k) ≤
      N.data.incidence.bondComponentNumber
        ((Finset.Icc (max (pabFloorIndex lo.val cut k) 1) (parameters.recollisionCap + 1)).biUnion
          fun index => R.atomsAtThin ⟨ascLayerOf N.data.layers lo k, index⟩) +
        q1213ZeroRootDefect N.data R (ascLayerOf N.data.layers lo k) := by
    intro k
    have defect : N.data.incidence.bondComponentNumber
        (if pabFloorIndex lo.val cut k = 0 then
          q1213UnrootedZeroAtoms N.data R (ascLayerOf N.data.layers lo k) else ∅) ≤
        q1213ZeroRootDefect N.data R (ascLayerOf N.data.layers lo k) := by
      split_ifs
      · exact q1213_unrooted_zero_count_le N.data R _
      · rw [N.data.incidence.b1213BondComponentNumber_empty]
        exact Nat.zero_le _
    exact (N.data.incidence.forestUnion_componentNumber_le_add _ _).trans (Nat.add_le_add_left defect _)
  have pointwise : ∀ k ∈ Finset.Icc lo.val hi.val,
      (C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k) ≤
        inventory (ascLayerOf N.data.layers lo k) := by
    intro k inRange
    have bounds := Finset.mem_Icc.mp inRange
    have value := ascLayerOf_val lo (ascMemIcc lo hi bounds.1 bounds.2)
    dsimp only [inventory, first]
    rw [value]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (charged k)) _
  change (∑ k ∈ Finset.Icc lo.val hi.val,
    ((C.lineExc k).card + 2 * N.data.incidence.bondComponentNumber (C.posThin k))) ≤ _
  exact (Finset.sum_le_sum pointwise).trans ((sum_layers_le N.data lo hi inventory).trans
    (q1213_actual_selected_ascent_inventory_bound M N member trace chosen budget R empty cap closed positive
      first (fun _ => le_max_right _ _)))

/-- The original PL conclusion follows from actual source laws and counted
region geometry, with no assumed ascent output or target root clause. -/
theorem q1213_actual_selected_PL_ascent
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (ground extra : Finset N.data.incidence.Atom) (lo hi : AtomLayer N.data.layers.bounds) (cut : ℕ)
    (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo hi cut) :
    N.data.incidence.b1213PLAscent ground (N.data.layers.linesCrossingAt hi) extra
      ((2 * parameters.recollisionCap + 4) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation) := by
  let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut cap region
  have charge := q1213_actual_ascent_charge_bound M N member trace chosen budget R empty cap closed positive
    ground lo hi cut region
  have result := ascPLAscent C extra _ charge
  have top : C.rline C.hi = N.data.layers.linesCrossingAt hi := by
    change N.data.layers.linesCrossingAt (ascLayerOf N.data.layers lo hi.val) = _
    congr 1
    exact Subtype.ext (ascLayerOf_val lo hi.property)
  rw [top] at result
  exact result

/-- The corresponding full component count uses the same constructed
ascent and its actual crossing-line top set. -/
theorem q1213_actual_selected_ascent_component_count
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (ground : Finset N.data.incidence.Atom) (lo hi : AtomLayer N.data.layers.bounds) (cut : ℕ)
    (region : q1213AscentRegion N.data R parameters.recollisionCap ground lo hi cut) :
    N.data.incidence.bondComponentNumber ground ≤ (N.data.layers.linesCrossingAt hi).card +
      (2 * parameters.recollisionCap + 4) *
        layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation := by
  let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground lo hi cut cap region
  have charge := q1213_actual_ascent_charge_bound M N member trace chosen budget R empty cap closed positive
    ground lo hi cut region
  have top : C.rline C.hi = N.data.layers.linesCrossingAt hi := by
    change N.data.layers.linesCrossingAt (ascLayerOf N.data.layers lo hi.val) = _
    congr 1
    exact Subtype.ext (ascLayerOf_val lo hi.property)
  have result := (ascComponentNumber_le C).trans (Nat.add_le_add_left charge _)
  rw [top] at result
  exact result

end Boltzmann.HardSphere
