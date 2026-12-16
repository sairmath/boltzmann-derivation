module

public import Boltzmann.Estimates.Prop1213ActualTrimmedIntervals

/-!
# Actual PL ascent for closed bands and the original Y complement

Identify the literally trimmed band with its constructed actual ascent
interval, run the same recursion, and restore the excluded top physical
layer through the existing component injection. The original Y is a union
of whole middle components, so the same ascent restricts to its complement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- Closed-band, middle-band and original-Y-complement PL conclusions on
the SAME actual molecule and refinement, with no region or PL oracle. -/
theorem q1213_actual_selected_band_PL_ascents
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data) (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (parent : ∀ first second, N.data.incidence.Parent first second → (R.thinLayer second).Le (R.thinLayer first))
    (closed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (lower upper : ThinLayer N.data.layers.bounds) (below one : AtomLayer N.data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val)
    (lowerBelow : lower.layer.val ≤ below.val) (lineSet : Finset N.data.incidence.Line) :
    let cost := (2 * parameters.recollisionCap + 4) *
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    let crossing := N.data.layers.linesCrossingAt below
    let extra := R.survivingLayer one
    N.data.incidence.b1213PLAscent (R.atomsThinIcc lower upper) crossing extra cost ∧
    N.data.incidence.b1213PLAscent (R.atomsThinIoo lower upper) crossing extra cost ∧
    N.data.incidence.b1213PLAscent
      (R.atomsThinIoo lower upper \ proposition1213Y R N.wellFormed.bondOrientation crossing lineSet (some lower) upper)
      crossing extra cost := by
  intro cost crossing extra
  have canonical (cut : ℕ) : N.data.incidence.b1213PLAscent
      (q1213AscentAtoms N.data R lower.layer below cut) crossing ∅ cost :=
    q1213_actual_selected_PL_ascent M N member trace chosen budget R empty cap closed positive _ ∅
      lower.layer below cut
      (q1213_actual_interval_ascent_region N.data N.wellFormed R parameters.recollisionCap
        empty parent lower.layer below lowerBelow cut)
  have closedAscent : N.data.incidence.b1213PLAscent (R.atomsThinIcc lower upper) crossing extra cost := by
    apply pabPLAscentOfSdiff N.data.incidence
    rw [q1213_actual_trimmed_closed_eq N.data R lower upper below one adjacent upperLayer]
    exact canonical lower.index
  have middleAscent : N.data.incidence.b1213PLAscent (R.atomsThinIoo lower upper) crossing extra cost := by
    apply pabPLAscentOfSdiff N.data.incidence
    rw [q1213_actual_trimmed_middle_eq N.data R lower upper below one adjacent upperLayer]
    exact canonical (lower.index + 1)
  refine ⟨closedAscent, middleAscent, ?_⟩
  exact pabPLAscentOfBondClosed N.data.incidence Finset.sdiff_subset
    (N.data.incidence.b1213SdiffY_bondClosed R N.wellFormed.bondOrientation crossing lineSet (some lower) upper)
    crossing extra cost middleAscent

end Boltzmann.HardSphere
