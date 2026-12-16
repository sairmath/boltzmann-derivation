module

public import Boltzmann.Estimates.Prop1213ActualBandPLAscent

/-!
# Actual PL ascent for the genuine absent-lower interval

Trim the upper physical layer from the strict-lower region. The result is
the canonical ascent interval starting at the actual bottom layer with
thin cut zero, including its entire zero fiber. The same actual deletion
trace pays this ascent and its restriction to the original none-Y complement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

/-- The none middle has no lower cutoff: trimming starts at bottom index
zero and keeps every atom there, including nonempty lowest thin fibers. -/
theorem q1217_actual_trimmed_none_eq
    (data : MoleculeData) (R : data.layers.Refinement)
    (upper : ThinLayer data.layers.bounds) (below one : AtomLayer data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val) :
    R.atomsThinIio upper \ R.survivingLayer one =
      q1213AscentAtoms data R data.layers.bounds.bottom below 0 := by
  classical
  ext atom
  rw [Finset.mem_sdiff, R.mem_atomsThinIio, R.mem_survivingLayer, q1213_mem_ascent_atoms]
  have sameLayer : data.layers.atomLayer atom = one ↔ (data.layers.atomLayer atom).val = one.val :=
    Subtype.ext_iff
  rw [sameLayer]
  have low : data.layers.bounds.bottom.val ≤ (data.layers.atomLayer atom).val := by
    have least := layerSelectionLowestThin_le data.layers.bounds (R.thinLayer atom)
    change data.layers.bounds.bottom.val < (data.layers.atomLayer atom).val ∨
      (data.layers.bounds.bottom.val = (data.layers.atomLayer atom).val ∧ 0 ≤ R.index atom) at least
    omega
  change ((atom ∉ R.deleted ∧
    ((data.layers.atomLayer atom).val < upper.layer.val ∨
      ((data.layers.atomLayer atom).val = upper.layer.val ∧ R.index atom < upper.index))) ∧
    ¬ (atom ∉ R.deleted ∧ (data.layers.atomLayer atom).val = one.val)) ↔
    atom ∉ R.deleted ∧ data.layers.bounds.bottom.val ≤ (data.layers.atomLayer atom).val ∧
      (data.layers.atomLayer atom).val ≤ below.val ∧
      ((data.layers.atomLayer atom).val = data.layers.bounds.bottom.val → 0 ≤ R.index atom)
  rw [upperLayer]
  constructor
  · rintro ⟨⟨retained, top⟩, outside⟩
    have different : (data.layers.atomLayer atom).val ≠ one.val := fun equal => outside ⟨retained, equal⟩
    exact ⟨retained, low, by omega, fun _ => Nat.zero_le _⟩
  · rintro ⟨retained, _, high, _⟩
    refine ⟨⟨retained, Or.inl (by omega)⟩, ?_⟩
    rintro ⟨_, equal⟩
    omega

/-- The SAME original O-deletion trace supplies both none-middle and
original none-Y-complement PL ascents with the original recollision cost. -/
theorem q1217_actual_none_PL_ascents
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
    (upper : ThinLayer N.data.layers.bounds) (below one : AtomLayer N.data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val)
    (lineSet : Finset N.data.incidence.Line) :
    let cost := (2 * parameters.recollisionCap + 4) *
      layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    let crossing := N.data.layers.linesCrossingAt below
    let extra := R.survivingLayer one
    N.data.incidence.b1213PLAscent (R.atomsThinIio upper) crossing extra cost ∧
      N.data.incidence.b1213PLAscent
        (R.atomsThinIio upper \ proposition1213Y R N.wellFormed.bondOrientation crossing lineSet none upper)
        crossing extra cost := by
  intro cost crossing extra
  have lowerBelow : N.data.layers.bounds.bottom.val ≤ below.val := by
    have least := layerSelectionLowestThin_le N.data.layers.bounds (ThinLayer.mk below 0)
    change N.data.layers.bounds.bottom.val < below.val ∨
      (N.data.layers.bounds.bottom.val = below.val ∧ 0 ≤ (0 : ℕ)) at least
    omega
  have middleAscent : N.data.incidence.b1213PLAscent (R.atomsThinIio upper) crossing extra cost := by
    apply pabPLAscentOfSdiff N.data.incidence
    rw [q1217_actual_trimmed_none_eq N.data R upper below one adjacent upperLayer]
    exact q1213_actual_selected_PL_ascent M N member trace chosen budget R empty cap closed positive _ ∅
      N.data.layers.bounds.bottom below 0
      (q1213_actual_interval_ascent_region N.data N.wellFormed R parameters.recollisionCap
        empty parent N.data.layers.bounds.bottom below lowerBelow 0)
  exact ⟨middleAscent, pabPLAscentOfBondClosed N.data.incidence Finset.sdiff_subset
    (N.data.incidence.b1213SdiffY_bondClosed R N.wellFormed.bondOrientation crossing lineSet none upper)
    crossing extra cost middleAscent⟩

end Boltzmann.HardSphere
