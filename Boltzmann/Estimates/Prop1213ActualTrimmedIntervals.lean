module

public import Boltzmann.Estimates.Prop1213ActualIntervalRegion

/-!
# Literal trimmed band intervals are actual ascent regions

Remove the physical layer containing the upper thin endpoint. The
remaining closed or open band interval is exactly the canonical ascent
atom set through the immediately preceding physical layer. Only literal
membership and adjacent layer indices are used, with no fiber forests,
refinement well-formedness, or assumed trimmed-set geometry.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- A closed band trimmed at its upper physical layer retains precisely
the same bottom thin cut and all physical layers through layerBelow. -/
theorem q1213_actual_trimmed_closed_eq
    (data : MoleculeData) (R : data.layers.Refinement)
    (lower upper : ThinLayer data.layers.bounds) (below one : AtomLayer data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val) :
    R.atomsThinIcc lower upper \ R.survivingLayer one =
      q1213AscentAtoms data R lower.layer below lower.index := by
  classical
  ext atom
  rw [Finset.mem_sdiff, R.mem_atomsThinIcc, R.mem_survivingLayer, q1213_mem_ascent_atoms]
  have sameLayer : data.layers.atomLayer atom = one ↔ (data.layers.atomLayer atom).val = one.val :=
    Subtype.ext_iff
  rw [sameLayer]
  change ((atom ∉ R.deleted ∧
    (lower.layer.val < (data.layers.atomLayer atom).val ∨
      (lower.layer.val = (data.layers.atomLayer atom).val ∧ lower.index ≤ R.index atom)) ∧
    ((data.layers.atomLayer atom).val < upper.layer.val ∨
      ((data.layers.atomLayer atom).val = upper.layer.val ∧ R.index atom ≤ upper.index))) ∧
    ¬ (atom ∉ R.deleted ∧ (data.layers.atomLayer atom).val = one.val)) ↔
    atom ∉ R.deleted ∧ lower.layer.val ≤ (data.layers.atomLayer atom).val ∧
      (data.layers.atomLayer atom).val ≤ below.val ∧
      ((data.layers.atomLayer atom).val = lower.layer.val → lower.index ≤ R.index atom)
  rw [upperLayer]
  constructor
  · rintro ⟨⟨retained, bottom, top⟩, outside⟩
    have different : (data.layers.atomLayer atom).val ≠ one.val :=
      fun equal => outside ⟨retained, equal⟩
    refine ⟨retained, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨retained, low, high, bottom⟩
    refine ⟨⟨retained, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · rintro ⟨_, equal⟩
      omega

/-- For an open band the same trimming changes only the bottom cut from
lower.index to lower.index + 1, preserving every actual atom identity. -/
theorem q1213_actual_trimmed_middle_eq
    (data : MoleculeData) (R : data.layers.Refinement)
    (lower upper : ThinLayer data.layers.bounds) (below one : AtomLayer data.layers.bounds)
    (adjacent : below.val + 1 = one.val) (upperLayer : upper.layer.val = one.val) :
    R.atomsThinIoo lower upper \ R.survivingLayer one =
      q1213AscentAtoms data R lower.layer below (lower.index + 1) := by
  classical
  ext atom
  rw [Finset.mem_sdiff, R.mem_atomsThinIoo, R.mem_survivingLayer, q1213_mem_ascent_atoms]
  have sameLayer : data.layers.atomLayer atom = one ↔ (data.layers.atomLayer atom).val = one.val :=
    Subtype.ext_iff
  rw [sameLayer]
  change ((atom ∉ R.deleted ∧
    (lower.layer.val < (data.layers.atomLayer atom).val ∨
      (lower.layer.val = (data.layers.atomLayer atom).val ∧ lower.index < R.index atom)) ∧
    ((data.layers.atomLayer atom).val < upper.layer.val ∨
      ((data.layers.atomLayer atom).val = upper.layer.val ∧ R.index atom < upper.index))) ∧
    ¬ (atom ∉ R.deleted ∧ (data.layers.atomLayer atom).val = one.val)) ↔
    atom ∉ R.deleted ∧ lower.layer.val ≤ (data.layers.atomLayer atom).val ∧
      (data.layers.atomLayer atom).val ≤ below.val ∧
      ((data.layers.atomLayer atom).val = lower.layer.val → lower.index + 1 ≤ R.index atom)
  rw [upperLayer]
  constructor
  · rintro ⟨⟨retained, bottom, top⟩, outside⟩
    have different : (data.layers.atomLayer atom).val ≠ one.val :=
      fun equal => outside ⟨retained, equal⟩
    refine ⟨retained, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨retained, low, high, bottom⟩
    refine ⟨⟨retained, ?_, ?_⟩, ?_⟩
    · omega
    · omega
    · rintro ⟨_, equal⟩
      omega

end Boltzmann.HardSphere
