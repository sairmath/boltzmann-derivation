module

public import Boltzmann.Molecule.Cutting.ToyPathCandidatePairCount

/-!
# A deficit in all original cross bonds of the native candidate

The bound concerns every original bond between the two actual atom layers,
before any paired-bond filtering or choice of an entry map. Consequently any
subset of those bonds is too small for the unchanged Definition-11.23 v-star
count. The parameters and native caps are universally quantified, so these
results apply directly to the same candidate supplied by the existing
source-realization theorem. The existing selection equalities identify its
actual successive maxima with these bottom and top layers.

This file asserts a finite incidence bound. It neither changes the printed
constant or carrier nor asserts nonzero physical operator contribution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "M" => candidate parameters hL m hcap₁ hcap₂

/-- All actual cross bonds, with original parallel edge identities retained,
lose at least two relative to the original bottom v-star count. No paired
filter, selected injection, or additional upper-incidence premise is used. -/
theorem candidate_totalCrossBonds_add_two_le_connectionCount
    (orientation : (M).data.incidence.BondOrientationWellFormed) :
    ((M).data.incidence.toyCrossBonds orientation
      ((M).data.layers.toyUpperAtoms (M).data.layers.bounds.bottom (M).data.layers.bounds.top)
      ((M).data.layers.atomsAt (M).data.layers.bounds.bottom)).card + 2 ≤
      (M).data.layers.toyConnectionCount orientation (M).data.layers.bounds.bottom
        (M).data.layers.bounds.top (M).data.layers.bounds.bottom := by
  classical
  let first := candidateFirstEmptyLine parameters hL m hcap₁ hcap₂
  let second := candidateSecondEmptyLine parameters hL m hcap₁ hcap₂
  have hne : first ≠ second := candidateEmptyLines_ne parameters hL m hcap₁ hcap₂
  have hcard : ({first, second} : Finset (M).data.incidence.Line).card = 2 := by
    simp [hne]
  have hbound := (M).data.toy_adjacent_crossBonds_add_excluded_le_lineCount
    (M).wellFormed orientation (M).data.layers.bounds.bottom (M).data.layers.bounds.top
    (by rfl) {first, second} (by
      intro line hline atom hatom
      have hline' : line = first ∨ line = second := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hline
      exact candidateEmptyLines_no_upper_atom parameters hL m hcap₁ hcap₂
        line hline' atom hatom)
  rw [hcard, candidate_lineCount] at hbound
  rw [candidate_connectionCount_bottom]
  exact hbound

/-- Every subset of the full original cross-bond carrier is smaller than
the original v-star count, regardless of how its bonds or partners are
chosen. This includes any proposed alternative paired-bond selection. -/
theorem candidate_crossBond_subset_card_lt_connectionCount
    (orientation : (M).data.incidence.BondOrientationWellFormed)
    (bonds : Finset (M).data.incidence.BondEdge)
    (hsubset : bonds ⊆ (M).data.incidence.toyCrossBonds orientation
      ((M).data.layers.toyUpperAtoms (M).data.layers.bounds.bottom (M).data.layers.bounds.top)
      ((M).data.layers.atomsAt (M).data.layers.bounds.bottom)) :
    bonds.card <
      (M).data.layers.toyConnectionCount orientation (M).data.layers.bounds.bottom
        (M).data.layers.bounds.top (M).data.layers.bounds.bottom := by
  have hbound := candidate_totalCrossBonds_add_two_le_connectionCount
    parameters hL m hcap₁ hcap₂ orientation
  have hcard := Finset.card_le_card hsubset
  omega

end

end Boltzmann.Molecule.ToyPathSequence
