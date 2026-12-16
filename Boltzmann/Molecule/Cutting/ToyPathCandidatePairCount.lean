module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateMissing
public import Boltzmann.Molecule.Cutting.ToyPathCandidateFacts
public import Boltzmann.Molecule.Cutting.ToyPathCandidateCrossings
public import Boltzmann.Molecule.Cutting.ToyPathCrossingBound

/-!
# Exact paired-bond deficit in the actual two-piece candidate

The original candidate has two distinct retained lines with no upper atom.
Actual adjacent-layer cross-bond owner injectivity excludes both lines from
the paired-bond image. Meanwhile the original Definition-11.23 v-star count
includes every bottom crossing. These two counts use the same candidate,
orientation, physical layers and literal carriers.

This finite conclusion uses the constructed exact representative sequence.
It is not a physical-support realization and does not assert the generic
Proposition-10.4 hypotheses or refute the complete physical statement.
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

/-- The two actual excluded upper lines give a loss of two in the original
paired cross-bond count, with no change to its defining filter. -/
theorem candidate_pairedCrossBonds_add_two_le
    (orientation : (M).data.incidence.BondOrientationWellFormed) :
    ((M).data.layers.toyPairedCrossBonds orientation (M).data.layers.bounds.bottom
      (M).data.layers.bounds.top).card + 2 ≤ 2 * m + 4 := by
  classical
  let first := candidateFirstEmptyLine parameters hL m hcap₁ hcap₂
  let second := candidateSecondEmptyLine parameters hL m hcap₁ hcap₂
  have hne : first ≠ second := candidateEmptyLines_ne parameters hL m hcap₁ hcap₂
  have hcard : ({first, second} : Finset (M).data.incidence.Line).card = 2 := by
    simp [hne]
  have hbound := (M).data.toy_adjacent_pairedCrossBonds_add_excluded_le_lineCount
    (M).wellFormed orientation (M).data.layers.bounds.bottom (M).data.layers.bounds.top
    (by rfl) {first, second} (by
      intro line hline atom hatom
      have hline' : line = first ∨ line = second := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hline
      exact candidateEmptyLines_no_upper_atom parameters hL m hcap₁ hcap₂
        line hline' atom hatom)
  rw [hcard, candidate_lineCount] at hbound
  exact hbound

/-- On this actual finite candidate the original bottom v-star count is
strictly larger than its actual paired cross-bond count. This does not add
an unproved physical reader or a generic NoTwoOvSegments conclusion. -/
theorem candidate_original_no_loss_bound_fails
    (orientation : (M).data.incidence.BondOrientationWellFormed) :
    ¬ (M).data.layers.toyConnectionCount orientation (M).data.layers.bounds.bottom
        (M).data.layers.bounds.top (M).data.layers.bounds.bottom ≤
      ((M).data.layers.toyPairedCrossBonds orientation (M).data.layers.bounds.bottom
        (M).data.layers.bounds.top).card := by
  rw [candidate_connectionCount_bottom]
  have hbound := candidate_pairedCrossBonds_add_two_le parameters hL m hcap₁ hcap₂ orientation
  omega

end

end Boltzmann.Molecule.ToyPathSequence
