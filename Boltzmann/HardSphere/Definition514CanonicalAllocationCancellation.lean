module

public import Boltzmann.HardSphere.Definition514MarkedClassComponentRepresentation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical
open scoped BigOperators

noncomputable section

/-!
# Canonical component allocation cancellation

This file inserts the actual component nonroot counts of the canonical
Definition-5.14 forward decomposition into the finite factorial cancellation
of equation (5.67). It is a representative-level coefficient identity.
It does not enumerate ambient molecule classes, construct the inverse
component assembly, or exchange any infinite class sums.
-/

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The ambient nonroot count is the sum of the literal nonroot counts of
the canonical residual and discarded-single components. -/
theorem definition514CanonicalComponentNonrootCount_sum
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (marked.molecule.1.labels.nonrootLabelSet
        marked.molecule.1.data.layers).card =
      ∑ part : Option
          (Definition514SingleRoot marked.molecule marked.previousLabels),
        (definition514ComponentPart marked.molecule marked.previousLabels
          part).data.layers.nonrootLineNumber := by
  calc
    (marked.molecule.1.labels.nonrootLabelSet
        marked.molecule.1.data.layers).card =
        ∑ part : Option
            (Definition514SingleRoot marked.molecule marked.previousLabels),
          (definition514ActualComponentNonrootLabelSet marked.molecule
            marked.previousLabels part).card :=
      definition514ActualComponentNonrootLabelSet_card_sum
        marked.molecule marked.previousLabels
    _ = _ := by
      apply Finset.sum_congr rfl
      intro part _
      exact definition514ActualComponentNonrootLabelSet_card
        marked.molecule marked.previousLabels part

/-- The genuine allocation-cardinality factor and the factorials of all
actual component nonroot counts cancel the ambient inverse factorial. -/
theorem definition514CanonicalComponentAllocation_factorial_cancel
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    (1 / (Nat.factorial
        (marked.molecule.1.labels.nonrootLabelSet
          marked.molecule.1.data.layers).card : ℝ)) *
      ((Fintype.card
          (Proposition516OrderedLabelAllocation
            (marked.molecule.1.labels.nonrootLabelSet
              marked.molecule.1.data.layers)
            ((Finset.univ : Finset
              (Option (Definition514SingleRoot marked.molecule
                marked.previousLabels))).toList.map
              (fun part =>
                (definition514ComponentPart marked.molecule
                  marked.previousLabels part).data.layers.nonrootLineNumber))) :
            ℝ) *
        ∏ part : Option
            (Definition514SingleRoot marked.molecule marked.previousLabels),
          (Nat.factorial
            (definition514ComponentPart marked.molecule
              marked.previousLabels part).data.layers.nonrootLineNumber :
              ℝ)) =
      1 := by
  exact proposition516Equation567_actualLabelAllocation_factorial_cancel
    (marked.molecule.1.labels.nonrootLabelSet
      marked.molecule.1.data.layers)
    (fun part : Option
        (Definition514SingleRoot marked.molecule marked.previousLabels) =>
      (definition514ComponentPart marked.molecule marked.previousLabels
        part).data.layers.nonrootLineNumber)
    (definition514CanonicalComponentNonrootCount_sum marked)

/-- Weighted form of the same actual fixed-size cancellation, performed
before any quotient reindexing or infinite-sum exchange. -/
theorem definition514CanonicalComponentAllocation_factorial_cancel_mul
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (componentTerm : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels) → ℝ) :
    ((1 / (Nat.factorial
        (marked.molecule.1.labels.nonrootLabelSet
          marked.molecule.1.data.layers).card : ℝ)) *
      ((Fintype.card
          (Proposition516OrderedLabelAllocation
            (marked.molecule.1.labels.nonrootLabelSet
              marked.molecule.1.data.layers)
            ((Finset.univ : Finset
              (Option (Definition514SingleRoot marked.molecule
                marked.previousLabels))).toList.map
              (fun part =>
                (definition514ComponentPart marked.molecule
                  marked.previousLabels part).data.layers.nonrootLineNumber))) :
            ℝ) *
        ∏ part : Option
            (Definition514SingleRoot marked.molecule marked.previousLabels),
          (Nat.factorial
            (definition514ComponentPart marked.molecule
              marked.previousLabels part).data.layers.nonrootLineNumber :
              ℝ))) *
      ∏ part, componentTerm part =
        ∏ part, componentTerm part := by
  exact proposition516Equation567_actualLabelAllocation_factorial_cancel_mul
    (marked.molecule.1.labels.nonrootLabelSet
      marked.molecule.1.data.layers)
    (fun part : Option
        (Definition514SingleRoot marked.molecule marked.previousLabels) =>
      (definition514ComponentPart marked.molecule marked.previousLabels
        part).data.layers.nonrootLineNumber)
    (definition514CanonicalComponentNonrootCount_sum marked)
    componentTerm

end

end Boltzmann.HardSphere
