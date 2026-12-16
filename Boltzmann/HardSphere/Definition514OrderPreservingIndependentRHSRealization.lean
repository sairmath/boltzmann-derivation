module

public import Boltzmann.HardSphere.Definition514NormalizedIndependentRHSRealization
public import Mathlib.Data.Finset.Sort

/-!
# Increasing nonroot-label allocations for the same independent RHS

Definition 5.7(2c), printed p. 41, equation (5.15), preserves the order of
particle labels within a component. In Proposition 5.16, printed pp. 53--54,
the allocation calculation (5.64)--(5.69) uses increasing identifications
between fixed finite nonroot-label sets. Normalizing a component's complete
label set does not by itself make its stored label-to-block bijection
increasing.

This module takes any actual independent-RHS realization, first uses the
existing normalized realization, and replaces only its two kinds of
nonroot-label bijection. Each replacement is the actual order isomorphism
between the literal finite subsets of `Nat`; equal cardinality is derived
from the already supplied genuine bijection. All normalized components,
their original molecule data, and every allocated block are unchanged.
The result is another realization of exactly the same independent RHS.

Only nonroot order is asserted for a general RHS. Its ambient nonroot
labels need not lie above all roots. No mixed root/nonroot order, root
renaming covariance, Penrose product law, or orbit-average identity is
inferred here. Empty nonroot sets and the retained component are included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {rhs : Definition514Equation561IndependentRHS parameters ell Q}

private def increasingLabelEquiv {source target : Finset ℕ}
    (equiv : {label : ℕ // label ∈ source} ≃
      {label : ℕ // label ∈ target}) :
    {label : ℕ // label ∈ source} ≃o {label : ℕ // label ∈ target} := by
  have hcard : target.card = source.card := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr equiv).symm
  exact (source.orderIsoOfFin (rfl : source.card = source.card)).symm.trans
    (target.orderIsoOfFin hcard)

/-- Keep the normalized representatives and exact allocation, choosing the
increasing bijection for each actual nonroot-label block. -/
def definition514Equation561OrderPreservingIndependentRHSRealization
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561IndependentRHSRealization rhs :=
  let normalized :=
    definition514Equation561NormalizedIndependentRHSRealization realization
  { normalized with
    retainedNonrootLabelEquiv :=
      (increasingLabelEquiv normalized.retainedNonrootLabelEquiv).toEquiv
    singleNonrootLabelEquiv := fun root =>
      (increasingLabelEquiv (normalized.singleNonrootLabelEquiv root)).toEquiv }

/-- The retained nonroot map strictly preserves the order of literal labels. -/
theorem definition514Equation561OrderPreservingIndependentRHSRealization_retainedNonrootLabelEquiv_strictMono
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    StrictMono
      (definition514Equation561OrderPreservingIndependentRHSRealization
        realization).retainedNonrootLabelEquiv := by
  exact (increasingLabelEquiv
    (definition514Equation561NormalizedIndependentRHSRealization
      realization).retainedNonrootLabelEquiv).strictMono

/-- Every single-component nonroot map strictly preserves literal label order. -/
theorem definition514Equation561OrderPreservingIndependentRHSRealization_singleNonrootLabelEquiv_strictMono
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice) :
    StrictMono
      ((definition514Equation561OrderPreservingIndependentRHSRealization
        realization).singleNonrootLabelEquiv root) := by
  exact (increasingLabelEquiv
    ((definition514Equation561NormalizedIndependentRHSRealization
      realization).singleNonrootLabelEquiv root)).strictMono

/-- The actual marked components are exactly the existing normalized ones,
including their transported previous-label markings and literal root sets. -/
theorem definition514Equation561OrderPreservingIndependentRHSRealization_component_eq
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    definition514Equation561RealizedMarkedComponent
        (definition514Equation561OrderPreservingIndependentRHSRealization
          realization) part =
      definition514Equation561RealizedMarkedComponent
        (definition514Equation561NormalizedIndependentRHSRealization
          realization) part :=
  rfl

/-- Every component retains its original five carriers, incidence, layers,
and initial-link endpoints; the increasing maps do not alter molecule data. -/
theorem definition514Equation561OrderPreservingIndependentRHSRealization_component_data
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561RealizedMarkedComponent
        (definition514Equation561OrderPreservingIndependentRHSRealization
          realization) part).molecule.1.data =
      (definition514Equation561RealizedMarkedComponent realization
        part).molecule.1.data := by
  exact definition514Equation561NormalizedIndependentRHSRealization_component_data
    realization part

/-- The literal allocated blocks are unchanged from the input realization. -/
theorem definition514Equation561OrderPreservingIndependentRHSRealization_componentBlocks
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561OrderPreservingIndependentRHSRealization
        realization).componentBlocks = realization.componentBlocks :=
  rfl

/-- The replacement discharges complete-label normalization for every actual
component; normalization is not an additional input premise. -/
theorem definition514Equation561OrderPreservingIndependentRHSRealization_isNormalized
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    Definition514QNormalizedLabelSet
      (definition514Equation561RealizedMarkedComponent
        (definition514Equation561OrderPreservingIndependentRHSRealization
          realization) part) := by
  exact definition514Equation561NormalizedIndependentRHSRealization_isNormalized
    realization part

end

end Boltzmann.HardSphere
