module

public import Boltzmann.HardSphere.Definition514MarkedComponentInverseAssembly
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The literal independent class-choice carrier as a dependent sigma

The independent choices in (5.61) and (5.64)--(5.69), printed pp. 52--54,
consist of a retained root subset, an eligible retained marked class with
that exact root set, and a single-root class for each discarded root.
The existing independent-choice structure already stores precisely these
data. This module repacks that actual structure into the displayed nested
sigma and function carrier, with explicit inverses and exact readers.

No ambient representative or image condition is introduced. In particular,
the retained eligibility field is preserved, not inferred from its root
set. Empty retained sets and empty discarded-root families are unchanged.
The final identity only reindexes one totalized real tsum along this
equivalence. It neither regroups nested tsums nor asserts summability,
class-weight factorization, or the full equation (5.61).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

/-- Exact repacking of the existing independent class choice, with its
literal root subset and complete dependent single-class family. -/
def definition514Equation561IndependentClassChoiceSigmaEquiv
    (parameters : Definition57Parameters) (ell : ℕ) (Q : Finset ℕ) :
    Definition514Equation561IndependentClassChoice parameters ell Q ≃
      (Σ H : {H : Finset ℕ // H ⊆ Q},
        Σ _retained : {retained : Definition514AnyRootMarkedExactFClass parameters ell //
          definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H.1 ∧
            Definition514Equation561RetainedClassEligible parameters ell retained},
          ({root : ℕ // root ∈ Q \ H.1} → Definition511T parameters ell)) where
  toFun choice :=
    ⟨⟨choice.retainedRootLabels, choice.retainedRootLabels_subset⟩,
      ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩,
      choice.singleClasses⟩
  invFun entry := {
    retainedRootLabels := entry.1.1
    retainedRootLabels_subset := entry.1.2
    retainedClass := entry.2.1.1
    retainedClass_rootLabels := entry.2.1.2.1
    retainedClass_eligible := entry.2.1.2.2
    singleClasses := entry.2.2 }
  left_inv := by
    intro choice
    cases choice
    rfl
  right_inv := by
    rintro ⟨⟨H, hH⟩, ⟨retained, hroot, eligible⟩, singles⟩
    rfl

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The forward map retains the actual original class data and proofs,
without choosing representatives or transporting the single-root labels. -/
theorem definition514Equation561IndependentClassChoiceSigmaEquiv_apply
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    definition514Equation561IndependentClassChoiceSigmaEquiv parameters ell Q choice =
      ⟨⟨choice.retainedRootLabels, choice.retainedRootLabels_subset⟩,
        ⟨choice.retainedClass, choice.retainedClass_rootLabels, choice.retainedClass_eligible⟩,
        choice.singleClasses⟩ :=
  rfl

/-- All three data fields are recovered literally from independently
supplied sigma coordinates; the single-class family keeps its exact domain. -/
theorem definition514Equation561IndependentClassChoiceSigmaEquiv_symm_apply
    (H : {H : Finset ℕ // H ⊆ Q})
    (retained : {retained : Definition514AnyRootMarkedExactFClass parameters ell //
      definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H.1 ∧
        Definition514Equation561RetainedClassEligible parameters ell retained})
    (singles : {root : ℕ // root ∈ Q \ H.1} → Definition511T parameters ell) :
    let choice := (definition514Equation561IndependentClassChoiceSigmaEquiv
      parameters ell Q).symm ⟨H, retained, singles⟩
    choice.retainedRootLabels = H.1 ∧
      choice.retainedClass = retained.1 ∧ choice.singleClasses = singles :=
  ⟨rfl, rfl, rfl⟩

/-- A bijective change of the single index of a totalized tsum. No nested
summation or product interchange is asserted, so no summability is needed. -/
theorem definition514Equation561IndependentClassChoice_tsum_eq_sigma
    (weight : Definition514Equation561IndependentClassChoice parameters ell Q → ℝ) :
    (∑' choice, weight choice) =
      ∑' entry : (Σ H : {H : Finset ℕ // H ⊆ Q},
        Σ _retained : {retained : Definition514AnyRootMarkedExactFClass parameters ell //
          definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H.1 ∧
            Definition514Equation561RetainedClassEligible parameters ell retained},
          ({root : ℕ // root ∈ Q \ H.1} → Definition511T parameters ell)),
        weight ((definition514Equation561IndependentClassChoiceSigmaEquiv
          parameters ell Q).symm entry) := by
  exact ((definition514Equation561IndependentClassChoiceSigmaEquiv
    parameters ell Q).symm.tsum_eq weight).symm

end

end Boltzmann.HardSphere
