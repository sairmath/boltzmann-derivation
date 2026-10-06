module

public import Boltzmann.HardSphere.Definition514CanonicalAllocationCancellation
public import Boltzmann.HardSphere.Definition514RetainedClassEligibility
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite

/-!
# Canonical Definition-5.14 specialization of equations (5.67)--(5.69)

The generic C301 theorem factors the dependent retained/single-root class
series once its two component series are absolutely summable.  C616 supplies
the paper-specific retained eligibility predicate and an actual dependent
component-class carrier for every marked exact-F representative.  This file
specializes the generic theorem to those carriers.

For ambient root count `s = |Q_ell|` and total nonroot size `n`, the finite label
carrier is the exact paper interval `(s,s+n]`.  Its union with `[1,s]` is
proved to be `[1,s+n]`; the generic allocation identity then uses its proved
cardinality `n`.  This normalized carrier is not identified with an arbitrary
ambient representative's literal labels.  Accordingly, the results below
are the exact conditional (5.67)--(5.69) algebra on the C616 class carrier,
not an ambient-class reindexing, equation (5.61), an identification of the
abstract raw terms with the paper's Penrose integrals, or Proposition 5.16.
The final finite-class theorem does discharge the purely discrete summability
inputs on these concrete component-class carriers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical
open scoped BigOperators Topology

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- Canonical paper nonroot labels `(s,s+n]` at ambient-root count `s` and
total nonroot size `n`. -/
def definition514Equation569CanonicalLabelsAtTotal
    (ambientRootCount total : ℕ) : Finset ℕ :=
  definition514CanonicalNonrootLabelSet
    (Finset.Icc 1 ambientRootCount) total

@[simp]
theorem definition514Equation569CanonicalLabelsAtTotal_card
    (ambientRootCount total : ℕ) :
    (definition514Equation569CanonicalLabelsAtTotal ambientRootCount total).card =
      total := by
  exact definition514CanonicalNonrootLabelSet_card _ _

/-- The canonical carrier is literally the nonroot interval following all
normalized ambient roots. -/
theorem definition514Equation569CanonicalLabelsAtTotal_eq_Icc
    (ambientRootCount total : ℕ) :
    definition514Equation569CanonicalLabelsAtTotal ambientRootCount total =
      Finset.Icc (ambientRootCount + 1) (ambientRootCount + total) := by
  simp [definition514Equation569CanonicalLabelsAtTotal,
    definition514CanonicalNonrootLabelSet]

/-- The normalized ambient roots and canonical nonroot labels form exactly
the paper's complete particle-label interval. -/
theorem definition514Equation569CanonicalRoot_union_nonroot
    (ambientRootCount total : ℕ) :
    Finset.Icc 1 ambientRootCount ∪
        definition514Equation569CanonicalLabelsAtTotal ambientRootCount total =
      Finset.Icc 1 (ambientRootCount + total) := by
  rw [definition514Equation569CanonicalLabelsAtTotal_eq_Icc]
  ext label
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- The C301 dependent class-average summand specialized to C616's actual
retained predicate and actual discarded-root index. -/
def definition514CanonicalMarkedEquation569ComponentClassAverage
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root)) :
    ∀ part : Option
        (Definition514SingleRoot marked.molecule marked.previousLabels),
      Definition514CanonicalMarkedEquation569ComponentClass marked part → ℝ :=
  proposition516Equation569ComponentClassAverage
    (SingleRoot :=
      Definition514SingleRoot marked.molecule marked.previousLabels)
    parameters ell
    (definition514Equation569RetainedRootCount marked.molecule
      marked.previousLabels)
    (Definition514Equation569RetainedClassEligible parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)
      (definition514Equation569NormalizedPreviousLabels marked.molecule
        marked.previousLabels))
    retainedRawTerm retainedInvariant singleRawTerm singleInvariant

@[simp]
theorem definition514CanonicalMarkedEquation569ComponentClassAverage_none
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root))
    (retained : Definition514CanonicalMarkedEquation569ComponentClass
      marked none) :
    definition514CanonicalMarkedEquation569ComponentClassAverage marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant
        none retained =
      definition511FRemark513Average parameters ell
        (definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels)
        retainedRawTerm retainedInvariant retained.1 :=
  rfl

@[simp]
theorem definition514CanonicalMarkedEquation569ComponentClassAverage_some
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root))
    (root : Definition514SingleRoot marked.molecule marked.previousLabels)
    (single : Definition514CanonicalMarkedEquation569ComponentClass
      marked (some root)) :
    definition514CanonicalMarkedEquation569ComponentClassAverage marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant
        (some root) single =
      definition511FRemark513Average parameters ell 1
        (singleRawTerm root) (singleInvariant root) single :=
  rfl

/-- The literal ambient-label allocation coefficient from C617, weighted by
the C616 class-average values of the actual canonical component family. -/
def definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root)) : ℝ :=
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
            marked.previousLabels part).data.layers.nonrootLineNumber : ℝ))) *
    ∏ part,
      definition514CanonicalMarkedEquation569ComponentClassAverage marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant part
        (definition514CanonicalMarkedEquation569ComponentClasses marked part)

/-- Direct finite cancellation for the literal ambient allocation term.  The
proof uses C617's actual component count theorem before any class-series
summation is introduced. -/
theorem definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm_eq_product
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root)) :
    definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant =
      ∏ part,
        definition514CanonicalMarkedEquation569ComponentClassAverage marked
          retainedRawTerm retainedInvariant singleRawTerm singleInvariant part
          (definition514CanonicalMarkedEquation569ComponentClasses marked
            part) := by
  unfold definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm
  exact definition514CanonicalComponentAllocation_factorial_cancel_mul marked
    (fun part =>
      definition514CanonicalMarkedEquation569ComponentClassAverage marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant part
        (definition514CanonicalMarkedEquation569ComponentClasses marked part))

/-- The genuine C301 allocation-weighted term on C616's exact dependent
total-size fiber, using only the canonical finite carrier of the displayed
total size. -/
def definition514CanonicalMarkedEquation569ActualClassFiberTerm
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root))
    (entry : Definition514CanonicalMarkedEquation569ActualClassFiber marked) :
    ℝ :=
  proposition516Equation569ActualClassFiberTerm
    (SingleRoot :=
      Definition514SingleRoot marked.molecule marked.previousLabels)
    parameters ell
    (definition514Equation569RetainedRootCount marked.molecule
      marked.previousLabels)
    (Definition514Equation569RetainedClassEligible parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)
    (definition514Equation569NormalizedPreviousLabels marked.molecule
        marked.previousLabels))
    (definition514Equation569CanonicalLabelsAtTotal
      Q.card)
    retainedRawTerm retainedInvariant singleRawTerm singleInvariant entry

/-- Pointwise finite cancellation on every actual C616 total-size fiber.
This is proved directly from the genuine allocation-cardinality theorem and
does not infer a termwise identity from an aggregate class sum. -/
theorem definition514CanonicalMarkedEquation569ActualClassFiberTerm_eq_product
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root))
    (entry : Definition514CanonicalMarkedEquation569ActualClassFiber marked) :
    definition514CanonicalMarkedEquation569ActualClassFiberTerm marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant entry =
      ∏ part,
        definition514CanonicalMarkedEquation569ComponentClassAverage marked
          retainedRawTerm retainedInvariant singleRawTerm singleInvariant
          part (entry.2.1 part) := by
  exact proposition516Equation568ActualFiberTerm_eq_componentProduct
    (definition514Equation569CanonicalLabelsAtTotal
      Q.card)
    (proposition516Equation569ComponentNonrootCount
      (SingleRoot :=
        Definition514SingleRoot marked.molecule marked.previousLabels)
      parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)
      (Definition514Equation569RetainedClassEligible parameters ell
        (definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels)
        (definition514Equation569NormalizedPreviousLabels marked.molecule
          marked.previousLabels)))
    (definition514CanonicalMarkedEquation569ComponentClassAverage marked
      retainedRawTerm retainedInvariant singleRawTerm singleInvariant)
    (definition514Equation569CanonicalLabelsAtTotal_card
      Q.card) entry

/-- The canonical forward point constructed in C616 obeys the same literal
finite product identity, with exactly C616's component-class family. -/
theorem definition514CanonicalMarkedEquation569CanonicalFiberTerm_eq_product
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root)) :
    definition514CanonicalMarkedEquation569ActualClassFiberTerm marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant
        (definition514CanonicalMarkedEquation569ActualClassFiber marked) =
      ∏ part,
        definition514CanonicalMarkedEquation569ComponentClassAverage marked
          retainedRawTerm retainedInvariant singleRawTerm singleInvariant part
          (definition514CanonicalMarkedEquation569ComponentClasses marked
            part) := by
  simpa only
      [definition514CanonicalMarkedEquation569ActualClassFiber_classes]
    using
      definition514CanonicalMarkedEquation569ActualClassFiberTerm_eq_product
        marked retainedRawTerm retainedInvariant singleRawTerm singleInvariant
        (definition514CanonicalMarkedEquation569ActualClassFiber marked)

/-- Equality of the literal C614/C617 ambient allocation implementation and
the C301 fiber-term implementation at C616's canonical forward point.  Each
side is reduced independently to the same finite component product; no
allocation carriers or physical labels are silently identified. -/
theorem definition514CanonicalMarkedEquation569ActualAmbientTerm_eq_canonicalFiberTerm
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root)) :
    definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant =
      definition514CanonicalMarkedEquation569ActualClassFiberTerm marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant
        (definition514CanonicalMarkedEquation569ActualClassFiber marked) := by
  calc
    _ = ∏ part,
        definition514CanonicalMarkedEquation569ComponentClassAverage marked
          retainedRawTerm retainedInvariant singleRawTerm singleInvariant part
          (definition514CanonicalMarkedEquation569ComponentClasses marked
            part) :=
      definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm_eq_product
        marked retainedRawTerm retainedInvariant singleRawTerm singleInvariant
    _ = _ :=
      (definition514CanonicalMarkedEquation569CanonicalFiberTerm_eq_product
        marked retainedRawTerm retainedInvariant singleRawTerm
          singleInvariant).symm

/-- Reindex any product over actual discarded root-line identities by their
literal physical root labels. This is the explicit carrier bridge from the
implementation index to the `r`-index in equations (5.67)--(5.69). -/
theorem definition514CanonicalSingleRoot_product_eq_labelProduct
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (term : Definition514SingleRoot marked.molecule marked.previousLabels → ℝ) :
    (∏ root, term root) =
      ∏ label : {label : ℕ //
          label ∈ definition514CanonicalSingleRootLabelSet marked},
        term ((definition514CanonicalSingleRootEquivLabelSet marked).symm
          label) := by
  exact ((definition514CanonicalSingleRootEquivLabelSet marked).symm.prod_comp
    term).symm

/-- Conditional abstract raw-term class-series factorization on the exact
C616 retained/single-root carriers, matching the finite-product pattern of
(5.67)--(5.69). The two displayed componentwise absolute summability
hypotheses are not derived here. -/
theorem definition514CanonicalMarkedEquation569ActualClassAverageFactorization_of_summable
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root))
    (hretained : Summable (fun retained :
        Definition514Equation569EligibleRetainedClass parameters ell
          (definition514Equation569RetainedRootCount marked.molecule
            marked.previousLabels)
          (definition514Equation569NormalizedPreviousLabels marked.molecule
            marked.previousLabels) ↦
      ‖definition511FRemark513Average parameters ell
        (definition514Equation569RetainedRootCount marked.molecule
          marked.previousLabels)
        retainedRawTerm retainedInvariant retained.1‖))
    (hsingle : ∀ root :
        Definition514SingleRoot marked.molecule marked.previousLabels,
      Summable (fun single : Definition511T parameters ell ↦
        ‖definition511FRemark513Average parameters ell 1
          (singleRawTerm root) (singleInvariant root) single‖)) :
    Summable (fun entry :
        Definition514CanonicalMarkedEquation569ActualClassFiber marked ↦
      ‖definition514CanonicalMarkedEquation569ActualClassFiberTerm marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant
        entry‖) ∧
      (∑' entry :
          Definition514CanonicalMarkedEquation569ActualClassFiber marked,
        definition514CanonicalMarkedEquation569ActualClassFiberTerm marked
          retainedRawTerm retainedInvariant singleRawTerm singleInvariant
          entry) =
        (∑' retained :
            Definition514Equation569EligibleRetainedClass parameters ell
              (definition514Equation569RetainedRootCount marked.molecule
                marked.previousLabels)
              (definition514Equation569NormalizedPreviousLabels
                marked.molecule marked.previousLabels),
          definition511FRemark513Average parameters ell
            (definition514Equation569RetainedRootCount marked.molecule
              marked.previousLabels)
            retainedRawTerm retainedInvariant retained.1) *
          ∏ root :
              Definition514SingleRoot marked.molecule marked.previousLabels,
            ∑' single : Definition511T parameters ell,
              definition511FRemark513Average parameters ell 1
                (singleRawTerm root) (singleInvariant root) single := by
  exact proposition516Equations567To569_actualClassAverageFactorization
    (SingleRoot :=
      Definition514SingleRoot marked.molecule marked.previousLabels)
    parameters ell
    (definition514Equation569RetainedRootCount marked.molecule
      marked.previousLabels)
    (Definition514Equation569RetainedClassEligible parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)
    (definition514Equation569NormalizedPreviousLabels marked.molecule
        marked.previousLabels))
    (definition514Equation569CanonicalLabelsAtTotal
      Q.card)
    (definition514Equation569CanonicalLabelsAtTotal_card
      Q.card)
    retainedRawTerm retainedInvariant singleRawTerm singleInvariant hretained
    hsingle

/-- The same abstract raw-term class-series factorization pattern of
(5.67)--(5.69), with no separate summability assumptions.  The regular
Definition-5.11 quotient is finite by the previously proved exact finite-code
theorem; its retained eligibility subtype and the one-root specialization are
therefore finite as well.  This finiteness only discharges `Summable`; it does
not provide the ambient-class inverse, identify the raw terms with the paper's
Penrose integrals, or prove (5.61). -/
theorem definition514CanonicalMarkedEquation569ActualClassAverageFactorization
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (retainedRawTerm : LabeledMolecule → ℝ)
    (retainedInvariant : Remark513PhysicalInvariant retainedRawTerm)
    (singleRawTerm :
      Definition514SingleRoot marked.molecule marked.previousLabels →
        LabeledMolecule → ℝ)
    (singleInvariant : ∀ root,
      Remark513PhysicalInvariant (singleRawTerm root)) :
    Summable (fun entry :
        Definition514CanonicalMarkedEquation569ActualClassFiber marked ↦
      ‖definition514CanonicalMarkedEquation569ActualClassFiberTerm marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant
        entry‖) ∧
      (∑' entry :
          Definition514CanonicalMarkedEquation569ActualClassFiber marked,
        definition514CanonicalMarkedEquation569ActualClassFiberTerm marked
          retainedRawTerm retainedInvariant singleRawTerm singleInvariant
          entry) =
        (∑' retained :
            Definition514Equation569EligibleRetainedClass parameters ell
              (definition514Equation569RetainedRootCount marked.molecule
                marked.previousLabels)
              (definition514Equation569NormalizedPreviousLabels
                marked.molecule marked.previousLabels),
          definition511FRemark513Average parameters ell
            (definition514Equation569RetainedRootCount marked.molecule
              marked.previousLabels)
            retainedRawTerm retainedInvariant retained.1) *
          ∏ root :
              Definition514SingleRoot marked.molecule marked.previousLabels,
            ∑' single : Definition511T parameters ell,
              definition511FRemark513Average parameters ell 1
                (singleRawTerm root) (singleInvariant root) single := by
  letI : Finite (Definition511F parameters ell
      (definition514Equation569RetainedRootCount marked.molecule
        marked.previousLabels)) := definition511F_finite
  letI : Finite (Definition511T parameters ell) := definition511F_finite
  exact
    definition514CanonicalMarkedEquation569ActualClassAverageFactorization_of_summable
      marked retainedRawTerm retainedInvariant singleRawTerm singleInvariant
      Summable.of_finite (fun _ => Summable.of_finite)

end

end Boltzmann.HardSphere
