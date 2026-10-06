module

public import Boltzmann.HardSphere.Definition514CanonicalAllocationLabelOrder
public import Boltzmann.HardSphere.Definition514MarkedPenroseRawTermProvenance

/-!
# Marked covariance of the actual canonical retained allocation

Definition 5.7(2c), printed p. 41, and Proposition 5.16, printed pp. 53--54,
use order-preserving relabeling in (5.15) and (5.64)--(5.69). The increasing
canonical allocation already has the required complete-data relabeling.
This file also transports its actual previous-label marking, using the
existing line-image definition and its proved membership equivalence.

The wrapper stores the actual allocated retained molecule and actual
allocated previous-label set. Only its exact-root predicate is transported
along the stored root-set equality, so source and target have the SAME
literal root carrier. No molecule, line, label, or marking is cast or
replaced by a cardinality-equivalent object.

The resulting original marked order-preserving isomorphism gives covariance
of the actual unchecked equation-(5.42) weight. Carrier-exact equation (5.15),
the explicit cross-carrier coherent cumulant, and source integrability remain
arguments. This is not invariance under the coarse class relation or an
arbitrary nonroot permutation, and it does not identify an orbit average
with a selected raw term. The separate single-root renaming covariance and
the full equation-(5.61) sum identity are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The actual allocated retained molecule, with its actual transported
previous-label set, at the source representative's original literal roots.
Only the exact-root proposition uses the stored root equality. -/
def definition514Equation561AllocatedRetainedMarkedComponent
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514MarkedExactFAtRoot parameters ell
      realization.retainedRepresentative.rootLabels where
  molecule := ⟨definition514Equation561AllocatedRetainedMolecule realization, by
    exact (congrArg (fun roots : Finset ℕ =>
      Definition57ExactIsFRepresentativeAtRoot parameters ell roots
        (definition514Equation561AllocatedRetainedMolecule realization))
      realization.retainedRootLabels_eq).mpr
        (definition514Equation561AllocatedRetainedMolecule_exact realization)⟩
  previousLabels := definition514Equation561AllocatedPreviousLabels realization
  previousLabels_subset :=
    definition514Equation561AllocatedPreviousLabels_subset realization

/-- The wrapper's underlying labeled molecule is literally the already
constructed allocated retained molecule, with all five carriers unchanged. -/
theorem definition514Equation561AllocatedRetainedMarkedComponent_molecule
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AllocatedRetainedMarkedComponent realization).molecule.1 =
      definition514Equation561AllocatedRetainedMolecule realization := rfl

/-- The marking is the existing image of the source previous-line set under
the allocated labeling, not an independently chosen equicardinal marking. -/
theorem definition514Equation561AllocatedRetainedMarkedComponent_previousLabels
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561AllocatedRetainedMarkedComponent realization).previousLabels =
      definition514Equation561AllocatedPreviousLabels realization := rfl

/-- The increasing canonical retained allocation is an ORIGINAL marked
order-preserving isomorphism. Its complete molecule-data isomorphism is the
existing identity; its marking law follows from the actual line-image map. -/
def definition514Equation561CanonicalAllocatedRetainedMarkedOrderIso
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
      realization
    Definition514MarkedOrderPreservingIso ordered.retainedRepresentative.marked
      (definition514Equation561AllocatedRetainedMarkedComponent ordered) := by
  let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
    realization
  let relabeling :=
    definition514Equation561CanonicalRetainedOrderPreservingRelabeling choice realization
  refine {
    markedIso := {
      moleculeIso := {
        dataIso := relabeling.dataIso
        rootLabel_map := relabeling.rootLabel_map }
      previous_mem_map := ?_ }
    order_within_component := relabeling.order_within_component }
  intro line
  exact definition514Equation561AllocatedPreviousLabels_mem_iff ordered line

/-- The actual raw marked weight of the allocated retained component equals
that of its normalized source, under the explicit equation-(5.15), coherent
cumulant, and source-integrability premises. No orbit constancy is used. -/
theorem definition514Equation561CanonicalAllocatedRetainedUncheckedWeight_eq
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice))
    {d : ℕ} {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (sourceIntegrable :
      let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
        realization
      Definition514MarkedEquation542Integrable penrose
        ordered.retainedRepresentative.marked fA
        (cumulant.value ordered.retainedRepresentative.marked.previousLabels))
    (z : Definition514RootLabelConfiguration d
      (definition514Equation561OrderPreservingIndependentRHSRealization
        realization).retainedRepresentative.rootLabels) :
    let ordered := definition514Equation561OrderPreservingIndependentRHSRealization
      realization
    let target := definition514Equation561AllocatedRetainedMarkedComponent ordered
    definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
        (cumulant.value target.previousLabels) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose
        ordered.retainedRepresentative.marked epsilon fA
        (cumulant.value ordered.retainedRepresentative.marked.previousLabels) z := by
  exact definition514MarkedEquation542UncheckedPenroseWeight_natural
    (definition514Equation561CanonicalAllocatedRetainedMarkedOrderIso choice realization)
    equation515 epsilon fA cumulant sourceIntegrable z

end

end Boltzmann.HardSphere
