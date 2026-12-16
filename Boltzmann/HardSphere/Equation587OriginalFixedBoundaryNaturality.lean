module

public import Boltzmann.HardSphere.Equation587OriginalBoundaryIndependence
public import Boltzmann.HardSphere.Equation587OriginalRecursiveWeightNaturality
public import Boltzmann.HardSphere.Equation587OriginalGluedNaturality
public import Boltzmann.HardSphere.Equation587OriginalWeightedFibers

/-!
# Full original section and fiber naturality with fixed boundary families

The actual edge-transport laws are retained. Contact-null independence
then compares the transported conventions with any specified target family.
Thus the existing whole source sums and complete actual fiber weights are
AE independent of representative sections, with no per-choice convention
left in the statement. Every original preimage and coefficient is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalFixedBoundaryNaturality
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalRecursiveChoices Equation587OriginalTreeRelabeling
open Equation587OriginalRecursiveWeightNaturality Equation587OriginalBoundaryIndependence
open Equation587OriginalGluedNaturality Equation587OriginalWeightedFibers
open scoped BigOperators
noncomputable section

variable {parameters : Proposition325Parameters} (first second : Sections parameters)
  (firstDeleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
    AllODeletedCMolecule ((first layer roots).choose c).1.data)
  (firstBoundary secondBoundary : ∀ roots (forest : Equation571InitialForestSummand roots),
    forest.Edge → InitialLinkBoundaryConvention)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- Actual original weights under the full section equivalence agree AE
for arbitrary specified boundary families on BOTH sides. Contact-null
propagation removes only equality-branch choices, not source multiplicity. -/
theorem ae_weight_section_fixed (layer : ℕ) (roots : Finset ℕ) (choice : SourceChoice first layer roots) :
    weight second (sectionDeletions first second firstDeleted) hd positive tau fA secondBoundary layer roots
        (sectionSourceChoiceEquiv first second layer roots choice).1 =ᵐ[volume]
      weight first firstDeleted hd positive tau fA firstBoundary layer roots choice.1 :=
  (ae_weight_boundary second (sectionDeletions first second firstDeleted) hd positive tau fA
    secondBoundary (transportedBoundaryFamily first second firstBoundary (Equiv.refl _) choice.1)
    layer roots (sectionSourceChoiceEquiv first second layer roots choice).1).trans
      (ae_weight_section first second firstDeleted (sectionDeletions first second firstDeleted)
        hd positive tau fA firstBoundary layer roots choice)

/-- The TWO EXISTING full original sourceSum functions agree AE, with the
specified global boundary families and the target deletion family derived
from the supplied source family. Every index still has coefficient one. -/
theorem ae_sourceSum_section_fixed (layer : ℕ) (roots : Finset ℕ) :
    sourceSum first firstDeleted hd positive tau fA firstBoundary layer roots =ᵐ[volume]
      sourceSum second (sectionDeletions first second firstDeleted) hd positive tau fA secondBoundary layer roots := by
  letI : Finite (SourceChoice first layer roots) := sourceChoice_finite first layer roots
  letI : Finite (SourceChoice second layer roots) := sourceChoice_finite second layer roots
  letI := Fintype.ofFinite (SourceChoice first layer roots)
  letI := Fintype.ofFinite (SourceChoice second layer roots)
  have all := ae_all_iff.mpr (fun choice : SourceChoice first layer roots =>
    ae_weight_section_fixed first second firstDeleted firstBoundary secondBoundary hd positive tau fA layer roots choice)
  filter_upwards [all] with phases same
  unfold sourceSum
  apply Fintype.sum_equiv (sectionSourceChoiceEquiv first second layer roots)
  intro choice
  exact (same choice).symm

/-- ONE original-H conull set compares every COMPLETE existing fiberWeight
for fixed global boundary families. Genuine glued-output preservation
restricts the actual index equivalence to each fiber; no fiber is reduced. -/
theorem ae_all_fiberWeights_section_fixed
    {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
    (terminalCap : H.card ≤ parameters.A ell.1) :
    ∀ᵐ phases : LabelConfiguration d H ∂volume,
      ∀ output : Proposition325SourceExactFRootFiber parameters ell H,
        fiberWeight first terminalCap firstDeleted firstBoundary hd positive tau fA output phases =
          fiberWeight second terminalCap (sectionDeletions first second firstDeleted)
            secondBoundary hd positive tau fA output phases := by
  letI : Finite (SourceChoice first ell.1 H) := sourceChoice_finite first ell.1 H
  have all := ae_all_iff.mpr (fun choice : SourceChoice first ell.1 H =>
    ae_weight_section_fixed first second firstDeleted firstBoundary secondBoundary hd positive tau fA ell.1 H choice)
  filter_upwards [all] with phases same
  intro output
  unfold fiberWeight
  apply Finset.sum_equiv (sectionSourceChoiceEquiv first second ell.1 H)
  · intro choice
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (congrArg (fun value => value = output)
      (glued_section first second choice terminalCap)).symm.to_iff
  · intro choice _
    exact (same choice).symm

end
end Boltzmann.HardSphere.Equation587OriginalFixedBoundaryNaturality
