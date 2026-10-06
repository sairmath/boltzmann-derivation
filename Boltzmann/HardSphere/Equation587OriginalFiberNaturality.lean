module

public import Boltzmann.HardSphere.Equation587OriginalGluedNaturality
public import Boltzmann.HardSphere.Equation587OriginalWeightedFibers
public import Boltzmann.HardSphere.Equation587OriginalRecursiveWeightNaturality

/-!
# Actual glued fibers under the complete original source equivalence

The genuine glued-output law restricts the full source equivalence to
EVERY actual fiber and proves section independence of its finite image.
Complete fiber weights are reindexed on one common conull set, with the
actual transported edge conventions and the deletion family derived from
the supplied original family. No fiber is collapsed to a target term.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalFiberNaturality
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation587OriginalTreeRelabeling Equation587OriginalGluedNaturality
open Equation587OriginalWeightedFibers Equation587OriginalRecursiveWeightNaturality
open scoped BigOperators
noncomputable section

variable {parameters : Proposition325Parameters} (first second : Sections parameters)
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (terminalCap : H.card ≤ parameters.A ell.1)

/-- The finite image of genuine glued outputs is independent of the
representative sections. This does not assert full target coverage. -/
theorem outputs_section : outputs second terminalCap = outputs first terminalCap := by
  ext output
  constructor
  · intro present
    obtain ⟨choice, _, equal⟩ := Finset.mem_image.mp present
    let original := (sectionSourceChoiceEquiv first second ell.1 H).symm choice
    refine Finset.mem_image.mpr ⟨original, Finset.mem_univ _, ?_⟩
    have same := (glued_section first second original terminalCap).symm
    have mapped : glued first terminalCap original = glued second terminalCap choice := by
      simpa only [original, Equiv.apply_symm_apply] using same
    exact mapped.trans equal
  · intro present
    obtain ⟨choice, _, equal⟩ := Finset.mem_image.mp present
    exact Finset.mem_image.mpr
      ⟨sectionSourceChoiceEquiv first second ell.1 H choice, Finset.mem_univ _,
        (glued_section first second choice terminalCap).trans equal⟩

/-- Restrict the SAME full recursive equivalence to all original indices
in a specified actual glued fiber, including any multiplicity. -/
def fiberEquiv (output : Proposition325SourceExactFRootFiber parameters ell H) :
    {choice // choice ∈ fiber first terminalCap output} ≃
      {choice // choice ∈ fiber second terminalCap output} :=
  (sectionSourceChoiceEquiv first second ell.1 H).subtypeEquiv (fun choice => by
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (congrArg (fun value => value = output)
      (glued_section first second choice terminalCap)).symm.to_iff)

variable (firstDeleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
    AllODeletedCMolecule ((first layer roots).choose c).1.data)
  (boundaries : ∀ roots (leaf : Equation571InitialForestSummand roots),
    leaf.Edge → InitialLinkBoundaryConvention)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- Every target fiber index carries the actual conventions of its unique
old preimage. The target deletion family comes from the old supplied one. -/
def reindexedFiberWeight (output : Proposition325SourceExactFRootFiber parameters ell H)
    (phases : LabelConfiguration d H) : ℝ :=
  ∑ choice ∈ fiber second terminalCap output,
    weight second (sectionDeletions first second firstDeleted) hd positive tau fA
      (transportedBoundaryFamily first second boundaries (Equiv.refl _)
        ((sectionSourceChoiceEquiv first second ell.1 H).symm choice).1)
      ell.1 H choice.1 phases

/-- One original-H conull set reindexes every COMPLETE actual fiber.
Only finite source choices are used; no target countability, within-fiber
weight equality, single-term contribution or vanishing premise is needed. -/
theorem ae_all_fiberWeights_reindex :
    ∀ᵐ phases : LabelConfiguration d H ∂volume,
      ∀ output : Proposition325SourceExactFRootFiber parameters ell H,
        fiberWeight first terminalCap firstDeleted boundaries hd positive tau fA output phases =
          reindexedFiberWeight first second terminalCap firstDeleted boundaries hd positive tau fA output phases := by
  letI : Finite (SourceChoice first ell.1 H) := sourceChoice_finite first ell.1 H
  have all := ae_all_iff.mpr (fun choice : SourceChoice first ell.1 H =>
    ae_weight_section first second firstDeleted (sectionDeletions first second firstDeleted)
      hd positive tau fA boundaries ell.1 H choice)
  filter_upwards [all] with phases same
  intro output
  unfold fiberWeight reindexedFiberWeight
  apply Finset.sum_equiv (sectionSourceChoiceEquiv first second ell.1 H)
  · intro choice
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (congrArg (fun value => value = output)
      (glued_section first second choice terminalCap)).symm.to_iff
  · intro choice _
    simpa only [Equiv.symm_apply_apply] using (same choice).symm

end
end Boltzmann.HardSphere.Equation587OriginalFiberNaturality
