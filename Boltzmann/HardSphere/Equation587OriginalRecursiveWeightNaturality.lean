module

public import Boltzmann.HardSphere.Equation587OriginalTreeBoundaryWeight
public import Boltzmann.HardSphere.Equation587OriginalChoiceWeight
public import Boltzmann.HardSphere.Equation587OriginalClassDeletion

/-!
# Complete original recursive weight transport with actual leaf conventions

Propagate the full lower prior through each actual mixed source step.
Transport the original leaf convention through the actual forest edge map,
then read both sides as the existing original weight. A finite reindexing
retains every original source choice and its coefficient one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalRecursiveWeightNaturality
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalChoiceNaturality Equation587OriginalChoiceCoordinates
open Equation587OriginalTreeRelabeling Equation587OriginalTreeBoundaryWeight
open scoped NNReal BigOperators
noncomputable section

variable {parameters : Proposition325Parameters} (first second : Sections parameters)
  (firstDeleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
    AllODeletedCMolecule ((first layer roots).choose c).1.data)
  (secondDeleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
    AllODeletedCMolecule ((second layer roots).choose c).1.data)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- Complete nested-weight naturality under the actual recursive tree
bijection. The whole lower integral is propagated at each step, and the
leaf conventions follow their actual edge equivalence. -/
theorem ae_localWeight_transport : ∀ (layer : ℕ) {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (tree : Tree first layer roots)
    (boundary : (leafForest first tree).Edge → InitialLinkBoundaryConvention),
    localWeight second secondDeleted hd positive tau fA layer targetRoots
        (treeEquiv first second layer names tree) (transportBoundary first second names tree boundary) =ᵐ[volume]
      localWeight first firstDeleted hd positive tau fA layer roots tree boundary ∘ pullback names
  | 0, _, _, names, tree, boundary =>
      Filter.Eventually.of_forall (fun phases =>
        Section5InitialForestRelabeling.initialForestInput_relabel tree names epsilon fA boundary phases)
  | layer + 1, roots, targetRoots, names, tree, boundary => by
      let targetChoice := Equation587OriginalRootRelabeling.rootChoiceEquiv
        (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1
      let previousNames := choicePreviousEquiv
        (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1
      let oldPrevious := (choiceLiteralEquiv (first (layer + 1) roots) tree.1).2
      let newPrevious := (choiceLiteralEquiv (second (layer + 1) targetRoots) targetChoice).2
      let prior := localWeight first firstDeleted hd positive tau fA layer oldPrevious.1 tree.2 boundary
      let targetPrior := localWeight second secondDeleted hd positive tau fA layer newPrevious.1
        (treeEquiv first second layer previousNames tree.2)
        (transportBoundary first second previousNames tree.2 boundary)
      have lower : targetPrior =ᵐ[volume] prior ∘ pullback previousNames :=
        ae_localWeight_transport layer previousNames tree.2 boundary
      have propagated := Section5GeometricSourceAEPropagation.ae_sourceStep_prior
        ((second (layer + 1) targetRoots).choose targetChoice.1).1
        (secondDeleted (layer + 1) targetRoots targetChoice.1) newPrevious.1 targetRoots newPrevious.2.1
        (definition57ExactFAtRoot_rootLabelSet_eq ((second (layer + 1) targetRoots).choose targetChoice.1))
        hd positive tau targetPrior (prior ∘ pullback previousNames) lower
      have natural := Equation587OriginalChoiceWeight.ae_sourceStep
        (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1
        (firstDeleted (layer + 1) roots tree.1.1) (secondDeleted (layer + 1) targetRoots targetChoice.1)
        hd positive tau
      filter_upwards [propagated, natural] with phases previousEq stepEq
      exact (previousEq (fA ((layer : ℝ≥0) * tau.1))).trans
        (stepEq (fA ((layer : ℝ≥0) * tau.1)) prior)

variable (boundaries : ∀ roots (forest : Equation571InitialForestSummand roots),
  forest.Edge → InitialLinkBoundaryConvention)

/-- The actual transported convention at the mapped tree's original leaf,
stored as a complete boundary family for the existing weight reader. -/
def transportedBoundaryFamily {layer : ℕ} {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (tree : Tree first layer roots) :
    ∀ carrier (forest : Equation571InitialForestSummand carrier), forest.Edge → InitialLinkBoundaryConvention :=
  replaceLeafBoundary second boundaries (treeEquiv first second layer names tree)
    (transportBoundary first second names tree (leafBoundary first boundaries tree))

/-- The EXISTING original recursive weights agree AE after complete
source-choice transport and actual edgewise boundary transport. Neither
weight equality nor boundary invariance is an assumed premise. -/
theorem ae_weight_transport (layer : ℕ) {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (tree : Tree first layer roots) :
    weight second secondDeleted hd positive tau fA (transportedBoundaryFamily first second boundaries names tree)
        layer targetRoots (treeEquiv first second layer names tree) =ᵐ[volume]
      weight first firstDeleted hd positive tau fA boundaries layer roots tree ∘ pullback names := by
  let mapped := treeEquiv first second layer names tree
  let boundary := transportBoundary first second names tree (leafBoundary first boundaries tree)
  have targetRead := localWeight_readback second secondDeleted hd positive tau fA
    (transportedBoundaryFamily first second boundaries names tree) layer targetRoots mapped
  have boundaryRead := replaceLeafBoundary_read second boundaries mapped boundary
  have targetEq :
      weight second secondDeleted hd positive tau fA (transportedBoundaryFamily first second boundaries names tree)
          layer targetRoots mapped = localWeight second secondDeleted hd positive tau fA layer targetRoots mapped boundary :=
    targetRead.symm.trans (congrArg (localWeight second secondDeleted hd positive tau fA layer targetRoots mapped) boundaryRead)
  have sourceRead := localWeight_readback first firstDeleted hd positive tau fA boundaries layer roots tree
  have targetAE :
      weight second secondDeleted hd positive tau fA (transportedBoundaryFamily first second boundaries names tree)
          layer targetRoots mapped =ᵐ[volume]
        localWeight second secondDeleted hd positive tau fA layer targetRoots mapped boundary :=
    Filter.Eventually.of_forall (congrFun targetEq)
  exact targetAE.trans
    ((ae_localWeight_transport first second firstDeleted secondDeleted hd positive tau fA layer names tree
      (leafBoundary first boundaries tree)).trans
        (Filter.Eventually.of_forall (fun phases => congrFun sourceRead (pullback names phases))))

/-- Actual section change on the FULL original source carrier gives the
weight identity on the SAME terminal H, with all original conventions
transported along the corresponding actual forest edges. -/
theorem ae_weight_section (layer : ℕ) (roots : Finset ℕ) (choice : SourceChoice first layer roots) :
    weight second secondDeleted hd positive tau fA
        (transportedBoundaryFamily first second boundaries (Equiv.refl _) choice.1)
        layer roots (sectionSourceChoiceEquiv first second layer roots choice).1 =ᵐ[volume]
      weight first firstDeleted hd positive tau fA boundaries layer roots choice.1 :=
  ae_weight_transport first second firstDeleted secondDeleted hd positive tau fA boundaries layer (Equiv.refl _) choice.1

/-- Sum over the full NEW original source carrier, carrying each old
source's actual edge conventions through the proved inverse correspondence.
Every new source index still has coefficient one. -/
def reindexedSourceSum (layer : ℕ) (roots : Finset ℕ) (phases : LabelConfiguration d roots) : ℝ :=
  letI : Finite (SourceChoice second layer roots) := sourceChoice_finite second layer roots
  letI := Fintype.ofFinite (SourceChoice second layer roots)
  ∑ target : SourceChoice second layer roots,
    weight second secondDeleted hd positive tau fA
      (transportedBoundaryFamily first second boundaries (Equiv.refl _)
        ((sectionSourceChoiceEquiv first second layer roots).symm target).1)
      layer roots target.1 phases

/-- Complete finite-source reindexing with actual transported boundary
data. ONE conull set covers the entire sum; no source fiber is collapsed
and no arbitrary boundary family is declared label invariant. -/
theorem ae_sourceSum_reindex (layer : ℕ) (roots : Finset ℕ) :
    sourceSum first firstDeleted hd positive tau fA boundaries layer roots =ᵐ[volume]
      reindexedSourceSum first second secondDeleted hd positive tau fA boundaries layer roots := by
  letI : Finite (SourceChoice first layer roots) := sourceChoice_finite first layer roots
  letI : Finite (SourceChoice second layer roots) := sourceChoice_finite second layer roots
  letI := Fintype.ofFinite (SourceChoice first layer roots)
  letI := Fintype.ofFinite (SourceChoice second layer roots)
  have all := ae_all_iff.mpr (fun choice : SourceChoice first layer roots =>
    ae_weight_section first second firstDeleted secondDeleted hd positive tau fA boundaries layer roots choice)
  filter_upwards [all] with phases same
  unfold sourceSum reindexedSourceSum
  apply Fintype.sum_equiv (sectionSourceChoiceEquiv first second layer roots)
  intro choice
  simpa only [Equiv.symm_apply_apply] using (same choice).symm

/-- Derive every new section's actual deletion from the SAME supplied
original class family. Its existence on the unrestricted domain remains
the original explicit obligation, not a newly asserted theorem. -/
def sectionDeletions (layer : ℕ) (roots : Finset ℕ)
    (c : Definition511FAtRoot (layerCaps parameters layer) layer roots) :
    AllODeletedCMolecule ((second layer roots).choose c).1.data :=
  Equation587OriginalClassDeletion.representativeDeletion (first layer roots) (firstDeleted layer roots)
    ((second layer roots).choose c)

/-- Full original finite-sum reindexing needs only the ORIGINAL supplied
deletion family; the new section's family and all queried edge conventions
are constructed internally from the original data. -/
theorem ae_sourceSum_reindex_fromOriginalFamily (layer : ℕ) (roots : Finset ℕ) :
    sourceSum first firstDeleted hd positive tau fA boundaries layer roots =ᵐ[volume]
      reindexedSourceSum first second (sectionDeletions first second firstDeleted)
        hd positive tau fA boundaries layer roots :=
  ae_sourceSum_reindex first second firstDeleted (sectionDeletions first second firstDeleted)
    hd positive tau fA boundaries layer roots

end
end Boltzmann.HardSphere.Equation587OriginalRecursiveWeightNaturality
