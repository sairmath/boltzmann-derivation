module

public import Boltzmann.HardSphere.Equation587OriginalTreeRelabeling
public import Boltzmann.HardSphere.Equation587OriginalChoiceCoordinates

/-!
# Actual leaf boundary data of the original recursive mixed weight

Read the original leaf, transport its edgewise boundary convention through
the actual recursive forest map, and expose the same original nested weight
with that leaf convention as an argument. The readback theorem identifies
this function with the existing original weight for every supplied family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalTreeBoundaryWeight
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalChoiceNaturality Equation587OriginalTreeRelabeling
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters} (selectors : Sections parameters)

/-- The actual initial label carrier read from the original tree leaf. -/
def leafRoots : {layer : ℕ} → {roots : Finset ℕ} → Tree selectors layer roots → Finset ℕ
  | 0, roots, _ => roots
  | _ + 1, _, tree => leafRoots tree.2

/-- The SAME original full-support forest leaf. -/
def leafForest : {layer : ℕ} → {roots : Finset ℕ} → (tree : Tree selectors layer roots) →
    Equation571InitialForestSummand (leafRoots selectors tree)
  | 0, _, tree => tree
  | _ + 1, _, tree => leafForest tree.2

/-- Read the supplied edgewise convention at the actual original leaf. -/
def leafBoundary (boundaries : ∀ roots (forest : Equation571InitialForestSummand roots),
    forest.Edge → InitialLinkBoundaryConvention)
    {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots) :
    (leafForest selectors tree).Edge → InitialLinkBoundaryConvention :=
  boundaries (leafRoots selectors tree) (leafForest selectors tree)

variable (first second : Sections parameters)

/-- Transport every original leaf edge convention through the SAME
recursive class/subset maps and the actual forest edge equivalence. -/
def transportBoundary : ∀ {layer : ℕ} {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (tree : Tree first layer roots),
    ((leafForest first tree).Edge → InitialLinkBoundaryConvention) →
      (leafForest second (treeEquiv first second layer names tree)).Edge → InitialLinkBoundaryConvention
  | 0, _, _, names, tree, boundary => Section5InitialForestRelabeling.relabelBoundary tree names boundary
  | layer + 1, roots, targetRoots, names, tree, boundary =>
      transportBoundary
        (choicePreviousEquiv (first (layer + 1) roots) (second (layer + 1) targetRoots) names tree.1)
        tree.2 boundary

variable (deleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
    AllODeletedCMolecule ((selectors layer roots).choose c).1.data)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- The original complete nested mixed weight with its actual leaf
boundary supplied directly. Every original step and joint prior remains. -/
def localWeight : (layer : ℕ) → (roots : Finset ℕ) → (tree : Tree selectors layer roots) →
    ((leafForest selectors tree).Edge → InitialLinkBoundaryConvention) → LabelConfiguration d roots → ℝ
  | 0, _, forest, boundary =>
      Section5GeometricCSourceWeight.initialForestInput forest epsilon fA boundary
  | layer + 1, roots, tree, boundary =>
      let selected := (selectors (layer + 1) roots).choose tree.1.1
      let literal := (choiceLiteralEquiv (selectors (layer + 1) roots) tree.1).2
      Section5GeometricMixedSourceWeight.sourceStep selected.1 (deleted (layer + 1) roots tree.1.1)
        literal.1 roots literal.2.1 (definition57ExactFAtRoot_rootLabelSet_eq selected)
        hd positive tau (fA ((layer : ℝ≥0) * tau.1))
        (localWeight layer literal.1 tree.2 boundary)

variable (boundaries : ∀ roots (forest : Equation571InitialForestSummand roots),
  forest.Edge → InitialLinkBoundaryConvention)

/-- Exact pointwise readback to the EXISTING original recursive weight;
the direct leaf argument adds no new physical or analytic assumption. -/
theorem localWeight_readback : ∀ (layer : ℕ) (roots : Finset ℕ) (tree : Tree selectors layer roots),
    localWeight selectors deleted hd positive tau fA layer roots tree (leafBoundary selectors boundaries tree) =
      weight selectors deleted hd positive tau fA boundaries layer roots tree
  | 0, _, _ => rfl
  | layer + 1, roots, tree => by
      let selected := (selectors (layer + 1) roots).choose tree.1.1
      let literal := (choiceLiteralEquiv (selectors (layer + 1) roots) tree.1).2
      let step := fun prior : LabelConfiguration d literal.1 → ℝ =>
        Section5GeometricMixedSourceWeight.sourceStep selected.1 (deleted (layer + 1) roots tree.1.1)
          literal.1 roots literal.2.1 (definition57ExactFAtRoot_rootLabelSet_eq selected)
          hd positive tau (fA ((layer : ℝ≥0) * tau.1)) prior
      change step (localWeight selectors deleted hd positive tau fA layer literal.1 tree.2
        (leafBoundary selectors boundaries tree.2)) =
        step (weight selectors deleted hd positive tau fA boundaries layer literal.1 tree.2)
      exact congrArg step (localWeight_readback layer literal.1 tree.2)

private abbrev ForestIndex := Σ roots : Finset ℕ, Equation571InitialForestSummand roots

/-- A complete original boundary family containing the specified ACTUAL
leaf convention. It is constructed data for reading the existing weight. -/
def replaceLeafBoundary {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
    (boundary : (leafForest selectors tree).Edge → InitialLinkBoundaryConvention) :
    ∀ carrier (forest : Equation571InitialForestSummand carrier), forest.Edge → InitialLinkBoundaryConvention :=
  fun carrier forest => Function.update
    (fun index : ForestIndex => boundaries index.1 index.2)
    ⟨leafRoots selectors tree, leafForest selectors tree⟩ boundary ⟨carrier, forest⟩

/-- The existing family reader obtains exactly the specified edgewise
convention at the actual leaf, with no convention equality as a premise. -/
theorem replaceLeafBoundary_read {layer : ℕ} {roots : Finset ℕ} (tree : Tree selectors layer roots)
    (boundary : (leafForest selectors tree).Edge → InitialLinkBoundaryConvention) :
    leafBoundary selectors (replaceLeafBoundary selectors boundaries tree boundary) tree = boundary := by
  change Function.update (fun index : ForestIndex => boundaries index.1 index.2)
    ⟨leafRoots selectors tree, leafForest selectors tree⟩ boundary
    ⟨leafRoots selectors tree, leafForest selectors tree⟩ = boundary
  exact Function.update_self _ _ _

end
end Boltzmann.HardSphere.Equation587OriginalTreeBoundaryWeight
