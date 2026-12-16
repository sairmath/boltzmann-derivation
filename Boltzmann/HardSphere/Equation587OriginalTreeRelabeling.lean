module

public import Boltzmann.HardSphere.Equation587OriginalRootRelabeling
public import Boltzmann.HardSphere.Equation587OriginalChoiceNaturality
public import Boltzmann.HardSphere.Equation587OriginalRecursiveChoices
public import Boltzmann.HardSphere.Section5InitialForestRelabeling
public import Boltzmann.HardSphere.Equation571InitialForestUniqueness

/-!
# Recursive transport through actual incoming root carriers

The literal forest map is a bijection on full-support forests. At every
positive layer the original class/subset bijection supplies its actual
incoming-label correspondence to the lower recursive map. This constructs
an equivalence of the ENTIRE dependent trees. Complete initial-link pair
transport preserves and reflects the original first-forest realization
condition, restricting this to the entire original SourceChoice carrier.
No weight law is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalTreeRelabeling
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalRootRelabeling Section5InitialForestRelabeling
open Equation587OriginalChoiceNaturality
noncomputable section

private theorem forest_inverse {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (forest : Equation571InitialForestSummand roots) :
    relabelForest (relabelForest forest names) names.symm = forest := by
  apply Equation571InitialForestSummand.pairs_injective
  change (forest.pairs.image (Sym2.map names)).image (Sym2.map names.symm) = forest.pairs
  have maps : (Sym2.map names.symm ∘ Sym2.map names) = id := by
    funext pair
    simp only [Function.comp_apply, Sym2.map_map, Equiv.symm_apply_apply, Sym2.map_id']
  rw [Finset.image_image, maps, Finset.image_id]

/-- Actual unordered-pair relabeling gives a bijection of the full literal
forest carriers, preserving the forest and full-support conditions. -/
def forestEquiv {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) :
    Equation571InitialForestSummand roots ≃ Equation571InitialForestSummand targetRoots where
  toFun forest := relabelForest forest names
  invFun forest := relabelForest forest names.symm
  left_inv := forest_inverse names
  right_inv := forest_inverse names.symm

variable {parameters : Proposition325Parameters} (first second : Sections parameters)

/-- Equivalence of all original dependent source trees across arbitrary
sections and specified root correspondences. Every lower carrier is the
ACTUAL incoming-root image of its selected upper class/subset choice. -/
def treeEquiv : (layer : ℕ) → {roots targetRoots : Finset ℕ} →
    ({label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) →
      Tree first layer roots ≃ Tree second layer targetRoots
  | 0, _, _, names => forestEquiv names
  | layer + 1, roots, targetRoots, names =>
      Equiv.sigmaCongr (rootChoiceEquiv (first (layer + 1) roots) (second (layer + 1) targetRoots) names)
        (fun choice => treeEquiv layer
          (choicePreviousEquiv (first (layer + 1) roots) (second (layer + 1) targetRoots) names choice))

/-- The recursive map's upper class is the proved original root-class
image. Lower recursion never alters this selected upper class. -/
theorem treeEquiv_top_class (layer : ℕ) {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (tree : Tree first (layer + 1) roots) :
    (treeEquiv first second (layer + 1) names tree).1.1 = rootClassEquiv names tree.1.1 := rfl

/-- Full bottom-forest realization is preserved and reflected through the
ENTIRE recursive map. At the bottom, every actual initial-link pair is
transported by the same upper molecule/selected-line correspondence. -/
theorem treeEquiv_realizesFirst_iff : ∀ (layer : ℕ) {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots})
    (tree : Tree first layer roots),
    RealizesFirst second (treeEquiv first second layer names tree) ↔ RealizesFirst first tree
  | 0, _, _, _, _ => Iff.rfl
  | 1, roots, targetRoots, names, tree =>
      choice_forest_realizes_iff (first 1 roots) (second 1 targetRoots) names tree.1 tree.2
  | layer + 2, roots, targetRoots, names, tree =>
      treeEquiv_realizesFirst_iff (layer + 1)
        (choicePreviousEquiv (first (layer + 2) roots) (second (layer + 2) targetRoots) names tree.1) tree.2

/-- The actual complete original recursive class/subset/forest carriers
are equivalent across sections and specified root-label correspondences.
All original conditions are retained; no new quotient or domain cut occurs. -/
def sourceChoiceEquiv (layer : ℕ) {roots targetRoots : Finset ℕ}
    (names : {label : ℕ // label ∈ roots} ≃ {label : ℕ // label ∈ targetRoots}) :
    SourceChoice first layer roots ≃ SourceChoice second layer targetRoots :=
  (treeEquiv first second layer names).subtypeEquiv
    (fun tree => (treeEquiv_realizesFirst_iff first second layer names tree).symm)

/-- In particular, any two representative sections give bijective FULL
original source-choice carriers on the same literal terminal root set. -/
def sectionSourceChoiceEquiv (layer : ℕ) (roots : Finset ℕ) :
    SourceChoice first layer roots ≃ SourceChoice second layer roots :=
  sourceChoiceEquiv first second layer (Equiv.refl _)

end
end Boltzmann.HardSphere.Equation587OriginalTreeRelabeling
