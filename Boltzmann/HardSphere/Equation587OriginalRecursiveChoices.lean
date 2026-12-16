module

public import Boltzmann.HardSphere.Equation587OriginalClassSections
public import Boltzmann.HardSphere.Section5GeometricMixedSourceWeight

/-!
# Finite dependent original source choices and their actual nested weight

Iterate the original Definition-5.11 class/previous-subset choice, retaining
the numerical incoming root carrier at each step. At zero choose the literal
forest; its full realization on the actual first piece is an explicit source
condition. No new quotient or consumed-free restriction is introduced.

The finite sum below uses coefficient ONE for every such source choice and
the genuine mixed marked operator and nonroot integral. Independence of the
representative section, construction of the glued map on these choices,
and its actual weighted fiber total are separate unproved obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalRecursiveChoices
open Classical Boltzmann.Molecule
open Equation587OriginalClassSections
open scoped NNReal BigOperators
noncomputable section

/-- The original cap pair at the displayed absolute layer. -/
def layerCaps (parameters : Proposition325Parameters) (layer : ℕ) : Definition57Parameters :=
  ⟨parameters.Lambda layer, parameters.Gamma⟩

/-- Representative choices for ALL existing root-fiber classes at each
layer. This is a section of the original quotients, not a new source relation. -/
def Sections (parameters : Proposition325Parameters) :=
  ∀ layer roots, RepresentativeSection (layerCaps parameters layer) layer roots

/-- The original quotients always supply a representative family. -/
def outSections (parameters : Proposition325Parameters) : Sections parameters :=
  fun layer roots => outSection (layerCaps parameters layer) layer roots

variable {parameters : Proposition325Parameters}

/-- The dependent source-choice carrier before first-forest realization.
Every original class and admissible previous-line subset is retained, and
the next lower choice uses its ACTUAL previous-label image as root carrier. -/
def Tree (selectors : Sections parameters) : ℕ → Finset ℕ → Type
  | 0, roots => Equation571InitialForestSummand roots
  | layer + 1, roots =>
      Σ choice : Choice (selectors (layer + 1) roots),
        Tree selectors layer ((choiceLiteralEquiv (selectors (layer + 1) roots) choice).2.1)

/-- Keep the original literal-forest realization at the bottom step. No
restriction on fixed ends or intermediate label kernels is imposed. -/
def RealizesFirst (selectors : Sections parameters) :
    {layer : ℕ} → {roots : Finset ℕ} → Tree selectors layer roots → Prop
  | 0, _, _ => True
  | 1, roots, tree => tree.2.Realizes ((selectors 1 roots).choose tree.1.1).1
  | layer + 2, _, tree => RealizesFirst selectors (layer := layer + 1) tree.2

/-- Original dependent choices with their actual bottom literal forest.
This is a subtype of source conditions, not a quotient by glued outputs. -/
def SourceChoice (selectors : Sections parameters) (layer : ℕ) (roots : Finset ℕ) :=
  {tree : Tree selectors layer roots // RealizesFirst selectors tree}

private theorem forest_finite (roots : Finset ℕ) : Finite (Equation571InitialForestSummand roots) := by
  apply Finite.of_injective (fun forest : Equation571InitialForestSummand roots => forest.pairs)
  intro first second equal
  cases first
  cases second
  cases equal
  rfl

/-- The ENTIRE dependent source carrier is finite for every fixed layer
and root set. No glued-target finiteness or forward-map property is assumed. -/
theorem tree_finite (selectors : Sections parameters) (layer : ℕ) (roots : Finset ℕ) :
    Finite (Tree selectors layer roots) := by
  induction layer generalizing roots with
  | zero => exact forest_finite roots
  | succ layer ih =>
      letI : Finite (Choice (selectors (layer + 1) roots)) := choice_finite _
      letI (previous : Finset ℕ) : Finite (Tree selectors layer previous) := ih previous
      unfold Tree
      infer_instance

/-- The original first-forest condition retains a finite actual source sum. -/
theorem sourceChoice_finite (selectors : Sections parameters) (layer : ℕ) (roots : Finset ℕ) :
    Finite (SourceChoice selectors layer roots) := by
  letI : Finite (Tree selectors layer roots) := tree_finite selectors layer roots
  unfold SourceChoice
  infer_instance

/-- Actual ordered mixed source weight on the original dependent choices.
The complete lower integral is the joint prior of the next marked input.
The source's deletion, original one-particle factors, nonroot volume and
epsilon factor are retained at every stage. -/
def weight (selectors : Sections parameters)
    (deleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
      AllODeletedCMolecule ((selectors layer roots).choose c).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundary : ∀ roots (forest : Equation571InitialForestSummand roots),
      forest.Edge → InitialLinkBoundaryConvention) :
    (layer : ℕ) → (roots : Finset ℕ) → Tree selectors layer roots → LabelConfiguration d roots → ℝ
  | 0, roots, forest =>
      Section5GeometricCSourceWeight.initialForestInput forest epsilon fA (boundary roots forest)
  | layer + 1, roots, tree =>
      let selected := (selectors (layer + 1) roots).choose tree.1.1
      let literal := (choiceLiteralEquiv (selectors (layer + 1) roots) tree.1).2
      Section5GeometricMixedSourceWeight.sourceStep selected.1 (deleted (layer + 1) roots tree.1.1)
        literal.1 roots literal.2.1 (definition57ExactFAtRoot_rootLabelSet_eq selected)
        hd positive tau (fA ((layer : ℝ≥0) * tau.1))
        (weight selectors deleted hd positive tau fA boundary layer literal.1 tree.2)

/-- Finite original source sum, one contribution per original dependent
class/subset/forest choice. No fiber multiplicity is cancelled or replaced. -/
def sourceSum (selectors : Sections parameters)
    (deleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
      AllODeletedCMolecule ((selectors layer roots).choose c).1.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (boundary : ∀ roots (forest : Equation571InitialForestSummand roots),
      forest.Edge → InitialLinkBoundaryConvention)
    (layer : ℕ) (roots : Finset ℕ) (phases : LabelConfiguration d roots) : ℝ :=
  letI : Finite (SourceChoice selectors layer roots) := sourceChoice_finite selectors layer roots
  letI := Fintype.ofFinite (SourceChoice selectors layer roots)
  ∑ choice : SourceChoice selectors layer roots,
    weight selectors deleted hd positive tau fA boundary layer roots choice.1 phases

end
end Boltzmann.HardSphere.Equation587OriginalRecursiveChoices
