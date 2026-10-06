module

public import Boltzmann.HardSphere.Equation587OriginalRecursiveCanonicalWeight

/-!
# Exact finite weighted fibers of the original recursive gluing map

Group the original finite source sum by its ACTUAL glued output, retaining
every source choice and its own full weight inside the fiber. The same
finite-choice conull set transports all these fibers to canonical-cut
weights. No surjectivity onto the target carrier, singleton fiber, or unit
weighted contribution is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalWeightedFibers
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation587OriginalRecursiveCanonicalWeight
open scoped BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (selectors : Sections parameters) (terminalCap : H.card ≤ parameters.A ell.1)

private instance choicesFinite : Finite (SourceChoice selectors ell.1 H) :=
  sourceChoice_finite selectors ell.1 H

private instance choicesFintype : Fintype (SourceChoice selectors ell.1 H) := Fintype.ofFinite _

/-- The finite actual image of the original source-choice map. This is
not asserted equal to the full target root-fiber carrier. -/
def outputs : Finset (Proposition325SourceExactFRootFiber parameters ell H) :=
  Finset.univ.image (glued selectors terminalCap)

/-- ALL original source choices with this actual glued value; distinct
original classes or subsets are never identified within this finset. -/
def fiber (output : Proposition325SourceExactFRootFiber parameters ell H) :
    Finset (SourceChoice selectors ell.1 H) :=
  Finset.univ.filter (fun choice => glued selectors terminalCap choice = output)

variable (deleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
    AllODeletedCMolecule ((selectors layer roots).choose c).1.data)
  (boundaries : ∀ roots (leaf : Equation571InitialForestSummand roots),
    leaf.Edge → InitialLinkBoundaryConvention)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- The entire weighted contribution of the actual fiber, with coefficient
one for EACH original class/subset/forest choice. -/
def fiberWeight (output : Proposition325SourceExactFRootFiber parameters ell H)
    (phases : LabelConfiguration d H) : ℝ :=
  ∑ choice ∈ fiber selectors terminalCap output,
    weight selectors deleted hd positive tau fA boundaries ell.1 H choice.1 phases

/-- Exact pointwise grouping of the original finite sum. No fiber term or
coefficient is cancelled, and target coverage is not a premise. -/
theorem sourceSum_eq_sum_fibers (phases : LabelConfiguration d H) :
    sourceSum selectors deleted hd positive tau fA boundaries ell.1 H phases =
      ∑ output ∈ outputs selectors terminalCap,
        fiberWeight selectors terminalCap deleted boundaries hd positive tau fA output phases := by
  symm
  exact Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := outputs selectors terminalCap) (g := glued selectors terminalCap)
    (fun choice belongs => Finset.mem_image.mpr ⟨choice, belongs, rfl⟩)
    (fun choice : SourceChoice selectors ell.1 H =>
      weight selectors deleted hd positive tau fA boundaries ell.1 H choice.1 phases)

/-- Sum the actual canonical-cut weight of EVERY source choice in this
same fiber. This remains a source-indexed sum, not one target term. -/
def canonicalFiberWeight (output : Proposition325SourceExactFRootFiber parameters ell H)
    (phases : LabelConfiguration d H) : ℝ :=
  ∑ choice ∈ fiber selectors terminalCap output,
    canonicalWeight selectors terminalCap deleted boundaries hd positive tau fA choice phases

/-- A single H-volume conull set works for every actual weighted fiber.
It comes from finite source choices, without countability of the target
carrier or an assumed equality of weights within a fiber. -/
theorem ae_all_fiberWeights_canonical :
    ∀ᵐ phases : LabelConfiguration d H ∂volume,
      ∀ output : Proposition325SourceExactFRootFiber parameters ell H,
        fiberWeight selectors terminalCap deleted boundaries hd positive tau fA output phases =
          canonicalFiberWeight selectors terminalCap deleted boundaries hd positive tau fA output phases := by
  filter_upwards [ae_all_weights_canonical selectors terminalCap deleted boundaries hd positive tau fA]
    with phases same
  intro output
  exact Finset.sum_congr rfl (fun choice _ => same choice)

/-- The complete original source sum equals the sum of the FULL canonical
weighted fibers on one conull set. Replacing each inner sum by a single
target-class weight is a separate obligation left open here. -/
theorem ae_sourceSum_canonicalFibers :
    ∀ᵐ phases : LabelConfiguration d H ∂volume,
      sourceSum selectors deleted hd positive tau fA boundaries ell.1 H phases =
        ∑ output ∈ outputs selectors terminalCap,
          canonicalFiberWeight selectors terminalCap deleted boundaries hd positive tau fA output phases := by
  filter_upwards [ae_all_fiberWeights_canonical selectors terminalCap deleted boundaries hd positive tau fA]
    with phases same
  exact (sourceSum_eq_sum_fibers selectors terminalCap deleted boundaries hd positive tau fA phases).trans
    (Finset.sum_congr rfl (fun output _ => same output))

end
end Boltzmann.HardSphere.Equation587OriginalWeightedFibers
