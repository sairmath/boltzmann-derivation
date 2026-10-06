module

public import Boltzmann.HardSphere.Equation587OriginalTargetCoverage
public import Boltzmann.HardSphere.Equation587OriginalWeightedFibers
public import Boltzmann.HardSphere.ExactDefinition320FRootFiberFinite

/-!
# Complete original target indexing with every source fiber retained

Faithful coverage identifies the finite image with the ENTIRE original
target root fiber. The existing exact finite grouping and canonical-weight
comparison therefore hold over this whole target carrier. Inner sums keep
all original preimages and coefficients; no unit target weight is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalCompleteTargetSum
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation587OriginalTargetCoverage Equation587OriginalWeightedFibers
open scoped BigOperators
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (selectors : Sections parameters) (terminalCap : H.card ≤ parameters.A ell.1)

private instance targetFintype : Fintype (Proposition325SourceExactFRootFiber parameters ell H) :=
  Fintype.ofFinite _

/-- The genuine output image is the whole ORIGINAL target carrier, by the
cut-derived source witness for every target. No source fiber is collapsed. -/
theorem outputs_eq_univ : outputs selectors terminalCap = Finset.univ := by
  ext target
  simp only [Finset.mem_univ, iff_true]
  exact Finset.mem_image.mpr
    ⟨rightInverse selectors terminalCap target, Finset.mem_univ _,
      glued_rightInverse selectors terminalCap target⟩

variable (deleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
    AllODeletedCMolecule ((selectors layer roots).choose c).1.data)
  (boundaries : ∀ roots (leaf : Equation571InitialForestSummand roots),
    leaf.Edge → InitialLinkBoundaryConvention)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- Sum the COMPLETE actual source contribution over every original target.
The inner weights still range over every original source preimage. -/
def targetFiberSum (phases : LabelConfiguration d H) : ℝ :=
  ∑ target : Proposition325SourceExactFRootFiber parameters ell H,
    fiberWeight selectors terminalCap deleted boundaries hd positive tau fA target phases

/-- Exact pointwise reindexing over the entire original target carrier,
with the full original weighted fiber and coefficient one for each source. -/
theorem sourceSum_eq_targetFiberSum (phases : LabelConfiguration d H) :
    sourceSum selectors deleted hd positive tau fA boundaries ell.1 H phases =
      targetFiberSum selectors terminalCap deleted boundaries hd positive tau fA phases := by
  rw [sourceSum_eq_sum_fibers selectors terminalCap deleted boundaries hd positive tau fA phases,
    outputs_eq_univ]
  rfl

/-- On one original-H conull set the whole original sum is the sum over
ALL original targets of their COMPLETE canonical-cut weighted fibers.
The remaining inner fiber evaluation is not supplied as a premise. -/
theorem ae_sourceSum_targetCanonicalFibers :
    ∀ᵐ phases : LabelConfiguration d H ∂volume,
      sourceSum selectors deleted hd positive tau fA boundaries ell.1 H phases =
        ∑ target : Proposition325SourceExactFRootFiber parameters ell H,
          canonicalFiberWeight selectors terminalCap deleted boundaries hd positive tau fA target phases := by
  filter_upwards [ae_sourceSum_canonicalFibers selectors terminalCap deleted boundaries hd positive tau fA]
    with phases same
  simpa only [outputs_eq_univ] using same

end
end Boltzmann.HardSphere.Equation587OriginalCompleteTargetSum
