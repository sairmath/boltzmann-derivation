module

public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Molecule.Definition73OriginalTargetPrefixRelativeRealization

/-!
# Original strict-domain clocks bound retained layers at a grid horizon

Locked source: Definition 7.3(3) / equation (7.5) and the COMPLETE
Definition 3.17 / Footnote 6, arXiv:2408.07818v3, printed pages 30 and 64.
An original event strictly before a query at or below ell*tau must belong
to an original layer at most ell. This follows from the ORIGINAL strict
lower window, not an assumed candidate layer alignment.

The statement keeps the literal real clock and nonnegative query. It
requires neither a total atom order nor a one-layer source nor a lower
layer bound. It does not classify arbitrary intermediate positive-band
queries beyond the grid, where clipping may be genuine.

At the physical grid itself, the derived bound completes the UNCHANGED
strong relative certificate for the actual prescribed candidate. Original
fullness, regularity, complete D and injective clocks remain explicit;
neither a retained-layer alignment premise nor an original upper-layer
bound is needed. No history-oracle acceptance is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped NNReal

/-- The original whole D derives the layer bound for every strictly
retained atom at a query no later than the indicated physical grid. -/
theorem definition73RealAssociatedTimeDomain_retainedLayer_le_of_query_le_grid
    {data : MoleculeData} (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes data.incidence)
    (hD : times ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (ell : ℕ) (query : ℝ≥0)
    (queryBound : (query : ℝ) ≤ (ell : ℝ) * (tau.1 : ℝ))
    (atom : data.incidence.Atom) (retained : times atom < (query : ℝ)) :
    (data.layers.atomLayer atom).1 ≤ ell := by
  by_contra notBounded
  have natLower : ell + 1 ≤ (data.layers.atomLayer atom).1 := by omega
  have realLower : (ell : ℝ) + 1 ≤ ((data.layers.atomLayer atom).1 : ℝ) := by
    exact_mod_cast natLower
  have gridBeforeWindow : (ell : ℝ) * (tau.1 : ℝ) ≤
      (((data.layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (NNReal.coe_nonneg tau.1)
  exact (lt_irrefl (times atom))
    (((retained.trans_le queryBound).trans_le gridBeforeWindow).trans (hD.1 atom).1)

end Boltzmann.Molecule

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

/-- At the original physical grid, whole D supplies the retained-layer
bound needed by the existing strong actual-candidate certificate. -/
def definition73OriginalTargetPrefixPrescribedCandidate_submoleculeRealization_at_grid
    {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (hinjective : Function.Injective state.2) (query : ℝ≥0)
    (hd : 2 ≤ d) (prescribedEll : ℕ) (positive : 1 ≤ prescribedEll)
    (band : InPrescribedLayerBand prescribedEll tau.1 query)
    (hfull : target.IsFull) (grid : query = (prescribedEll : ℝ≥0) * tau.1) :
    Definition317PositiveCandidateSubmoleculeRealization labels
      (definition73OriginalTargetPrefixPrescribedCandidate hWF hC firstLayer labels
        presentations tau hepsilon state hregular hD hinjective query hd prescribedEll positive band)
      (Finset.univ.filter
        (fun atom : target.incidence.Atom => state.2 atom < (query : ℝ))) := by
  apply definition73OriginalTargetPrefixPrescribedCandidate_submoleculeRealization
    hWF hC firstLayer labels presentations tau hepsilon state hregular hD hinjective query
      hd prescribedEll positive band hfull
  intro atom
  have gridBound : (query : ℝ) ≤ (prescribedEll : ℝ) * (tau.1 : ℝ) := by
    rw [grid]
    exact le_rfl
  exact definition73RealAssociatedTimeDomain_retainedLayer_le_of_query_le_grid
    tau state.2 hD prescribedEll query gridBound atom.1 (Finset.mem_filter.mp atom.2).2

end

end Boltzmann.Molecule.MoleculeData.WellFormed
