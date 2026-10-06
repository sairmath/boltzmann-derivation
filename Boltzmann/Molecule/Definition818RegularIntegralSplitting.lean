module

public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Finite support splitting of the existing full regular associated integral

Locked source: arXiv:2408.07818v3, Definition 8.9 and the splitting step
in the proof of Proposition 8.18, printed pages 70 and 74. The literal
branch `S.indicator Q` is exactly `Q * 1_S`. Only the support of the SAME
original observable must be covered; the cells need not cover all space.

The source is the EXISTING full regular measure on original star phases
and all real atom times. Its original epsilon factor is distributed over
the finite sum, not cancelled or normalized. The lower integral permits
infinite mass and values. For the real integral, original source L1
derives every branch's L1; no separate branch-integrability assumptions
are introduced. Empty index sets and empty molecular carriers remain.

This is the regular-only splitting identity, not unrestricted Delta,
an arbitrary-cut identity, an operation-sequence construction, or the
complete conclusion of Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ} {ι : Type*}

/-- Definition 8.9's finite splitting for the actual full regular lower
functional. Covering only the original Q-support is sufficient. -/
theorem definition73FullRegularAssociatedLIntegral_eq_sum_indicator
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d M))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    {Q : Definition73RealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q)
    (hcover : Function.support Q ⊆ ⋃ j ∈ pieces, cells j) :
    schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon Q =
      ∑ j ∈ pieces,
        schedule.definition73FullRegularAssociatedLIntegral hfull hpath presentations epsilon
          ((cells j).indicator Q) := by
  classical
  have hpartition : Q = fun input ↦ ∑ j ∈ pieces, (cells j).indicator Q input :=
    (Set.indicator_eq_self.mpr hcover).symm.trans
      (Finset.indicator_biUnion pieces cells (f := Q) hdisjoint)
  have hintegral :
      (∫⁻ input, Q input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) =
      ∑ j ∈ pieces, ∫⁻ input, (cells j).indicator Q input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon := by
    calc
      _ = ∫⁻ input, ∑ j ∈ pieces, (cells j).indicator Q input
          ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon :=
        congrArg (fun f : Definition73RealAssociatedVariables d M → ℝ≥0∞ ↦
          ∫⁻ input, f input
            ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon)
          hpartition
      _ = _ := lintegral_finsetSum pieces fun j hj ↦ hQ.indicator (hmeasurable j hj)
  unfold definition73FullRegularAssociatedLIntegral
  rw [hintegral, Finset.mul_sum]

/-- The real splitting identity, with every branch's source L1 derived
from the SAME original source L1 hypothesis, including signed Q. -/
theorem definition73FullRegularAssociatedIntegral_eq_sum_indicator
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d M))
    (hmeasurable : ∀ j ∈ pieces, MeasurableSet (cells j))
    (hdisjoint : (pieces : Set ι).PairwiseDisjoint cells)
    {Q : Definition73RealAssociatedVariables d M → ℝ}
    (hQ : Integrable Q
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon))
    (hcover : Function.support Q ⊆ ⋃ j ∈ pieces, cells j) :
    (∀ j ∈ pieces, Integrable ((cells j).indicator Q)
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon)) ∧
    schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon Q =
      ∑ j ∈ pieces,
        schedule.definition73FullRegularAssociatedIntegral hfull hpath presentations epsilon
          ((cells j).indicator Q) := by
  classical
  have hbranches : ∀ j ∈ pieces, Integrable ((cells j).indicator Q)
      (schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) :=
    fun j hj ↦ hQ.indicator (hmeasurable j hj)
  refine ⟨hbranches, ?_⟩
  have hpartition : Q = fun input ↦ ∑ j ∈ pieces, (cells j).indicator Q input :=
    (Set.indicator_eq_self.mpr hcover).symm.trans
      (Finset.indicator_biUnion pieces cells (f := Q) hdisjoint)
  have hintegral :
      (∫ input, Q input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon) =
      ∑ j ∈ pieces, ∫ input, (cells j).indicator Q input
        ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon := by
    calc
      _ = ∫ input, ∑ j ∈ pieces, (cells j).indicator Q input
          ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon :=
        congrArg (fun f : Definition73RealAssociatedVariables d M → ℝ ↦
          ∫ input, f input
            ∂schedule.definition73FullRegularAssociatedMeasure hfull hpath presentations epsilon)
          hpartition
      _ = _ := integral_finsetSum pieces hbranches
  unfold definition73FullRegularAssociatedIntegral
  rw [hintegral, Finset.mul_sum]

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
