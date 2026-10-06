module

public import Boltzmann.Molecule.NonfullJointBoundedBorelIntegration
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Finite Borel splitting of the actual nonfull joint integral


Locked Definition8.9 and the splitting step of Proposition8.18, printed
pages70/74. A finite measurable disjoint family need cover only the
support of the SAME original joint observable, not the whole space.
The literal branch is cells[j].indicator Q, including signed Q.

The existing nonfullFixedRegularJointMeasure retains original star
phases, real atom times and ALL fixed-edge phases in one joint carrier.
It is not replaced by a product with independent fixed-phase volume.
Actual compact finiteness supplies L1 for a bounded measurable compact
test; every branch is then L1 without any branch-integrability premise.
No source finiteness, fullness, positive dimension or radius is assumed.

This is the exact unscaled integral identity. No new normalized
functional is defined, and no epsilon factor is cancelled or changed.
It is a source-level splitting statement, not a cutting/composition
identity, a physical-indicator identification, arbitrary-discontinuous
profile convergence, a fixed-fiber formula or all of Proposition8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NonfullBorelIntegralSplitting

open MeasureTheory
open NonfullFixedCoordinateTransfer NonfullJointBoundedBorelIntegration

noncomputable section

variable {M : RawIncidence} {d : ℕ} {ι : Type*}

/-- A bounded Borel compact test and all its finite support-partition
branches are integrable for the actual mixed-fixed joint source, and
their real integrals satisfy Definition8.9's exact splitting identity. -/
theorem integrable_and_integral_eq_sum_indicator
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (pieces : Finset ι)
    (cells : ι → Set (Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M))
    (measurableCells : ∀ j ∈ pieces, MeasurableSet (cells j))
    (disjointCells : (pieces : Set ι).PairwiseDisjoint cells)
    (Q : Definition73RealAssociatedVariables d M ×
      Definition73FixedPhaseConfiguration d M → ℝ)
    (measurableQ : Measurable Q) (compactQ : HasCompactSupport Q)
    (B : ℝ) (bound : ∀ input, |Q input| ≤ B)
    (cover : Function.support Q ⊆ ⋃ j ∈ pieces, cells j) :
    Integrable Q (nonfullFixedRegularJointMeasure schedule presentations epsilon) ∧
      (∀ j ∈ pieces, Integrable ((cells j).indicator Q)
        (nonfullFixedRegularJointMeasure schedule presentations epsilon)) ∧
      (∫ input, Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
        ∑ j ∈ pieces, ∫ input, (cells j).indicator Q input
          ∂nonfullFixedRegularJointMeasure schedule presentations epsilon := by
  classical
  have originalL1 := integrable_nonfullFixedRegularJointMeasure_bounded_compact
    schedule hpath presentations epsilon Q measurableQ compactQ B bound
  have branchL1 : ∀ j ∈ pieces, Integrable ((cells j).indicator Q)
      (nonfullFixedRegularJointMeasure schedule presentations epsilon) :=
    fun j hj => originalL1.indicator (measurableCells j hj)
  refine ⟨originalL1, branchL1, ?_⟩
  have partition : Q = fun input => ∑ j ∈ pieces, (cells j).indicator Q input :=
    (Set.indicator_eq_self.mpr cover).symm.trans
      (Finset.indicator_biUnion pieces cells (f := Q) disjointCells)
  calc
    _ = ∫ input, ∑ j ∈ pieces, (cells j).indicator Q input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon :=
      congrArg (fun f : Definition73RealAssociatedVariables d M ×
        Definition73FixedPhaseConfiguration d M → ℝ =>
          ∫ input, f input
            ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) partition
    _ = _ := integral_finsetSum pieces branchL1

end

end Boltzmann.Molecule.NonfullBorelIntegralSplitting
