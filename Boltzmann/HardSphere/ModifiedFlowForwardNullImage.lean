module

public import Boltzmann.HardSphere.Proposition45
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Forward null images from the existing raw-transport integral law

The existing `ModifiedFlowPreservesL1Integral` hypothesis implies that the
SAME actual modified flow sends every volume-null input set to a volume-null
image. This is the forward direction needed to replace inputs of raw fiber
sums almost everywhere; ordinary quasi-measure preservation of the forward
map controls preimages of null sets instead.

The proof uses the indicator of the arbitrary null set, which is integrable
because it is AE zero, without assuming that the set itself is measurable.
The supplied integral law makes its nonnegative raw transport integrable
with integral zero. Every actual image of an exceptional input has a literal
fiber term equal to one, and hence cannot belong to the AE zero locus of
that transport. No finite-fiber assumption or measurable flow assumption is
added.

The existing integral-preservation property remains an EXPLICIT hypothesis.
This file does not establish it for general prescribed dynamics, construct a
new realization, or replace an actual raw flow by a different partial flow.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped NNReal

noncomputable section

/-- The SAME actual modified flow has forward volume-null images whenever
its raw fiber transport satisfies the existing integral-preservation law.
The input set need not be measurably presented. -/
theorem modifiedFlowMap_image_volume_eq_zero_of_preservesL1Integral
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsRealization epsilon Pro)
    (preservesIntegral : ModifiedFlowPreservesL1Integral realization)
    (t : ℝ≥0)
    {exceptional : Set (Boltzmann.Configuration d N)}
    (hexceptional : volume exceptional = 0) :
    volume (modifiedFlowMap realization t '' exceptional) = 0 := by
  classical
  let indicator : Boltzmann.Configuration d N → ℝ :=
    fun z => if z ∈ exceptional then 1 else 0
  have indicator_zero : indicator =ᵐ[volume] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hexceptional] with z hz
    simp only [indicator, ite_eq_right hz, Pi.zero_apply]
  have indicator_integrable : Integrable indicator volume :=
    (integrable_zero (Boltzmann.Configuration d N) ℝ volume).congr indicator_zero.symm
  have indicator_nonnegative : ∀ z, 0 ≤ indicator z := by
    intro z
    dsimp only [indicator]
    split_ifs <;> norm_num
  let witness := preservesIntegral t indicator indicator_integrable
  have transport_nonnegative :
      0 ≤ modifiedFlowOperator realization t indicator witness.fiberSummable := by
    intro z
    exact tsum_nonneg (fun input => indicator_nonnegative input.1)
  have transport_integral_zero :
      (∫ z, modifiedFlowOperator realization t indicator witness.fiberSummable z
        ∂volume) = 0 := by
    calc
      _ = ∫ z, indicator z ∂volume := witness.integral_eq
      _ = ∫ z : Boltzmann.Configuration d N, (0 : ℝ) ∂volume :=
        integral_congr_ae indicator_zero
      _ = 0 := by simp
  have transport_zero :
      modifiedFlowOperator realization t indicator witness.fiberSummable =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg transport_nonnegative
      witness.transportedIntegrable).mp transport_integral_zero
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [transport_zero] with z hz
  rintro ⟨input, hinput, hflow⟩
  let preimage : ModifiedFlowPreimage realization t z :=
    modifiedFlowPreimageOfEq hflow
  have input_le : indicator input ≤
      modifiedFlowOperator realization t indicator witness.fiberSummable z := by
    exact (witness.fiberSummable z).le_tsum preimage
      (fun other _ => indicator_nonnegative other.1)
  have one_le : (1 : ℝ) ≤
      modifiedFlowOperator realization t indicator witness.fiberSummable z := by
    simpa only [indicator, ite_eq_left hinput] using input_le
  have impossible : (1 : ℝ) ≤ 0 := one_le.trans_eq hz
  exact (not_le_of_gt zero_lt_one) impossible

end

end Boltzmann.HardSphere
