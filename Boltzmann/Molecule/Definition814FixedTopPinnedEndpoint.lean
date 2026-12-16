module

public import Boltzmann.Molecule.Definition73CollisionJointReversal
public import Boltzmann.Molecule.Definition814EndpointRegularPinnedChain

/-!
# True fixed-top regular C disintegration with the original pinned bonds

Locked source: Definition 7.3, Remark 7.7 and Proposition 8.14, equations
(7.3), (8.5)--(8.6). The local regular C joint reversal is combined with the
independently constructed two-sided residual fiber on the ORIGINAL bond
carrier. The fiber is pinned at the SAME selected actual outgoing slot on
both sides. Its Markov property is proved before kernel composition.

The forward side uses the existing regularEndpointPinnedChainKernel, not a
new proxy. The reverse side uses the genuine C reverse contact kernel and
the original residual fiber. The SAME joint test keeps incoming phases,
signed time, BOTH outgoing phases and EVERY original bond. Native volume
on the original ordered outgoing pair is the outer measure; no independent
anchor volume, assumed marginal or target measure identity is supplied.

The pivot can be any actual original bond, including the last bond in the
original high-to-low chain. The explicit chain-length equality is unchanged.
Zero reverse-contact fibers remain zero, not artificially normalized. This
is local regular C disintegration, not an O reversal, mixed original fixed
inputs, the unrestricted Delta product, or global Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.FixedTopPinnedEndpoint

open Classical MeasureTheory ProbabilityTheory
open OriginalBondPinnedDisintegration EndpointRegularPinnedChain
open Boltzmann.Molecule.CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence}
variable (segment : M.OvSegment) (d n : ℕ)
  (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
  (pivot : OriginalBond segment) (slot : Fin 2)

local notation "Pair" => PhasePoint d × PhasePoint d
local notation "Output" => ℝ × Pair
local notation "Bonds" => OriginalBond segment → PhasePoint d

private theorem measurable_selectedSlot :
    Measurable (fun top : Pair => definition73PhasePairAtSlot top slot) := by
  unfold definition73PhasePairAtSlot
  split_ifs <;> fun_prop

/-- A reverse conditional copy kernel constructed from the genuine pinned
original residual fiber. Its root is the supplied TOP phase, never the
reverse output's recovered bottom phase. -/
def reverseEndpointPinnedCopyKernel : Kernel (Pair × Output) Bonds where
  toFun pair := pinnedOriginalBondCopyFiber segment d n lengthEq pivot
    (definition73PhasePairAtSlot pair.1 slot)
  measurable' := (measurable_pinnedOriginalBondCopyFiber segment d n lengthEq pivot).comp
    ((measurable_selectedSlot d slot).comp measurable_fst)

/-- The deterministic value is derived from the actual two-sided residual
normalization, rather than used to define the conditional measure. -/
theorem reverseEndpointPinnedCopyKernel_eq_deterministic :
    reverseEndpointPinnedCopyKernel segment d n lengthEq pivot slot =
      Kernel.deterministic (fun pair : Pair × Output =>
        fun _ : OriginalBond segment => definition73PhasePairAtSlot pair.1 slot)
        (measurable_pi_iff.mpr fun _ =>
          (measurable_selectedSlot d slot).comp measurable_fst) := by
  apply Kernel.ext
  intro pair
  exact pinnedOriginalBondCopyFiber_eq_dirac segment d n lengthEq pivot _

/-- Every conditional residual copy fiber has native mass one. This is
established before using the composition-product definition below. -/
theorem isMarkovKernel_reverseEndpointPinnedCopyKernel :
    IsMarkovKernel (reverseEndpointPinnedCopyKernel segment d n lengthEq pivot slot) := by
  rw [reverseEndpointPinnedCopyKernel_eq_deterministic]
  infer_instance

/-- At a fixed genuine top pair, first use the actual reverse C contact
kernel to recover signed time and the bottom pair, then adjoin the genuine
original-bond residual fiber pinned at the unchanged top slot. -/
def reverseEndpointPinnedChainKernel (epsilon : ℝ) : Kernel Pair (Output × Bonds) :=
  (reverseContactKernel d epsilon).compProd
    (reverseEndpointPinnedCopyKernel segment d n lengthEq pivot slot)

theorem isSFiniteKernel_reverseEndpointPinnedChainKernel (epsilon : ℝ) :
    IsSFiniteKernel (reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon) := by
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  letI := isMarkovKernel_reverseEndpointPinnedCopyKernel segment d n lengthEq pivot slot
  unfold reverseEndpointPinnedChainKernel
  infer_instance

/-- Evaluation keeps the complete recovered output and the original bond
tuple under the SAME joint test, without separating their dependencies. -/
theorem lintegral_reverseEndpointPinnedChainKernel (epsilon : ℝ) (top : Pair)
    (Q : Output × Bonds → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ pair, Q pair
      ∂reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon top) =
      ∫⁻ output, Q (output, fun _ => definition73PhasePairAtSlot top slot)
        ∂reverseContactKernel d epsilon top := by
  letI := isSFiniteKernel_reverseContactKernel d epsilon
  letI := isMarkovKernel_reverseEndpointPinnedCopyKernel segment d n lengthEq pivot slot
  rw [reverseEndpointPinnedChainKernel, Kernel.lintegral_compProd _ _ _ hQ]
  apply lintegral_congr
  intro output
  change (∫⁻ phases, Q (output, phases)
    ∂pinnedOriginalBondCopyFiber segment d n lengthEq pivot
      (definition73PhasePairAtSlot top slot)) = _
  rw [pinnedOriginalBondCopyFiber_eq_dirac, lintegral_dirac]

/-- Equality of the full conditional measures, derived from actual
residual normalization. The reverse contact zero/Dirac density is unchanged. -/
theorem reverseEndpointPinnedChainKernel_eq_map (epsilon : ℝ) (top : Pair) :
    reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon top =
      (reverseContactKernel d epsilon top).map
        (fun output : Output =>
          (output, fun _ : OriginalBond segment => definition73PhasePairAtSlot top slot)) := by
  have graphMeasurable : Measurable (fun output : Output =>
      (output, fun _ : OriginalBond segment => definition73PhasePairAtSlot top slot)) :=
    measurable_id.prodMk measurable_const
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon top Q hQ,
    lintegral_map hQ graphMeasurable]

/-- Forget only the adjoined bonds. The true time-and-bottom marginal is
exactly the original reverse contact law, including its zero fibers. -/
theorem reverseEndpointPinnedChainKernel_map_contact (epsilon : ℝ) (top : Pair) :
    (reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon top).map Prod.fst =
      reverseContactKernel d epsilon top := by
  have graphMeasurable : Measurable (fun output : Output =>
      (output, fun _ : OriginalBond segment => definition73PhasePairAtSlot top slot)) :=
    measurable_id.prodMk measurable_const
  rw [reverseEndpointPinnedChainKernel_eq_map,
    Measure.map_map measurable_fst graphMeasurable]
  exact Measure.map_id

/-- An actual zero reverse-contact fiber stays zero after the genuine
copy-chain extension; only the copy kernel, not contact, was Markov. -/
theorem reverseEndpointPinnedChainKernel_eq_zero (epsilon : ℝ) (top : Pair)
    (hzero : reverseContactKernel d epsilon top = 0) :
    reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon top = 0 := by
  rw [reverseEndpointPinnedChainKernel_eq_map, hzero, Measure.map_zero]

/-- Exact SAME-Q disintegration of the EXISTING forward regular endpoint
and pinned-chain law into native outgoing volume and the constructed
reverse contact/pinned-chain kernel. Both actual top phases, the real
signed time, the original bottom pair and all original bonds are retained. -/
theorem lintegral_regularEndpointPinnedChain_eq_reverse (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (Q : Pair × (Output × Bonds) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ bottom : Pair, ∫⁻ pair, Q (bottom, pair)
      ∂regularEndpointPinnedChainKernel segment d n lengthEq pivot slot .C (epsilon, bottom)) =
      ∫⁻ top : Pair, ∫⁻ pair, Q (pair.1.2, ((pair.1.1, top), pair.2))
        ∂reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon top := by
  let jointTest : ℝ × (Pair × Pair) → ℝ≥0∞ := fun p =>
    Q (p.2.1, ((p.1, p.2.2),
      fun _ : OriginalBond segment => definition73PhasePairAtSlot p.2.2 slot))
  have coordinatesMeasurable : Measurable (fun p : ℝ × (Pair × Pair) =>
      (p.2.1, ((p.1, p.2.2),
        fun _ : OriginalBond segment => definition73PhasePairAtSlot p.2.2 slot))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun _ =>
          (measurable_selectedSlot d slot).comp (measurable_snd.comp measurable_snd)))
  have jointTestMeasurable : Measurable jointTest := hQ.comp coordinatesMeasurable
  calc
    _ = ∫⁻ bottom : Pair, ∫⁻ output,
        Q (bottom, (output, fun _ : OriginalBond segment =>
          definition73PhasePairAtSlot output.2 slot))
          ∂definition73RegularContactKernel d .C (epsilon, bottom) := by
      apply lintegral_congr
      intro bottom
      exact lintegral_regularEndpointPinnedChainKernel segment d n lengthEq pivot slot .C
        (epsilon, bottom) (fun pair => Q (bottom, pair))
          (hQ.comp measurable_prodMk_left)
    _ = ∫⁻ top : Pair, ∫⁻ output,
        Q (output.2, ((output.1, top), fun _ : OriginalBond segment =>
          definition73PhasePairAtSlot top slot))
          ∂reverseContactKernel d epsilon top :=
      lintegral_collisionRegularContact_eq_reverseContactKernel hd he jointTestMeasurable
    _ = _ := by
      apply lintegral_congr
      intro top
      have testMeasurable : Measurable (fun pair : Output × Bonds =>
          Q (pair.1.2, ((pair.1.1, top), pair.2))) :=
        hQ.comp ((measurable_snd.comp measurable_fst).prodMk
          (((measurable_fst.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd))
      exact (lintegral_reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon top
        (fun pair => Q (pair.1.2, ((pair.1.1, top), pair.2))) testMeasurable).symm

/-- Full joint measure equality on the original incoming pair, original
signed time, both outgoing phases, and the original bond carrier. It is
not merely equality of marginals or support sets. -/
theorem regularEndpointPinnedChain_jointMeasure_reversal (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) :
    (volume : Measure Pair) ⊗ₘ
      (regularEndpointPinnedChainKernel segment d n lengthEq pivot slot .C).comap
        (fun bottom : Pair => (epsilon, bottom))
        (measurable_const.prodMk measurable_id) =
      ((volume : Measure Pair) ⊗ₘ
        reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon).map
          (fun pair : Pair × (Output × Bonds) =>
            (pair.2.1.2, ((pair.2.1.1, pair.1), pair.2.2))) := by
  letI := isSFiniteKernel_definition73RegularContactKernel d .C
  letI := isMarkovKernel_endpointPinnedCopyKernel segment d n lengthEq pivot slot
  letI : IsSFiniteKernel (regularEndpointPinnedChainKernel segment d n lengthEq pivot slot .C) := by
    unfold regularEndpointPinnedChainKernel
    infer_instance
  letI := isSFiniteKernel_reverseEndpointPinnedChainKernel segment d n lengthEq pivot slot epsilon
  have readMeasurable : Measurable (fun pair : Pair × (Output × Bonds) =>
      (pair.2.1.2, ((pair.2.1.1, pair.1), pair.2.2))) := by fun_prop
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have testMeasurable : Measurable (fun pair : Pair × (Output × Bonds) =>
      Q (pair.2.1.2, ((pair.2.1.1, pair.1), pair.2.2))) := hQ.comp readMeasurable
  rw [lintegral_map hQ readMeasurable, Measure.lintegral_compProd hQ,
    Measure.lintegral_compProd testMeasurable]
  exact lintegral_regularEndpointPinnedChain_eq_reverse segment d n lengthEq pivot slot hd he Q hQ

end
end Boltzmann.Molecule.RawIncidence.OvSegment.FixedTopPinnedEndpoint
