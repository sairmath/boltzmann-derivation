module

public import Boltzmann.Molecule.ActualFixedConsumedBranchEquiv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Actual fixed-child partial vector law on its own STAR and clock carrier

The measure is constructed from untouched native volume and the residual
Diracs indexed by the child's literal inherited consumed branches, at their
own fixed bottom ends. Only a bijective coordinate chart changes those
independent coordinates to the actual child STAR carrier. It is not defined
as the image of the original whole source or of the old fixed vector fiber.

The proved carrier/residual correspondence identifies the existing fiber
with this partial law at the SAME outer-dependent fixed tuple. Tensoring
with all original child clocks then gives a REAL signed integral equality
for the complete test, without any new integrability premise. This is the
fixed inner substitution needed by the existing common joint profile limit.
Every unconsumed vector/radial/contact factor stays inside the test; this
partial measure alone is not the completed child operator or full P8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedConsumedClockPairing

open Classical MeasureTheory
open ActualCutStarVectorSplit ActualCutClassProduct ActualStarVectorMeasureGluing
open ReviewerP814FixedConsumedBranchEquiv
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (p : data.incidence.Definition73AtomBranchPresentationFamily) (d : ℕ)

local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "UX" => UntouchedOnSide data wf selection false → PhasePoint d
local notation "BX" => VectorPhaseBlocksOnSide data wf selection d false
local notation "BF" => VectorPhaseBlocksOnSide data wf selection d true
local notation "CX" => FixedConsumedBranch data wf selection p → PhasePoint d
local notation "TX" => Definition73RealAtomTimes (Fixed)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance untouchedVolume_sigmaFinite : SigmaFinite (volume : Measure UX) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance clockVolume_sigmaFinite : SigmaFinite (volume : Measure TX) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Actual child STAR coordinates, keeping every untouched and empty edge. -/
def fixedNativeStarChart : (UX × CX) ≃ᵐ Definition73StarPhaseConfiguration d (Fixed) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl UX)
    (fixedConsumedPhaseEquiv data wf selection p d).symm).trans
      (vectorStarPhaseEquiv data wf selection d false)

/-- Independent partial child law: each consumed row uses its literal fixed
bottom residual Dirac, with native volume on all untouched STAR coordinates. -/
def fixedNativeStarMeasure (fixed : Definition73FixedPhaseConfiguration d (Fixed)) :
    Measure (Definition73StarPhaseConfiguration d (Fixed)) :=
  ((volume : Measure UX).prod
    (fixedConsumedCopyMeasure data wf selection p d fixed)).map
      (fixedNativeStarChart data wf selection p d)

private def branchBlockChart : BX ≃ᵐ (UX × CX) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl UX)
    (fixedConsumedPhaseEquiv data wf selection p d)

private theorem map_fixedFiber_branchBlock
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : BF) (times : Definition73RealAtomTimes (Free)) :
    (fixedVectorBlockFiber data wf selection d free).map
        (branchBlockChart data wf selection p d) =
      (volume : Measure UX).prod
        (fixedConsumedCopyMeasure data wf selection p d
          (generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalFixed
              (vectorStarReader data wf selection d true free, times)))) := by
  letI : SigmaFinite (fixedClassCopyFiber data wf selection d free.2) := by
    rw [fixedClassCopyFiber_eq_dirac]
    infer_instance
  have mapped := Measure.map_prod_map (volume : Measure UX)
    (fixedClassCopyFiber data wf selection d free.2)
    (MeasurableEquiv.refl UX).measurable
    (fixedConsumedPhaseEquiv data wf selection p d).measurable
  rw [fixedClassCopyFiber_map_consumedBranches data wf selection p d originalFixed free times]
    at mapped
  have refl_eq : (MeasurableEquiv.refl UX : UX → UX) = id := rfl
  rw [refl_eq, Measure.map_id] at mapped
  exact mapped.symm

/-- Actual dependent fiber identification, derived from the branch bijection
and its own residual Diracs, not from support alone. -/
theorem map_fixedVectorFiber_eq_nativeStar
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : BF) (times : Definition73RealAtomTimes (Free)) :
    (fixedVectorBlockFiber data wf selection d free).map
        (vectorStarPhaseEquiv data wf selection d false) =
      fixedNativeStarMeasure data wf selection p d
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed
            (vectorStarReader data wf selection d true free, times))) := by
  unfold fixedNativeStarMeasure
  rw [← map_fixedFiber_branchBlock data wf selection p d originalFixed free times,
    Measure.map_map (fixedNativeStarChart data wf selection p d).measurable
      (branchBlockChart data wf selection p d).measurable]
  congr 1
  funext block
  symm
  change vectorStarPhaseEquiv data wf selection d false
      (block.1, (fixedConsumedPhaseEquiv data wf selection p d).symm
        (fixedConsumedPhaseEquiv data wf selection p d block.2)) = _
  rw [MeasurableEquiv.symm_apply_apply]

/-- The clock carrier is unchanged, not a positive or ordered subdomain. -/
def fixedNativeClockChart : (BX × TX) ≃ᵐ Definition73RealAssociatedVariables d (Fixed) :=
  MeasurableEquiv.prodCongr (vectorStarPhaseEquiv data wf selection d false)
    (MeasurableEquiv.refl TX)

/-- Vector identification tensored with the SAME full signed clock volume. -/
theorem map_fixedVectorClock_eq_native
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : BF) (times : Definition73RealAtomTimes (Free)) :
    ((fixedVectorBlockFiber data wf selection d free).prod (volume : Measure TX)).map
        (fixedNativeClockChart data wf selection d) =
      (fixedNativeStarMeasure data wf selection p d
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed
            (vectorStarReader data wf selection d true free, times)))).prod
        (volume : Measure TX) := by
  letI := sigmaFinite_fixedVectorBlockFiber data wf selection d free
  have mapped := Measure.map_prod_map (fixedVectorBlockFiber data wf selection d free)
    (volume : Measure TX) (vectorStarPhaseEquiv data wf selection d false).measurable
      (MeasurableEquiv.refl TX).measurable
  rw [map_fixedVectorFiber_eq_nativeStar data wf selection p d originalFixed free times]
    at mapped
  have refl_eq : (MeasurableEquiv.refl TX : TX → TX) = id := rfl
  rw [refl_eq, Measure.map_id] at mapped
  exact mapped.symm

/-- Signed real inner pairing on actual child variables. Since the chart is
a measurable equivalence, even the total Bochner integral transports without
a new L1 hypothesis. Existing joint L1 can be reused at the common-limit call. -/
theorem integral_fixedVectorClock_eq_native
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : BF) (times : Definition73RealAtomTimes (Free))
    (F : Definition73RealAssociatedVariables d (Fixed) → ℝ) :
    (∫ inner : BX × TX,
      F (vectorStarReader data wf selection d false inner.1, inner.2)
        ∂(fixedVectorBlockFiber data wf selection d free).prod (volume : Measure TX)) =
      ∫ input, F input
        ∂(fixedNativeStarMeasure data wf selection p d
          (generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalFixed
              (vectorStarReader data wf selection d true free, times)))).prod
          (volume : Measure TX) := by
  rw [← map_fixedVectorClock_eq_native data wf selection p d originalFixed free times,
    integral_map_equiv]
  rfl

end
end Boltzmann.Molecule.ActualFixedConsumedClockPairing
