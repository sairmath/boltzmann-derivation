module

public import Boltzmann.Molecule.ActualFixedChildJointSource
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Actual fixed-child ordered joint pairing

The order is signed clocks, ALL original fixed values, the actual parent
free source, the independently defined child-free law, and its dependent
child-fixed law. The parent source is never replaced by ambient volume.
Original joint L1 supplies the needed Fubini hypotheses and finite ordered
absolute pairing. The following profile consumer proves that L1 premise
from the original molecule, rather than asking for it as physical input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildJointPairing

open Classical MeasureTheory
open MoleculeData.GeneralCutComponents
open ActualBothChildClassAllocation ActualBothChildClassFamily
open ActualTwoSidedUnionClassSource ActualTwoSidedUnionBlockSource
open ActualFixedChildUntouchedSplit ActualFixedChildKernels
open ActualFixedChildKernelRootTransport ActualFixedChildJointSource
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (generalCutOutputData data wf selection false).incidence.Atom)
  (d : ℕ)

local notation "second" => originalChildSelection data wf selection false childSelection
local notation "BF" => FreeBlock data wf selection second d
local notation "CF" => ChildFreeBlock data wf selection childSelection d
local notation "CX" => ChildFixedBlock data wf selection childSelection d
local notation "RF" => FreeRoots data wf selection childSelection d
local notation "UX" => SecondFixed data wf selection childSelection → PhasePoint d
local notation "Fixed" => Definition73FixedPhaseConfiguration d data.incidence
local notation "Times" => Definition73RealAtomTimes data.incidence
local notation "NB" => NativeBlock data wf selection childSelection d
local notation "NI" => NativeInput data wf selection childSelection d
local notation "OI" => OriginalInput data wf selection childSelection d

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedPhaseVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance freeRootMeasureSpace : MeasureSpace RF :=
  Measure.prod.measureSpace
    (α := SecondFree data wf selection childSelection → PhasePoint d)
    (β := ChildClassFamily data wf selection false childSelection → PhasePoint d)

private instance parentSource_sigmaFinite :
    SigmaFinite (freeBlockMeasure data wf selection second d) := by
  letI := sigmaFinite_freeChains data wf selection second d
  unfold freeBlockMeasure
  infer_instance

private instance timeVolume_sigmaFinite : SigmaFinite (volume : Measure Times) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance nativeBlock_sigmaFinite :
    SigmaFinite (nativeBlockMeasure data wf selection childSelection d) := by
  unfold nativeBlockMeasure
  infer_instance

/-- Literal original source reader, preserving the supplied fixed tuple and clocks. -/
def fullSourceReader (parent : BF) (free : CF) (fixed : CX)
    (allFixed : Fixed) (clocks : Times) : OI :=
  ((sourceJoin data wf selection childSelection d parent (free, fixed), allFixed), clocks)

/-- The physical composition order; neither dependent child law is interchanged. -/
def orderedIntegral (Q : OI → ℝ) : ℝ :=
  ∫ clocks : Times, ∫ allFixed : Fixed,
    ∫ parent, ∫ free, ∫ fixed,
      Q (fullSourceReader data wf selection childSelection d parent free fixed allFixed clocks)
        ∂childFixedFiber data wf selection childSelection d parent free
        ∂childFreeMeasure data wf selection childSelection d parent
        ∂freeBlockMeasure data wf selection second d

def orderedAbsoluteIntegral (Q : OI → ℝ) : ℝ≥0∞ :=
  ∫⁻ clocks : Times, ∫⁻ allFixed : Fixed,
    ∫⁻ parent, ∫⁻ free, ∫⁻ fixed,
      ‖Q (fullSourceReader data wf selection childSelection d parent free fixed allFixed clocks)‖ₑ
        ∂childFixedFiber data wf selection childSelection d parent free
        ∂childFreeMeasure data wf selection childSelection d parent
        ∂freeBlockMeasure data wf selection second d

private theorem integral_native_ordered (F : NI → ℝ)
    (hF : Integrable F (nativeInputMeasure data wf selection childSelection d)) :
    (∫ input, F input ∂nativeInputMeasure data wf selection childSelection d) =
      ∫ clocks : Times, ∫ allFixed : Fixed,
        ∫ parent, ∫ roots : RF, ∫ untouched : UX,
          F (((parent, (roots, untouched)), allFixed), clocks)
            ∂(volume : Measure UX) ∂(volume : Measure RF)
            ∂freeBlockMeasure data wf selection second d := by
  calc
    _ = ∫ clocks : Times, ∫ blockFixed : NB × Fixed, F (blockFixed, clocks)
        ∂(nativeBlockMeasure data wf selection childSelection d).prod volume :=
      integral_prod_symm _ hF
    _ = ∫ clocks : Times, ∫ allFixed : Fixed, ∫ block : NB,
        F ((block, allFixed), clocks) ∂nativeBlockMeasure data wf selection childSelection d := by
      apply integral_congr_ae
      filter_upwards [hF.prod_left_ae] with clocks hClocks
      exact integral_prod_symm _ hClocks
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF.prod_left_ae] with clocks hClocks
      apply integral_congr_ae
      filter_upwards [hClocks.prod_left_ae] with allFixed hBlock
      calc
        _ = ∫ parent, ∫ pair : RF × UX,
            F (((parent, pair), allFixed), clocks)
              ∂(volume : Measure (RF × UX))
              ∂freeBlockMeasure data wf selection second d := integral_prod _ hBlock
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hBlock.prod_right_ae] with parent hParent
          exact integral_prod _ hParent

private theorem lintegral_native_enorm_ordered (F : NI → ℝ)
    (hF : Integrable F (nativeInputMeasure data wf selection childSelection d)) :
    (∫⁻ input, ‖F input‖ₑ ∂nativeInputMeasure data wf selection childSelection d) =
      ∫⁻ clocks : Times, ∫⁻ allFixed : Fixed,
        ∫⁻ parent, ∫⁻ roots : RF, ∫⁻ untouched : UX,
          ‖F (((parent, (roots, untouched)), allFixed), clocks)‖ₑ
            ∂(volume : Measure UX) ∂(volume : Measure RF)
            ∂freeBlockMeasure data wf selection second d := by
  calc
    _ = ∫⁻ clocks : Times, ∫⁻ blockFixed : NB × Fixed, ‖F (blockFixed, clocks)‖ₑ
        ∂(nativeBlockMeasure data wf selection childSelection d).prod volume :=
      lintegral_prod_symm _ hF.aestronglyMeasurable.enorm
    _ = ∫⁻ clocks : Times, ∫⁻ allFixed : Fixed, ∫⁻ block : NB,
        ‖F ((block, allFixed), clocks)‖ₑ ∂nativeBlockMeasure data wf selection childSelection d := by
      apply lintegral_congr_ae
      filter_upwards [hF.prod_left_ae] with clocks hClocks
      exact lintegral_prod_symm _ hClocks.aestronglyMeasurable.enorm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hF.prod_left_ae] with clocks hClocks
      apply lintegral_congr_ae
      filter_upwards [hClocks.prod_left_ae] with allFixed hBlock
      calc
        _ = ∫⁻ parent, ∫⁻ pair : RF × UX,
            ‖F (((parent, pair), allFixed), clocks)‖ₑ
              ∂(volume : Measure (RF × UX))
              ∂freeBlockMeasure data wf selection second d :=
          lintegral_prod _ hBlock.aestronglyMeasurable.enorm
        _ = _ := by
          apply lintegral_congr_ae
          filter_upwards [hBlock.prod_right_ae] with parent hParent
          exact lintegral_prod _ hParent.aestronglyMeasurable.enorm

private theorem orderedIntegral_eq_nativeOrdered (Q : OI → ℝ) :
    orderedIntegral data wf selection childSelection d Q =
      ∫ clocks : Times, ∫ allFixed : Fixed,
        ∫ parent, ∫ roots : RF, ∫ untouched : UX,
          Q (sourceReader data wf selection childSelection d
            (((parent, (roots, untouched)), allFixed), clocks))
            ∂(volume : Measure UX) ∂(volume : Measure RF)
            ∂freeBlockMeasure data wf selection second d := by
  unfold orderedIntegral
  apply integral_congr_ae
  filter_upwards [] with clocks
  apply integral_congr_ae
  filter_upwards [] with allFixed
  apply integral_congr_ae
  filter_upwards [] with parent
  exact integral_childKernels_native data wf selection childSelection d parent
    (fun pair => Q (fullSourceReader data wf selection childSelection d
      parent pair.1 pair.2 allFixed clocks))

private theorem orderedAbsoluteIntegral_eq_nativeOrdered (Q : OI → ℝ) :
    orderedAbsoluteIntegral data wf selection childSelection d Q =
      ∫⁻ clocks : Times, ∫⁻ allFixed : Fixed,
        ∫⁻ parent, ∫⁻ roots : RF, ∫⁻ untouched : UX,
          ‖Q (sourceReader data wf selection childSelection d
            (((parent, (roots, untouched)), allFixed), clocks))‖ₑ
            ∂(volume : Measure UX) ∂(volume : Measure RF)
            ∂freeBlockMeasure data wf selection second d := by
  unfold orderedAbsoluteIntegral
  apply lintegral_congr
  intro clocks
  apply lintegral_congr
  intro allFixed
  apply lintegral_congr
  intro parent
  exact lintegral_childKernels_native data wf selection childSelection d parent
    (fun pair => ‖Q (fullSourceReader data wf selection childSelection d
      parent pair.1 pair.2 allFixed clocks)‖ₑ)

/-- Original joint L1 proves the actual ordered signed source identity. -/
theorem orderedIntegral_eq_original {Q : OI → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf selection childSelection d)) :
    orderedIntegral data wf selection childSelection d Q =
      ∫ original, Q original ∂originalInputMeasure data wf selection childSelection d := by
  have nativeL1 := integrable_sourceReader_comp data wf selection childSelection d hQ
  exact (orderedIntegral_eq_nativeOrdered data wf selection childSelection d Q).trans
    ((integral_native_ordered data wf selection childSelection d
      (Q ∘ sourceReader data wf selection childSelection d) nativeL1).symm.trans
        (integral_sourceReader data wf selection childSelection d hQ))

/-- The same original L1 proves finite ordered absolute pairing; no slice premise. -/
theorem orderedAbsoluteIntegral_lt_top {Q : OI → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf selection childSelection d)) :
    orderedAbsoluteIntegral data wf selection childSelection d Q < ∞ := by
  have nativeL1 := integrable_sourceReader_comp data wf selection childSelection d hQ
  have agreement := (orderedAbsoluteIntegral_eq_nativeOrdered
    data wf selection childSelection d Q).trans
      (lintegral_native_enorm_ordered data wf selection childSelection d
        (Q ∘ sourceReader data wf selection childSelection d) nativeL1).symm
  rw [agreement]
  exact nativeL1.hasFiniteIntegral

end

end Boltzmann.Molecule.ActualFixedChildJointPairing
