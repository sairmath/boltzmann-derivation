module

public import Boltzmann.Molecule.ActualCutNativeCopyFactor
public import Boltzmann.Molecule.Definition814ActualStarVectorMeasureGluing

/-!
# Actual original vector source with native fixed-boundary copy factors

Insert the proved per-coordinate copied-end geometry and residual measure
equality into the existing whole original STAR source formula. Untouched
native volume is retained on BOTH sides, with all original fixed parameters
and the SAME arbitrary joint observable. The fixed factor is independently
specified by actual target boundary values before comparison with the source.

Only the vector-source part of (8.3)--(8.6) is asserted. The signed clock
tuple remains a parameter for the boundary construction; this theorem neither
integrates nor changes contact/radial factors or the original epsilon power.
Those factors can remain inside the same measurable test, but their native
kernel and common-limit identification is a separate step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutNativeVectorSource

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorChart OriginalVectorMeasure
open ActualCutStarVectorSplit ActualClassConditionalMeasure ActualCutClassProduct
open ActualStarVectorMeasureGluing ActualCutNativeCopyFactor
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "BF" => VectorPhaseBlocksOnSide data wf selection d true
local notation "BX" => VectorPhaseBlocksOnSide data wf selection d false

/-- Own untouched volume and the independently defined actual O-class
copy factors. The whole fiber is not a probability measure. -/
def actualFixedVectorFiber
    (fixed : Definition73FixedPhaseConfiguration d (Fixed)) : Measure BX :=
  (volume : Measure (UntouchedOnSide data wf selection false → PhasePoint d)).prod
    (Measure.pi fun edgeClass : AffectedOriginalClass wf.linePathWellFormed selection =>
      actualCopyProduct data wf selection edgeClass d fixed)

/-- The existing complete fixed block source equals the actual target
boundary product. No matching, positivity, finite mass or support premise. -/
theorem fixedVectorBlockFiber_eq_actualFixedVectorFiber
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (free : BF) (times : (Free).Atom → ℝ) :
    fixedVectorBlockFiber data wf selection d free =
      actualFixedVectorFiber data wf selection d
        (generalCutOutputFixedParameters data wf selection d false
          (generalCutAnchoredParameters data wf selection d originalFixed
            (vectorStarReader data wf selection d true free, times))) := by
  unfold fixedVectorBlockFiber actualFixedVectorFiber fixedClassCopyFiber
  apply congrArg (fun measure =>
    (volume : Measure (UntouchedOnSide data wf selection false → PhasePoint d)).prod measure)
  apply congrArg Measure.pi
  funext edgeClass
  have actual := actualFixedCopyFiber_eq_actualCopyProduct data wf selection edgeClass d
    originalFixed (vectorStarReader data wf selection d true free, times)
  have readback : freePhases data wf selection edgeClass d
      (vectorStarReader data wf selection d true free, times) = free.2 edgeClass := by
    funext bond
    exact vectorStarReader_bond data wf selection d true free edgeClass bond
  rw [readback] at actual
  exact actual

/-- Actual whole-source consumer: the same original all-edge observable
is integrated against the own-boundary copy factors, with untouched native
volume retained and without assuming a source law from the caller. -/
theorem lintegral_originalVectorOnly_actualNativeCopies
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : (Free).Atom → ℝ)
    {Q : Definition73AllEdgePhaseConfiguration d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ original, Q original
      ∂originalVectorOnlyMeasure wf.linePathWellFormed wf.parentAcyclic selection d originalFixed) =
      ∫⁻ free, ∫⁻ other,
        Q (originalVectorAllEdgeReader wf.linePathWellFormed selection d originalFixed
          (actualVectorBlockJoin data wf selection d (free, other)))
        ∂actualFixedVectorFiber data wf selection d
          (generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalFixed
              (vectorStarReader data wf selection d true free, times)))
        ∂freeVectorBlockMeasure data wf selection d := by
  rw [lintegral_originalVectorOnly_actualBlocks data wf selection d originalFixed hQ]
  apply lintegral_congr
  intro free
  rw [fixedVectorBlockFiber_eq_actualFixedVectorFiber data wf selection d originalFixed free times]

end

end Boltzmann.Molecule.ActualCutNativeVectorSource
