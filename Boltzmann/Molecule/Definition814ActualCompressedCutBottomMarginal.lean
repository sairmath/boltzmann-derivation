module

public import Boltzmann.Molecule.Definition73ActualSelectedClockContact
public import Boltzmann.Molecule.Definition814ActualRegularCompressedClockBlock
public import Boltzmann.Molecule.Definition73TerminalOriginalPhaseReadback
public import Boltzmann.Molecule.Definition814GeneralCutOutputBoundaryKernels

/-!
# Actual cut-bottom marginal after exact original O clock normalization

The independently constructed compressed source is restricted to the exact
event that every consumed original O input admits strict incoming contact.
Its pushforward is the actual source's transported cut-bottom marginal.
One original O atom contributes one clock mass even if both branches are
consumed. Failed contact fibers remain zero; empty selections remain intact.

The proof uses the actual source reconstruction with its original clock
laws. Only the cut-bottom reader is clock-independent. The full joint
output measure is then recovered by the existing genuine output boundary
kernels, retaining every signed clock and the SAME joint observable.

No independent native free/fixed marginal, mixed-fixed conditional law,
physical indicator, unrestricted Delta or Proposition 8.14 is asserted.
All atom kinds, natural dimensions, real radii and original bottom tuples
are retained, with no positivity, fullness or normalization premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCompressedCutBottomMarginal

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutOutputKernelComposition GeneralCutOutputBoundaryKernels
open GeneralCutSourceComponentJoint
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open CompressedPrefixCoordinates CompressedPrefixKernel ReducedOverlapPrefix
open SelectedClockRestoration SelectedClockPrefix HistoricalClockProduct
open TerminalOriginalPhaseReadback ActualSelectedClockContact
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ}

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Whole" =>
  RawIncidence.OvSegment.GeneralCutLinePath.generalCutIncidence hp ha selection
local notation "CP" => CompressedPrefix d schedule hp presentations selection
  (RawIncidence.atomCount data.incidence) le_rfl
local notation "decode" => decodeCompressedPrefix schedule hp presentations selection
  (RawIncidence.atomCount data.incidence) le_rfl
local notation "original" => terminalOriginalState schedule hp presentations
local notation "selected" => actualSelectedOverlapIndices schedule hp presentations selection
local notation "T" => generalCutTransportedBottom hp ha selection d

/-- The actual original selected-contact event, pulled back along the
proved causal decoder. It is not a physical time-ordering condition. -/
def compressedSelectedContactSet (epsilon : ℝ) : Set CP :=
  decode ⁻¹' selectedContactSet schedule hp presentations selected epsilon (M).atomCount le_rfl

/-- Read every literal cut bottom from the decoded original phase state.
No independent bottom input or arbitrary phase completion is introduced. -/
def compressedCutBottom (compressed : CP) :
    Definition73BottomEndPhaseConfiguration d Whole :=
  T (original (decode compressed))

private theorem measurableSet_compressedSelectedContactSet (epsilon : ℝ) :
    MeasurableSet (compressedSelectedContactSet (d := d)
      data wellFormed selection schedule presentations epsilon) :=
  (measurableSet_selectedContactSet schedule hp presentations selected epsilon
    (M).atomCount le_rfl).preimage
      (measurable_decodeCompressedPrefix schedule hp presentations selection (M).atomCount le_rfl)

private theorem measurable_compressedCutBottom :
    Measurable (compressedCutBottom (d := d)
      data wellFormed selection schedule presentations) := by
  exact (measurable_generalCutTransportedBottom hp ha selection d).comp
    (((definition73AtomOutputHistoryMeasurableEquiv hp presentations).symm.measurable.comp
      schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm.measurable).comp
        (measurable_decodeCompressedPrefix schedule hp presentations selection (M).atomCount le_rfl))

/-- Exact actual-source marginal at EVERY original bottom tuple. The
selected clock block has been integrated with its true zero/one mass,
not normalized or dropped. The retained compressed law remains correlated. -/
theorem map_rawBottomBoundary_transportedBottom_eq_restrict_compressed
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map T =
      ((compressedPrefixKernel (d := d) schedule hp presentations selection epsilon
        (M).atomCount le_rfl bottom).restrict
          (compressedSelectedContactSet data wellFormed selection schedule presentations epsilon)).map
            (compressedCutBottom data wellFormed selection schedule presentations) := by
  let event := compressedSelectedContactSet (d := d)
    data wellFormed selection schedule presentations epsilon
  let reader := compressedCutBottom (d := d)
    data wellFormed selection schedule presentations
  let source := compressedPrefixKernel (d := d) schedule hp presentations selection epsilon
    (M).atomCount le_rfl bottom
  have hevent : MeasurableSet event :=
    measurableSet_compressedSelectedContactSet data wellFormed selection schedule presentations epsilon
  have hreader : Measurable reader :=
    measurable_compressedCutBottom data wellFormed selection schedule presentations
  apply Measure.ext_of_lintegral _
  intro Q hQ
  change (∫⁻ state, Q state ∂(schedule.definition73RawBottomBoundaryKernel
    presentations epsilon bottom).map T) = ∫⁻ point, Q point ∂(source.restrict event).map reader
  rw [lintegral_map hQ (measurable_generalCutTransportedBottom hp ha selection d),
    lintegral_map hQ hreader]
  calc
    (∫⁻ state, Q (T state)
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom) =
      ∫⁻ compressed, ∫⁻ clocks,
        Q (T (original (restoreClocks (selectedBefore selected (M).atomCount le_rfl)
          clocks (decode compressed))))
        ∂clockBlockKernel schedule hp presentations selected epsilon (M).atomCount le_rfl
          (decode compressed) ∂source := by
      exact ActualRegularCompressedClockBlock.lintegral_actualRawBoundary_eq_compressed_clockBlock
        schedule hp presentations selection epsilon bottom
        (Q := fun state => Q (T state))
        (hQ.comp (measurable_generalCutTransportedBottom hp ha selection d))
    _ = ∫⁻ compressed, event.indicator (fun point => Q (reader point)) compressed ∂source := by
      apply lintegral_congr
      intro compressed
      have unchanged (clocks : selectedBefore selected (M).atomCount le_rfl → ℝ) :
          T (original (restoreClocks (selectedBefore selected (M).atomCount le_rfl)
            clocks (decode compressed))) = reader compressed := by
        exact congrArg (fun phases => definition73BottomEndPhaseRestriction
          (generalCutPhaseReader hp ha selection d phases))
            (terminalOriginalState_restoreClocks_phases schedule hp presentations
              (selectedBefore selected (M).atomCount le_rfl) clocks (decode compressed))
      simp_rw [unchanged]
      rw [lintegral_const, clockBlockKernel_mass_eq_indicator]
      by_cases contact : decode compressed ∈ selectedContactSet schedule hp presentations
          selected epsilon (M).atomCount le_rfl
      · have member : compressed ∈ event := contact
        rw [Set.indicator_of_mem contact, Set.indicator_of_mem member, mul_one]
      · have absent : compressed ∉ event := contact
        rw [Set.indicator_of_notMem contact, Set.indicator_of_notMem absent, mul_zero]
    _ = ∫⁻ compressed, Q (reader compressed) ∂source.restrict event :=
      lintegral_indicator hevent _

/-- The SAME full JOINT output law now has an explicitly evaluated
correlated outer marginal. Genuine free/fixed boundary fibers reconstruct
all signed clocks; no time-dependent observable was treated as constant. -/
theorem map_rawBottomBoundary_joint_eq_nativeBoundary_restrict_compressed
    (cutSchedule : (Whole).Definition73AtomLinearization)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        (generalCutJointOutputState data wellFormed selection ∘
          generalCutOriginalState hp ha selection) =
      generalCutRawOutputBottomJointKernel data wellFormed selection cutSchedule
        (generalCutOriginalBranchPresentationFamily hp ha selection presentations) epsilon ∘ₘ
          (((compressedPrefixKernel (d := d) schedule hp presentations selection epsilon
            (M).atomCount le_rfl bottom).restrict
              (compressedSelectedContactSet data wellFormed selection schedule presentations epsilon)).map
                (compressedCutBottom data wellFormed selection schedule presentations)) := by
  rw [map_rawBottomBoundary_generalCutSourceJoint_eq_componentBottom_comp
    data wellFormed selection schedule cutSchedule presentations epsilon bottom,
    generalCutSourceComponentBottomKernel_eq_rawOutputBottomJointKernel
      data wellFormed selection cutSchedule presentations epsilon,
    map_rawBottomBoundary_transportedBottom_eq_restrict_compressed
      data wellFormed selection schedule presentations epsilon bottom]

end

end Boltzmann.Molecule.ActualCompressedCutBottomMarginal
