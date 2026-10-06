module

public import Boltzmann.Molecule.ActualNativeFreeSpine
public import Boltzmann.Molecule.ActualMixedFixedClockKernel
public import Boltzmann.Molecule.ActualOneAtomMixedFixedNormalization

/-!
# Unit mass of the actual normalized mixed-two O kept kernel

Use the SAME factory-chosen one-atom family and original TOP0/BOTTOM1
fixed carrier as mixedStepKernel. Its native kernel
is the map of the genuine signed overlap-clock law at EVERY supplied
fixed tuple. That law has mass at most one, including zero fibers.

The literal copied tuple and complete original recovery are retained.
The original fixed-child epsilon exponent is zero, so its factor is one
for every real epsilon and natural dimension. No joint-AE law is restricted
to a copied fiber, and no probability, regularity or finite-mass premise
is supplied. This is one actual kernel unit bound, not a whole-word,
physical-Delta, angular-integral or sharp (9.77) assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedTwoUnitKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open ReviewerP814MixedTwoNativeInsertion
open ActualFullOneAtomSource ActualOneAtomMixedOFixedSource
open ActualOneAtomMixedOFixedEvaluation ReviewerP814MixedFixedClockKernel
open OverlapClockKernel
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "awf" => generalCutOutputData_wellFormed source wf S true
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

private def copied (full : source.IsFull) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A)) :
    Definition73FixedPhaseConfiguration d (B) :=
  generalCutOutputFixedParameters source wf S d false
    (generalCutAnchoredParameters source wf S d (full_original_fixed source full d)
      (definition73RestrictStarPhase d (A) state.1, state.2))

/-- The genuine mixed-two kept block has normalized unit mass at most one
at EVERY supplied free state. The original mixed fixed labels and the
chosen factory remain literal; no source-AE or probability premise occurs. -/
theorem mixedStepKernel_unit_bound
    (full : source.IsFull) (shape : (B).PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (B).Port)
    (upperSide : (B).portSide upper = .top)
    (lowerSide : (B).portSide lower = .bottom)
    (upperFixed : (B).edgeForm ((B).portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : (B).edgeForm ((B).portEdge lower) = .nonemptyEnd .fixed)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
      (∫⁻ _output, (1 : ℝ≥0∞) ∂mixedStepKernel deletion full shape upper lower
        upperSide lowerSide upperFixed lowerFixed d epsilon state) ≤ 1 := by
  classical
  let witnesses := ReviewerP814MixedTwoActualFactoryConsumer.exists_actual_mixed_two_source_insertion
    deletion full shape upper lower upperSide lowerSide upperFixed lowerFixed
      (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule awf) (canonicalSchedule bwf)
      (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed) (canonicalFamily awf)
  let one := witnesses.choose
  let pB := witnesses.choose_spec.choose
  let bottomShape := witnesses.choose_spec.choose_spec.choose
  let fixedShape := witnesses.choose_spec.choose_spec.choose_spec.choose
  let schedule := canonicalSchedule bwf
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have kind : (B).atomKind atom = .O :=
    witnesses.choose_spec.choose_spec.choose_spec.choose_spec.1
  have normalization := ActualOneAtomMixedFixedNormalization.associatedEpsilonFactor_eq_one
    (d := d) atom (bwf).linePathWellFormed pB one bottomShape fixedShape epsilon
  let native := mixedFixedKernel (d := d) schedule (bwf).linePathWellFormed
    pB one bottomShape fixedShape epsilon
  letI := (pB atom).isSFiniteKernel_definition73RawAtomStateKernel (d := d) epsilon
  letI : IsSFiniteKernel native := by
    dsimp only [native, mixedFixedKernel]
    infer_instance
  have nativeBound (fixed : Definition73FixedPhaseConfiguration d (B)) :
      (∫⁻ _child, (1 : ℝ≥0∞) ∂native fixed) ≤ 1 := by
    let pair := fixedPairChart d (bwf).linePathWellFormed (pB atom) fixedShape fixed
    let seed := definition73BottomSeed
      ((bottomPairChart d (bwf).linePathWellFormed (pB atom) bottomShape).symm pair)
    have mapped : native fixed = (overlapClockKernel d (epsilon, pair)).map
        (fun time => (pB atom).updateAllEdgePhaseTimeState seed (pair, time)) :=
      mixedFixedKernel_eq_map_clock schedule (bwf).linePathWellFormed pB one
        bottomShape fixedShape kind epsilon fixed
    have updateMeasurable : Measurable (fun time : ℝ =>
        (pB atom).updateAllEdgePhaseTimeState seed (pair, time)) :=
      (pB atom).measurable_updateAllEdgePhaseTimeState.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lintegral_one, mapped, Measure.map_apply updateMeasurable MeasurableSet.univ]
    exact overlapClockKernel_mass_le_one epsilon pair
  have hcopied : Measurable (copied deletion full d) :=
    (measurable_generalCutOutputFixedParameters source wf S d false).comp
      ((measurable_generalCutAnchoredParameters source wf S d
        (full_original_fixed source full d)).comp
        (((measurable_definition73RestrictStarPhase d (A)).comp measurable_fst).prodMk
          measurable_snd))
  have read : (∫⁻ _output, (1 : ℝ≥0∞) ∂mixedStepKernel deletion full shape upper lower
      upperSide lowerSide upperFixed lowerFixed d epsilon state) =
      ∫⁻ _child, (1 : ℝ≥0∞) ∂native (copied deletion full d state) := by
    change (∫⁻ _output, (1 : ℝ≥0∞)
      ∂((Kernel.id.prod (native.comap (copied deletion full d) hcopied)).map
        (recoverOriginalCutPair source wf S d)) state) = _
    rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d)
      state measurable_const]
    exact Kernel.lintegral_id_prod measurable_const _ state
  rw [normalization, ENNReal.ofReal_one, one_mul, read]
  exact nativeBound (copied deletion full d state)

end

end Boltzmann.Molecule.ActualMixedTwoUnitKernel
