module

public import Boltzmann.Molecule.ActualTerminalNativeVectorLaw
public import Boltzmann.Molecule.ActualTerminalOrderedSource

/-!
# Recover the actual local roots without losing the complete continuation

The native vector law contains original selected chains and earlier-root
copies, not a fresh independent volume on every terminal STAR. Read the
untouched coordinates and the actual owner anchor to recover precisely the
local source roots. This is a measurable left inverse, including empty blocks.
Its measure law transports an arbitrary complete source continuation, so
later copied-boundary dependence is not replaced by an independent factor.

This is the vector-source step needed before the Section 9 native contact
operator call. No contact, flux, profile limit or factorization is assumed
or concluded here. All local signed clocks are retained unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNativeRootRecovery

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalOwnedChain ActualTerminalRootGrouping
open ActualTerminalStarBlocks ActualTerminalClassStarSource
open ActualTerminalNativeVectorLaw ActualTerminalOrderedSource
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)

/-- Recover each genuine local root at an existing actual original owner bond. -/
def rootRecover
    (phases : Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence) :
    RootInput tree terminal d :=
  let block := (terminalPhaseEquiv tree d terminal).symm phases
  (block.1, fun edgeClass => block.2 edgeClass.val
    (ownerBondEquiv tree terminal edgeClass
      (ownerAnchor tree edgeClass.val.val (splitClass_bondCount_positive tree edgeClass.val))))

theorem measurable_rootRecover : Measurable (rootRecover tree terminal d) := by
  refine ((terminalPhaseEquiv tree d terminal).symm.measurable.fst).prodMk ?_
  refine measurable_pi_iff.mpr fun edgeClass => ?_
  exact (measurable_pi_apply (ownerBondEquiv tree terminal edgeClass
    (ownerAnchor tree edgeClass.val.val (splitClass_bondCount_positive tree edgeClass.val)))).comp
    ((measurable_pi_apply edgeClass.val).comp
      (terminalPhaseEquiv tree d terminal).symm.measurable.snd)

theorem rootRecover_terminalReader
    (earlier : EarlierClass tree terminal → PhasePoint d)
    (input : RootInput tree terminal d) :
    rootRecover tree terminal d
      (terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input)) =
      input := by
  unfold rootRecover
  rw [MeasurableEquiv.symm_apply_apply]
  apply Prod.ext
  · rfl
  · funext edgeClass
    exact classRootReader_owned tree terminal d earlier input.2 edgeClass _

/-- This uses the proved independent chain/copy measure law, not just support. -/
theorem measurePreserving_rootRecover
    (earlier : EarlierClass tree terminal → PhasePoint d) :
    MeasurePreserving (rootRecover tree terminal d)
      (vectorMeasure tree terminal d earlier) (rootMeasure tree terminal d) := by
  refine ⟨measurable_rootRecover tree terminal d, ?_⟩
  rw [← (measurePreserving_terminalReader tree terminal d earlier).map_eq,
    Measure.map_map (measurable_rootRecover tree terminal d)
      (measurePreserving_terminalReader tree terminal d earlier).measurable]
  have same : (rootRecover tree terminal d ∘ fun input =>
      terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input)) =
      id := by
    funext input
    exact rootRecover_terminalReader tree terminal d earlier input
  rw [same, Measure.map_id]

/-- The SAME native STAR value and all recovered local roots are available
to a continuation; neither later dependence nor infinite lower integrals are lost. -/
theorem lintegral_native_with_recovered_roots
    (earlier : EarlierClass tree terminal → PhasePoint d)
    (H : RootInput tree terminal d ×
      Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ phases, H (rootRecover tree terminal d phases, phases)
      ∂vectorMeasure tree terminal d earlier) =
      ∫⁻ input, H (input,
        terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input))
        ∂rootMeasure tree terminal d := by
  have testMeasurable : Measurable (fun phases =>
      H (rootRecover tree terminal d phases, phases)) :=
    hH.comp ((measurable_rootRecover tree terminal d).prodMk measurable_id)
  refine (lintegral_vectorMeasure tree terminal d earlier
    (fun phases => H (rootRecover tree terminal d phases, phases)) testMeasurable).trans ?_
  apply lintegral_congr
  intro input
  rw [rootRecover_terminalReader]

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Recover exactly the terminal root/clock block, with all real clocks unchanged. -/
theorem measurePreserving_rootClockRecover
    (earlier : EarlierClass tree terminal → PhasePoint d) :
    MeasurePreserving
      (fun input : Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence ×
          Definition73RealAtomTimes (terminalData tree terminal).incidence =>
        (rootRecover tree terminal d input.1, input.2))
      ((vectorMeasure tree terminal d earlier).prod
        (volume : Measure (Definition73RealAtomTimes (terminalData tree terminal).incidence)))
      (terminalMeasure tree d terminal) := by
  letI : SigmaFinite (rootMeasure tree terminal d) := by
    unfold rootMeasure
    infer_instance
  letI : SFinite (vectorMeasure tree terminal d earlier) := by
    rw [← (measurePreserving_terminalReader tree terminal d earlier).map_eq]
    infer_instance
  exact (measurePreserving_rootRecover tree terminal d earlier).prod
    (MeasurePreserving.id _)

/-- Replace ONE actual local block inside the COMPLETE original source
reader. Its earlier copies are read from the same supplied global family;
all later blocks and every fixed-parameter-dependent observable stay inside Q. -/
theorem lintegral_complete_source_native
    (input : ∀ place : TerminalComponent tree, TerminalBlock tree d place)
    (Q : SourceVariables tree d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ block, Q (sourceReader tree d (Function.update input terminal block))
      ∂terminalMeasure tree d terminal) =
      ∫⁻ native,
        Q (sourceReader tree d (Function.update input terminal
          (rootRecover tree terminal d native.1, native.2)))
        ∂(vectorMeasure tree terminal d
            (fun edgeClass => (input (classOwner tree edgeClass.val)).1.2
              ⟨edgeClass.val, rfl⟩)).prod
          (volume : Measure (Definition73RealAtomTimes (terminalData tree terminal).incidence)) := by
  classical
  let earlier : EarlierClass tree terminal → PhasePoint d :=
    fun edgeClass => (input (classOwner tree edgeClass.val)).1.2 ⟨edgeClass.val, rfl⟩
  have updateMeasurable : Measurable (fun block : TerminalBlock tree d terminal =>
      Function.update input terminal block) := measurable_update input
  have testMeasurable := hQ.comp
    ((measurePreserving_sourceReader tree d).measurable.comp updateMeasurable)
  rw [← (measurePreserving_rootClockRecover tree terminal d earlier).map_eq]
  exact lintegral_map testMeasurable
    (measurePreserving_rootClockRecover tree terminal d earlier).measurable

end

end Boltzmann.Molecule.ActualTerminalNativeRootRecovery
