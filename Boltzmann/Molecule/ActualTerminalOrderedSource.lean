module

public import Boltzmann.Molecule.ActualTerminalRootGrouping
public import Boltzmann.Molecule.Definition818ActualComponentProductCoordinates
public import Boltzmann.Molecule.Definition818FiniteOrderedJointIntegral

/-!
# Whole original chain source in actual terminal order, with every signed clock

For the cutting induction of Proposition 8.18, pair each actual terminal's
native untouched STAR and single owned original roots with that terminal's
literal signed atom clocks. The existing complete-component enumeration
orders this independently defined finite product. Exact measure transport
then gives the SAME jointly measurable observable on the original chain
source, without factoring that observable, dropping empty components,
integrating supplied fixed ends, or resampling an earlier class root.

This is the whole-source Tonelli step. Identifying the terminal selected
chains and earlier-root copies with the paper's native terminal operators,
and their common remaining-profile limit, are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalOrderedSource

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalClassStarSource
open ActualTerminalRootGrouping ActualComponentProductCoordinates
open FiniteOrderedJointIntegral
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod
    (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- The original full-real source, with only its STAR coordinates replaced
by the independently defined genuine original-chain source. -/
abbrev SourceVariables := PhaseBlocks tree d × Definition73RealAtomTimes data.incidence

def sourceMeasure : Measure (SourceVariables tree d) :=
  (blockMeasure tree d).prod (volume : Measure (Definition73RealAtomTimes data.incidence))

abbrev RootSourceVariables := RootBlocks tree d × Definition73RealAtomTimes data.incidence

def rootSourceMeasure : Measure (RootSourceVariables tree d) :=
  (rootBlockMeasure tree d).prod
    (volume : Measure (Definition73RealAtomTimes data.incidence))

def rootSourceReader (input : RootSourceVariables tree d) : SourceVariables tree d :=
  (rootBlockReader tree d input.1, input.2)

theorem measurePreserving_rootSourceReader :
    MeasurePreserving (rootSourceReader tree d) (rootSourceMeasure tree d)
      (sourceMeasure tree d) := by
  letI : SigmaFinite (rootBlockMeasure tree d) := by
    unfold rootBlockMeasure
    infer_instance
  exact (measurePreserving_rootBlockReader tree d).prod (MeasurePreserving.id _)

/-- The literal original clocks grouped by their actual terminal atoms. -/
def timeGrouping : Definition73RealAtomTimes data.incidence ≃ᵐ
    (∀ terminal : TerminalComponent tree,
      Definition73RealAtomTimes (terminalData tree terminal).incidence) :=
  (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.Atom => ℝ)
    (terminalAtomSigmaEquiv tree)).symm.trans
      (MeasurableEquiv.piCurry (fun terminal
        (_ : (terminalData tree terminal).incidence.Atom) => ℝ))

theorem timeGrouping_apply (times : Definition73RealAtomTimes data.incidence)
    (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom) :
    timeGrouping tree times terminal atom = times (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) :=
  rfl

theorem measurePreserving_timeGrouping :
    MeasurePreserving (timeGrouping tree)
      (volume : Measure (Definition73RealAtomTimes data.incidence))
      (Measure.pi fun terminal : TerminalComponent tree =>
        (volume : Measure (Definition73RealAtomTimes (terminalData tree terminal).incidence))) := by
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : data.incidence.Atom => ℝ) (terminalAtomSigmaEquiv tree)
  have curry := measurePreserving_finitePiCurry
    (fun terminal (_ : (terminalData tree terminal).incidence.Atom) =>
      (volume : Measure ℝ))
  exact curry.comp (MeasurePreserving.symm _ reindex)

abbrev TerminalPhaseBlock (terminal : TerminalComponent tree) :=
  (UntouchedOwned tree terminal → PhasePoint d) × (OwnedClass tree terminal → PhasePoint d)

def terminalPhaseMeasure (terminal : TerminalComponent tree) :
    Measure (TerminalPhaseBlock tree d terminal) :=
  (volume : Measure (UntouchedOwned tree terminal → PhasePoint d)).prod
    (volume : Measure (OwnedClass tree terminal → PhasePoint d))

abbrev TerminalBlock (terminal : TerminalComponent tree) :=
  TerminalPhaseBlock tree d terminal ×
    Definition73RealAtomTimes (terminalData tree terminal).incidence

/-- Independent native owner/untouched/time factor; it is not a pushed
forward original source used as a definition of a terminal kernel. -/
def terminalMeasure (terminal : TerminalComponent tree) :
    Measure (TerminalBlock tree d terminal) :=
  (terminalPhaseMeasure tree d terminal).prod
    (volume : Measure (Definition73RealAtomTimes (terminalData tree terminal).incidence))

private instance terminalPhaseMeasure_sigmaFinite (terminal : TerminalComponent tree) :
    SigmaFinite (terminalPhaseMeasure tree d terminal) := by
  unfold terminalPhaseMeasure
  infer_instance

private instance terminalMeasure_sigmaFinite (terminal : TerminalComponent tree) :
    SigmaFinite (terminalMeasure tree d terminal) := by
  unfold terminalMeasure
  infer_instance

def phaseGrouping : RootBlocks tree d ≃ᵐ
    (∀ terminal : TerminalComponent tree, TerminalPhaseBlock tree d terminal) :=
  (groupedRootJoin tree d).symm.trans
    (dependentPiProdMeasurableEquiv
      (fun terminal => UntouchedOwned tree terminal → PhasePoint d)
      (fun terminal => OwnedClass tree terminal → PhasePoint d))

theorem measurePreserving_phaseGrouping :
    MeasurePreserving (phaseGrouping tree d) (rootBlockMeasure tree d)
      (Measure.pi (terminalPhaseMeasure tree d)) :=
  (measurePreserving_dependentPiProdMeasurableEquiv
    (fun terminal => (volume : Measure (UntouchedOwned tree terminal → PhasePoint d)))
    (fun terminal => (volume : Measure (OwnedClass tree terminal → PhasePoint d)))).comp
      (MeasurePreserving.symm _ (measurePreserving_groupedRootJoin tree d))

/-- Pair all original roots and unchanged signed clocks by actual terminal. -/
def sourceGrouping : RootSourceVariables tree d ≃ᵐ
    (∀ terminal : TerminalComponent tree, TerminalBlock tree d terminal) :=
  (MeasurableEquiv.prodCongr (phaseGrouping tree d) (timeGrouping tree)).trans
    (dependentPiProdMeasurableEquiv
      (TerminalPhaseBlock tree d)
      (fun terminal => Definition73RealAtomTimes (terminalData tree terminal).incidence))

theorem sourceGrouping_owned (input : RootSourceVariables tree d)
    (terminal : TerminalComponent tree) (edgeClass : OwnedClass tree terminal) :
    (sourceGrouping tree d input terminal).1.2 edgeClass = input.1.2 edgeClass.val :=
  rootGrouping_apply tree d input.1.2 terminal edgeClass

theorem sourceGrouping_untouched (input : RootSourceVariables tree d)
    (terminal : TerminalComponent tree) (edge : UntouchedOwned tree terminal) :
    (sourceGrouping tree d input terminal).1.1 edge = input.1.1 edge.val :=
  untouchedGrouping_apply tree d input.1.1 terminal edge

theorem sourceGrouping_time (input : RootSourceVariables tree d)
    (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom) :
    (sourceGrouping tree d input terminal).2 atom =
      input.2 (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) := rfl

theorem measurePreserving_sourceGrouping :
    MeasurePreserving (sourceGrouping tree d) (rootSourceMeasure tree d)
      (Measure.pi (terminalMeasure tree d)) := by
  letI : SigmaFinite (rootBlockMeasure tree d) := by
    unfold rootBlockMeasure
    infer_instance
  exact (measurePreserving_dependentPiProdMeasurableEquiv
    (terminalPhaseMeasure tree d)
    (fun terminal =>
      (volume : Measure (Definition73RealAtomTimes (terminalData tree terminal).incidence)))).comp
        ((measurePreserving_phaseGrouping tree d).prod (measurePreserving_timeGrouping tree))

def sourceReader (input : ∀ terminal : TerminalComponent tree, TerminalBlock tree d terminal) :
    SourceVariables tree d := rootSourceReader tree d ((sourceGrouping tree d).symm input)

theorem measurePreserving_sourceReader :
    MeasurePreserving (sourceReader tree d) (Measure.pi (terminalMeasure tree d))
      (sourceMeasure tree d) :=
  (measurePreserving_rootSourceReader tree d).comp
    (MeasurePreserving.symm _ (measurePreserving_sourceGrouping tree d))

/-- The independently defined whole original-chain source is integrated
in the actual free-before-fixed complete-component order, with SAME Q. -/
theorem lintegral_source_eq_ordered
    (Q : SourceVariables tree d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ input, Q input ∂sourceMeasure tree d) =
      orderedLIntegral (terminalEquivFin tree) (terminalMeasure tree d)
        (fun input => Q (sourceReader tree d input)) := by
  have measurableReader := (measurePreserving_sourceReader tree d).measurable
  calc
    _ = ∫⁻ input, Q (sourceReader tree d input) ∂Measure.pi (terminalMeasure tree d) := by
      rw [← (measurePreserving_sourceReader tree d).map_eq]
      exact lintegral_map hQ measurableReader
    _ = _ := lintegral_pi_eq_ordered (terminalEquivFin tree)
      (terminalMeasure tree d) _ (hQ.comp measurableReader)

/-- All original fixed phases remain supplied parameters of the SAME
whole all-edge/time observable, rather than extra terminal integrations. -/
theorem lintegral_originalState_eq_ordered
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ input, Q (allEdgeReader tree d fixed input.1, input.2) ∂sourceMeasure tree d) =
      orderedLIntegral (terminalEquivFin tree) (terminalMeasure tree d)
        (fun input => Q (allEdgeReader tree d fixed (sourceReader tree d input).1,
          (sourceReader tree d input).2)) :=
  lintegral_source_eq_ordered tree d _
    (hQ.comp (((measurable_allEdgeReader tree d fixed).comp measurable_fst).prodMk measurable_snd))

end

end Boltzmann.Molecule.ActualTerminalOrderedSource
