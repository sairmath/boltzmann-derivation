module

public import Boltzmann.Molecule.ActualThreeNativeOConsumer
public import Boltzmann.Molecule.ActualLiteralOAngularIntegral

/-!
# Literal Q_M 1_P in an actual whole-{3} native one-fixed O operator

This applies the actual all-edge source/native-O equality to the original
full literal Equation (7.8) input and the SAME measurable event. The exact
full-associated/all-edge measurable equivalence supplies the input match;
the real-time zero extension supplies the original clock domain. All
lowest-layer, label, layer-width, approximate-density and initial-link data
are unchanged. Their test measurability is proved by existing producers.

The original E_M, the one-contact epsilon^(d-1), and native E_N all remain
visible. The true backward-prefix and entire suffix still consume the
literal original test through the complete original-state decoder. There
is no new source equality, alignment, positivity or measurable-input premise.

The whole-{3} terminal and actual nonowner copy determine the bottom/top
alternative and exact nativeFixed/nativeStar labels. This is a necessary
literal-input application of the actual native operator identity, not full
terminal-order composition, full P8.18, or physical prescribed acceptance.
Ignored draft, uncompiled; ROOT owns verification and promotion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLiteralNativeOConsumer

open Classical MeasureTheory ProbabilityTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualNonownerNativeCopyFactor
open ActualThreeNativeOConsumer FixedTopLiveLineSurface BackwardPrefixSuccessor
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (terminal : TerminalComponent tree)

variable (hfull : data.IsFull) (lowest : 1 ≤ data.layers.bounds.ellLo)
  (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
  (fA : ApproximateOneParticleDensity d)
  {epsilon : ℝ} (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels epsilon)
  (event : Set (Definition73RealAssociatedVariables d data.incidence))

local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "nativePath" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)
local notation "nativeSchedule" =>
  RawIncidence.ParentAcyclic.definition73AtomLinearization
    (MoleculeData.WellFormed.parentAcyclic (terminalWellFormed tree terminal))
local notation "literalQ" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input hfull lowest labels tau fA initialLinks)
local notation "q" => event.indicator (fun input => ENNReal.ofReal (literalQ input))
local notation "sourceChart" =>
  definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) hfull
local notation "sourceQ" => (fun source : State => q (MeasurableEquiv.symm sourceChart source))
local notation "originalFactor" =>
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)

/-- Actual original literal Q_M 1_P, on its original complete real-time
domain, is consumed by the real terminal's native bottom- or top-fixed O
operator. Geometry and literal-input measurability are internally proved. -/
theorem exists_fullRegularAssociatedLIntegral_literal_indicator_native_O
    (shape : (N).PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (hd : 0 < d) (he : 0 < epsilon) (hevent : MeasurableSet event) :
    ∃ (atom : (N).Atom) (native : (N).Definition73AtomBranchPresentationFamily)
      (chosen : data.incidence.Definition73AtomBranchPresentationFamily),
      (N).atomCount = 1 ∧ (∀ other : (N).Atom, other = atom) ∧ (N).atomKind atom = .O ∧
      (∀ edge : (N).Edge, edge ∈ (N).fixedEndEdges ↔ edge = (nativeFixed tree terminal copy).val) ∧
      Direct (terminalPresentations tree chosen terminal atom) (native atom) ∧
      let index := schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
      let owners := actualBottomOwnerPair schedule chosen index
      ((nativeFixed tree terminal copy).val = (native atom).bottomEdgeAtSlot 0 ∧
        (nativeStar tree terminal copy).val = (native atom).topEdgeAtSlot 0 ∧
        schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
          presentations epsilon q =
          originalFactor *
            ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
              ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
                (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
                  ∫⁻ state, wholeSourceRest tree schedule terminal atom chosen epsilon
                      spectators sourceQ ((native atom).kernelOutputCoordinates state)
                    ∂(RetainedFixedBottomDisintegration.retainedFixedBottomKernel
                      nativeSchedule native epsilon (fun _ => anchor)))) ∨
      ((nativeFixed tree terminal copy).val = (native atom).topEdgeAtSlot 0 ∧
        (nativeStar tree terminal copy).val = (native atom).bottomEdgeAtSlot 0 ∧
        schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
          presentations epsilon q =
          originalFactor *
            ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
              ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
                (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
                  ∫⁻ state, wholeSourceRest tree schedule terminal atom chosen epsilon
                      spectators sourceQ ((native atom).kernelOutputCoordinates state)
                    ∂(RetainedFixedTopDisintegration.retainedFixedTopKernel
                      nativeSchedule nativePath native epsilon (fun _ => anchor)))) := by
  have hq : Measurable q :=
    (ENNReal.measurable_ofReal.comp
      (measurable_definition73RealTimeZeroExtension
        (measurable_definition73FullLiteralEquation78Input
          hfull lowest labels tau fA initialLinks))).indicator hevent
  have hsourceQ : Measurable sourceQ := hq.comp (sourceChart).symm.measurable
  have sourceMap : schedule.definition73FullRegularAssociatedMeasure
        hfull wf.linePathWellFormed presentations epsilon =
      (schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon).map
        (sourceChart).symm :=
    ((sourceChart).map_apply_eq_iff_map_symm_apply_eq).mp
      (schedule.definition73FullRegularAssociatedMeasure_map_allEdge
        hfull wf.linePathWellFormed presentations epsilon)
  have literalSource :
      schedule.definition73FullRegularAssociatedLIntegral hfull wf.linePathWellFormed
        presentations epsilon q =
      originalFactor * ∫⁻ source, sourceQ source
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
    unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
    rw [sourceMap, lintegral_map hq (sourceChart).symm.measurable]
  obtain ⟨atom, native, chosen, one, onlyAtom, kind, fixedCarrier, direct, nativeSource⟩ :=
    exists_originalSource_eq_native_oneFixed_O tree schedule terminal presentations shape copy hd he
  refine ⟨atom, native, chosen, one, onlyAtom, kind, fixedCarrier, direct, ?_⟩
  rcases nativeSource with ⟨fixedSlot, starSlot, bottom⟩ | ⟨fixedSlot, starSlot, top⟩
  · refine Or.inl ⟨fixedSlot, starSlot, ?_⟩
    exact literalSource.trans
      (congrArg (fun value : ℝ≥0∞ => originalFactor * value) (bottom sourceQ hsourceQ))
  · refine Or.inr ⟨fixedSlot, starSlot, ?_⟩
    exact literalSource.trans
      (congrArg (fun value : ℝ≥0∞ => originalFactor * value) (top sourceQ hsourceQ))

end

end Boltzmann.Molecule.ActualLiteralNativeOConsumer
