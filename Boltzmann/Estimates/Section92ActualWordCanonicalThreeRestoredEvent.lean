module

public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeGeometricEvent
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordGraph

/-!
# The original PLUS leaf restoration consumes its real C-three event

The regular-contact mask is almost everywhere one on the original
scheduled regular joint source. The original PLUS integral is exactly
the sum of its real cell/contact restored integrals. A nonzero such
restored test supplies its original chart support and cell by the existing
explicit reconstruction, whose transport is the SAME target state.
The original good-three event is then consumed on that target's actual
frame, with its already fixed gain/link alternatives and free parameters.
No target qualification or expected integral bound is imposed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordCanonicalThreeRestoredEvent

open Classical MeasureTheory Boltzmann.Molecule
open HardSphere HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open Section92ActualWordCanonicalThreeFrameReadback
open Section92ActualWordCanonicalThreeGeometricEvent
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree.P818 ActualODeletionContactReconstruction
open ActualODeletionPrefixClockBlock ActualNormalCNativeState
open scoped ENNReal BigOperators

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- This is an exact decomposition of the ORIGINAL PLUS integral. The
contact indicator does not replace it by a smaller integral, and the cell
indicators are the original legal word's actual partition. -/
theorem original_plus_integral_eq_sum_regular_restored
    (output : Output constants input) (hepsilon : 0 < epsilon)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (hQ : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence => ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw)))) :
    let Q := fun raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
    let regular : Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
      {raw | ∀ atom, raw ∈ (input.presentations atom).definition73RegularContactStateSet epsilon}
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d source.molecule.data.incidence epsilon) *
      (∫⁻ raw, Q raw ∂schedule.definition73ScheduledRegularJointMeasure input.presentations epsilon) =
      ∑ leaf : Leaf output.word,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (output.word.target leaf.1).incidence epsilon) *
          ∫⁻ raw, restoredObservable (output.word.trace leaf.1) schedule input.presentations epsilon
            ((allEdgeCell output leaf).indicator (regular.indicator Q)) raw
            ∂ActualNativeFreeSpine.actualSource (output.word.target leaf.1)
              (output.word.trace leaf.1).target_wellFormed d epsilon := by
  intro Q regular
  have measurableRegular : MeasurableSet regular := by
    simp only [regular, Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (input.presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  have mask : (∫⁻ raw, Q raw
      ∂schedule.definition73ScheduledRegularJointMeasure input.presentations epsilon) =
      ∫⁻ raw, regular.indicator Q raw
        ∂schedule.definition73ScheduledRegularJointMeasure input.presentations epsilon := by
    apply lintegral_congr_ae
    filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact (d := d)
      source.molecule.wellFormed.linePathWellFormed input.presentations epsilon] with raw contact
    exact (Set.indicator_of_mem (s := regular) contact Q).symm
  rw [mask]
  exact sourceIntegral_eq_sum_restored output hepsilon schedule input.presentations _
    (hQ.indicator measurableRegular)

private theorem restored_plus_nonzero_original_support
    (output : Output constants input) (leaf : Leaf output.word)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (hQ : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence => ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))))
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    let Q := fun raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
    let regular : Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
      {raw | ∀ atom, raw ∈ (input.presentations atom).definition73RegularContactStateSet epsilon}
    restoredObservable (output.word.trace leaf.1) schedule input.presentations epsilon
      ((allEdgeCell output leaf).indicator (regular.indicator Q)) state ≠ 0 →
      let original := prefixContactExpansion (output.word.trace leaf.1) input.presentations epsilon state
      let z := (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm original
      z ∈ input.support ∩ originalCell input output.word leaf ∧
        (output.word.trace leaf.1).stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full z) = state := by
  intro Q regular nonzero original z
  have measurableRegular : MeasurableSet regular := by
    simp only [regular, Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (input.presentations atom).measurableSet_definition73RegularContactStateSet epsilon
  have measurablePayload := (hQ.indicator measurableRegular).indicator
    (measurableSet_allEdgeCell output leaf)
  rw [restoredObservable_eq_indicator _ schedule input.presentations epsilon _ measurablePayload]
    at nonzero
  have prefixMember : state ∈ prefixContactSupport (output.word.trace leaf.1)
      input.presentations epsilon := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  rw [Set.indicator_of_mem prefixMember] at nonzero
  change (allEdgeCell output leaf).indicator (regular.indicator Q) original ≠ 0 at nonzero
  have inCell : original ∈ allEdgeCell output leaf := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  rw [Set.indicator_of_mem inCell] at nonzero
  have contact : original ∈ regular := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside _)
  rw [Set.indicator_of_mem contact] at nonzero
  have readOriginal : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full z =
      original := (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).apply_symm_apply _
  refine ⟨⟨⟨?_, ?_⟩, inCell⟩, ?_⟩
  · intro zero
    apply nonzero
    change ENNReal.ofReal (input.originalPlusQ z) = 0
    rw [zero, ENNReal.ofReal_zero]
  · rw [readOriginal]
    exact contact
  · rw [readOriginal]
    exact stateTransport_prefixContactExpansion _ input.presentations epsilon state

/-- The SAME original PLUS leaf's nonzero restored test supplies its
C-three event on the actual target frame. Both original payment witnesses
remain unchanged; no caller supplies membership in a target good cell. -/
theorem restored_original_plus_c_three_event_or_original_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (hQ : Measurable (fun raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence => ENNReal.ofReal (input.originalPlusQ
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw)))) :
    let Q := fun raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence =>
      ENNReal.ofReal (input.originalPlusQ
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw))
    let regular : Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
      {raw | ∀ atom, raw ∈ (input.presentations atom).definition73RegularContactStateSet epsilon}
    let restored := restoredObservable (output.word.trace leaf.1) schedule input.presentations epsilon
      ((allEdgeCell output leaf).indicator (regular.indicator Q))
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              ∀ (state : Definition73AllEdgeRealAssociatedVariables d
                  (output.word.target leaf.1).incidence),
                restored state ≠ 0 →
                let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                  (Finset.univ.erase s) d (actualComponentState output leaf no33B i d state)
                let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s
                  (actualComponentState output leaf no33B i d state)
                ∀ atom : fixed.incidence.Atom,
                  q1217ThreePortEvent atom port (farThreshold d epsilon) (nearThreshold d epsilon)
                    ((external.map fun pair => value.2 pair.1).getD 0)
                    ((external.map fun pair => (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0)
                    child := by
  intro Q regular restored
  rcases actual_c_three_geometric_event_or_original_payment output leaf no33B i X site
      lookup atoms three kind unselected with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · right; right
    obtain ⟨s, read, kindR, shape, port, nativeSlot, external, ownsExternal, event⟩ := native
    refine ⟨s, read, kindR, shape, port, nativeSlot, external, ownsExternal, ?_⟩
    intro state nonzero value child atom
    obtain ⟨inside, transport⟩ := restored_plus_nonzero_original_support
      output leaf schedule hQ state nonzero
    have selected := event
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
        (prefixContactExpansion (output.word.trace leaf.1) input.presentations epsilon state))
      inside atom
    simpa only [transport] using selected

end

end Boltzmann.Estimates.Section92ActualWordCanonicalThreeRestoredEvent
