module

public import Boltzmann.Estimates.Prop1217ActualSingletonConditionalCompatibility
public import Boltzmann.Molecule.ActualThreeNativeOConsumer
public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryMeasurability

/-!
# The actual Three native O operator preserves the original terminal joint law

The genuine original-source/native-O identity is strengthened to retain
both the complete original state and the independently integrated native
terminal state in one arbitrary measurable test. The native source's own
every-input contact and the actual conditional original source identify
its entire terminal state, not just an atom phase marginal.

All geometry, fixed-side cases and presentation alignment are produced
by the existing actual whole-Three copy construction. The original past
and full suffix remain in wholeSourceRest, with their actual mass. This
is one terminal's joint source identity, not an independent fixed-tail law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualCutTreeRegularContact ActualTerminalCoordinateChart
open ActualTerminalBoundaryCausality ActualTerminalBoundaryMeasurability
open ActualThreeOriginalAtomReadback ActualNonownerNativeCopyFactor ActualThreeNativeOConsumer
open ActualNativeOneFixedOInsertion BackwardPrefixSuccessor IntermediateRegularSource
open FixedTopLiveLineSurface RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open FixedTopContactSupport RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem measurable_terminal_read
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (d : ℕ) (terminal : TerminalComponent tree) :
    Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      terminalState tree d (definition73RestrictFixedPhase d data.incidence original.1)
        (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal) := by
  have hfixed : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73RestrictFixedPhase d data.incidence original.1) := by
    unfold definition73RestrictFixedPhase
    fun_prop
  have hinput : Measurable (fun original : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      (definition73RestrictStarPhase d data.incidence original.1, original.2)) := by
    unfold definition73RestrictStarPhase
    fun_prop
  have hinputs := (terminalMeasurableEquiv tree d).measurable.comp hinput
  have hcurrent := (measurable_pi_apply terminal).comp hinputs
  have hboundary := ((measurable_pi_apply terminal).comp
    (measurable_terminalFixedParameters tree d)).comp (hfixed.prodMk hinputs)
  exact ((definition73StarFixedPhaseMeasurableEquiv d (terminalData tree terminal).incidence).measurable.comp
    (hcurrent.fst.prodMk hboundary)).prodMk hcurrent.snd

private theorem bottom_contact {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (p : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (fixed : FixedBottomPhase d M) :
    ∀ᵐ state ∂retainedFixedBottomKernel schedule p epsilon fixed,
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon := by
  have hregular : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom => (p atom).measurableSet_definition73RegularContactStateSet epsilon
  have hbad : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ¬ ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := hregular.compl
  rw [ae_iff, retainedFixedBottomKernel_apply schedule p epsilon fixed hbad]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact Filter.Eventually.of_forall fun other =>
    ae_iff.mp (schedule.ae_definition73RawBottomBoundaryKernel_contact path p epsilon
      ((bottomSplit d M).symm (fixed, other)))

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (terminal : TerminalComponent tree)

local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "Native" => Definition73AllEdgeRealAssociatedVariables d N
local notation "nativePath" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)
local notation "nativeSchedule" =>
  RawIncidence.ParentAcyclic.definition73AtomLinearization
    (MoleculeData.WellFormed.parentAcyclic (terminalWellFormed tree terminal))
local notation "read" => fun original : State => terminalState tree d
  (definition73RestrictFixedPhase d data.incidence (Prod.fst original))
  (definition73RestrictStarPhase d data.incidence (Prod.fst original), Prod.snd original) terminal

private theorem rest_replaces_terminal
    (one : (N).atomCount = 1) (atom : (N).Atom)
    (kind : (N).atomKind atom = .O)
    (nativeP : (N).Definition73AtomBranchPresentationFamily)
    (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
    (direct : Direct (terminalPresentations tree chosen terminal atom) (nativeP atom))
    {epsilon : ℝ} (he : 0 < epsilon)
    (spectators : Spectators d
      (actualBottomOwnerPair schedule chosen
        (schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩))).2
      (actualBottomOwnerPair schedule chosen
        (schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩))).1)
    (native : Native)
    (contact : ∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon)
    {Q : State × Native → ℝ≥0∞} (hQ : Measurable Q) :
    wholeSourceRest tree schedule terminal atom chosen epsilon spectators
        (fun original => Q (original, read original)) ((nativeP atom).kernelOutputCoordinates native) =
      wholeSourceRest tree schedule terminal atom chosen epsilon spectators
        (fun original => Q (original, native)) ((nativeP atom).kernelOutputCoordinates native) := by
  let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
  let output := (nativeP atom).kernelOutputCoordinates native
  let owners := actualBottomOwnerPair schedule chosen index
  let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
  let live := topState owners.2 owners.1 distinct.symm output.1.1 spectators output.1.2
  have hread : Measurable (fun original : State => Q (original, read original)) :=
    hQ.comp (measurable_id.prodMk (measurable_terminal_read tree d terminal))
  have hnative : Measurable (fun original : State => Q (original, native)) :=
    hQ.comp (measurable_id.prodMk measurable_const)
  have own := contact atom
  change native.2 atom ∈ definition73IncomingTimes _ _ ∧ _ = epsilon ∧ _ = _ at own
  have unchanged : (nativeP atom).outgoingPhasePair native.1 =
      (nativeP atom).incomingPhasePair native.1 := by
    simpa only [kind, definition73SerialOutput] using own.2.2
  have strict : output.2 ∈ definition73IncomingTimes
      (output.1.1.1 - output.1.2.1) (output.1.1.2 - output.1.2.2) := by
    change native.2 atom ∈ definition73IncomingTimes
      (((nativeP atom).outgoingPhasePair native.1).1.1 - ((nativeP atom).outgoingPhasePair native.1).2.1)
      (((nativeP atom).outgoingPhasePair native.1).1.2 - ((nativeP atom).outgoingPhasePair native.1).2.2)
    rw [unchanged]
    exact own.1
  have radius : ‖output.1.1.1 - output.1.2.1 +
      output.2 • (output.1.1.2 - output.1.2.2)‖ = epsilon := by
    change ‖((nativeP atom).outgoingPhasePair native.1).1.1 -
      ((nativeP atom).outgoingPhasePair native.1).2.1 + native.2 atom •
        (((nativeP atom).outgoingPhasePair native.1).1.2 -
          ((nativeP atom).outgoingPhasePair native.1).2.2)‖ = epsilon
    rw [unchanged]
    exact own.2.1
  have originalKind : data.incidence.atomKind (schedule.atomAt index) = .O :=
    (congrArg data.incidence.atomKind
      (schedule.atomAt_indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩))).trans
        ((terminalAtomSigmaEquiv_kind tree terminal atom).trans kind)
  have pair : (terminalPresentations tree chosen terminal atom).outgoingPhasePair native.1 =
      actualTopOutputPair schedule chosen index live := by
    rw [outgoingPhasePair_eq_of_direct direct]
    exact (Prod.ext (topState_second _ _ _ _ _ _) (topState_first _ _ _ _ _ _)).symm
  have left := q1217_actual_native_O_rest_source schedule wf.linePathWellFormed chosen index
    originalKind epsilon spectators 0 output strict radius hread
  have right := q1217_actual_native_O_rest_source schedule wf.linePathWellFormed chosen index
    originalKind epsilon spectators 0 output strict radius hnative
  change wholeSourceRest tree schedule terminal atom chosen epsilon spectators
    (fun original => Q (original, read original)) output = _
  change _ = ∫⁻ original, Q (original, read original)
    ∂intermediateRegularStateKernel schedule wf.linePathWellFormed chosen epsilon
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) live at left
  change _ = ∫⁻ original, Q (original, native)
    ∂intermediateRegularStateKernel schedule wf.linePathWellFormed chosen epsilon
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) live at right
  exact left.trans ((q1217_actual_singleton_conditional_joint tree terminal one d schedule
    chosen nativeP he native contact atom live pair Q).trans right.symm)

/-- The actual whole-Three O copy has its genuine native source jointly
with the complete original state. Geometry and ordered presentations are
produced before Q, on either actual fixed side, with the true rest mass. -/
theorem q1217_actual_three_native_joint_source
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (shape : (N).PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ (atom : (N).Atom) (nativeP : (N).Definition73AtomBranchPresentationFamily)
      (chosen : data.incidence.Definition73AtomBranchPresentationFamily),
      (N).atomCount = 1 ∧ (∀ other : (N).Atom, other = atom) ∧ (N).atomKind atom = .O ∧
      (∀ edge : (N).Edge, edge ∈ (N).fixedEndEdges ↔ edge = (nativeFixed tree terminal copy).val) ∧
      Direct (terminalPresentations tree chosen terminal atom) (nativeP atom) ∧
      let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
      let owners := actualBottomOwnerPair schedule chosen index
      ((nativeFixed tree terminal copy).val = (nativeP atom).bottomEdgeAtSlot 0 ∧
        (nativeStar tree terminal copy).val = (nativeP atom).topEdgeAtSlot 0 ∧
        ∀ (Q : State × Native → ℝ≥0∞), Measurable Q →
          (∫⁻ original, Q (original, read original)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ spectators : Spectators d owners.2 owners.1,
            ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
              (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
                ∫⁻ native, wholeSourceRest tree schedule terminal atom chosen epsilon spectators
                    (fun original => Q (original, native)) ((nativeP atom).kernelOutputCoordinates native)
                  ∂retainedFixedBottomKernel nativeSchedule nativeP epsilon (fun _ => anchor))) ∨
      ((nativeFixed tree terminal copy).val = (nativeP atom).topEdgeAtSlot 0 ∧
        (nativeStar tree terminal copy).val = (nativeP atom).bottomEdgeAtSlot 0 ∧
        ∀ (Q : State × Native → ℝ≥0∞), Measurable Q →
          (∫⁻ original, Q (original, read original)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ spectators : Spectators d owners.2 owners.1,
            ∫⁻ anchor : PhasePoint d, ENNReal.ofReal (epsilon ^ (d - 1)) *
              (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) *
                ∫⁻ native, wholeSourceRest tree schedule terminal atom chosen epsilon spectators
                    (fun original => Q (original, native)) ((nativeP atom).kernelOutputCoordinates native)
                  ∂retainedFixedTopKernel nativeSchedule nativePath nativeP epsilon (fun _ => anchor))) := by
  obtain ⟨atom, nativeP, chosen, one, onlyAtom, kind, fixedCarrier, direct, alternatives⟩ :=
    exists_originalSource_eq_native_oneFixed_O tree schedule terminal presentations shape copy hd he
  refine ⟨atom, nativeP, chosen, one, onlyAtom, kind, fixedCarrier, direct, ?_⟩
  rcases alternatives with ⟨fixedSide, starSide, law⟩ | ⟨fixedSide, starSide, law⟩
  · refine Or.inl ⟨fixedSide, starSide, ?_⟩
    intro Q hQ
    have hread : Measurable (fun original : State => Q (original, read original)) :=
      hQ.comp (measurable_id.prodMk (measurable_terminal_read tree d terminal))
    rw [law _ hread]
    apply lintegral_congr
    intro spectators
    apply lintegral_congr
    intro anchor
    apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) * value))
    apply lintegral_congr_ae
    filter_upwards [bottom_contact nativeSchedule nativePath nativeP epsilon
      (fun _ => anchor)] with native contact
    exact rest_replaces_terminal tree schedule terminal one atom kind nativeP chosen direct
      he spectators native contact hQ
  · refine Or.inr ⟨fixedSide, starSide, ?_⟩
    intro Q hQ
    have hread : Measurable (fun original : State => Q (original, read original)) :=
      hQ.comp (measurable_id.prodMk (measurable_terminal_read tree d terminal))
    rw [law _ hread]
    apply lintegral_congr
    intro spectators
    apply lintegral_congr
    intro anchor
    apply congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d N epsilon) * value))
    apply lintegral_congr_ae
    filter_upwards [retainedFixedTopKernel_ae_contact nativeSchedule nativePath nativeP he
      (fun _ => anchor)] with native contact
    exact rest_replaces_terminal tree schedule terminal one atom kind nativeP chosen direct
      he spectators native contact hQ

end

end Boltzmann.HardSphere
