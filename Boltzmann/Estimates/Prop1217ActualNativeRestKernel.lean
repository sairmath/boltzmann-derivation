module

public import Boltzmann.Estimates.Prop1217ActualThreeNativeJointSource

/-!
# A genuine S-finite kernel for the actual native past and complete future

Its inputs are the original spectators and complete native terminal state.
The actual native outgoing pair assembles the original live tuple; the
constructed original intermediate kernel supplies the complete past and
future. Joint measurability and S-finiteness precede every test function.

Every genuine singleton native input reads back that SAME complete actual
terminal when the real presentations agree directly. For O, the kernel's
integral equals the existing wholeSourceRest at every such native contact.
No new equality of source measures or normalized rest mass is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualThreeOriginalAtomReadback ActualCutTreeRegularContact
open BackwardPrefixSuccessor IntermediateRegularSource FixedTopLiveLineSurface
open ActualThreeNativeOConsumer ActualNativeOneFixedOInsertion
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
  (chosen : data.incidence.Definition73AtomBranchPresentationFamily)
  (nativeP : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)

local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Native" => Definition73AllEdgeRealAssociatedVariables d N
local notation "index" => schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
local notation "owners" => actualBottomOwnerPair schedule chosen index
local notation "distinct" => actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
local notation "Rest" => Spectators d (Prod.snd owners) (Prod.fst owners)
local notation "Top" => topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)

private theorem measurable_rest_live :
    Measurable (fun point : Rest × Native =>
      Top ((nativeP atom).outgoingPhasePair point.2.1).1 point.1
        ((nativeP atom).outgoingPhasePair point.2.1).2) := by
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d)
    owners.2 owners.1 (Ne.symm distinct)
  have hpair : Measurable (fun point : Rest × Native =>
      (nativeP atom).outgoingPhasePair point.2.1) :=
    (nativeP atom).measurable_outgoingPhasePair.comp (measurable_fst.comp measurable_snd)
  exact chart.symm.measurable.comp ((hpair.snd.prodMk hpair.fst).prodMk measurable_fst)

/-- The actual full original-state rest kernel. Spectators and the native
state are joint inputs, before any source test, event or physical cutoff. -/
def q1217ActualNativeRestKernel (epsilon : ℝ) : Kernel (Rest × Native) State :=
  (intermediateRegularStateKernel schedule wf.linePathWellFormed chosen epsilon
    (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index))).comap
      (fun point => Top ((nativeP atom).outgoingPhasePair point.2.1).1 point.1
        ((nativeP atom).outgoingPhasePair point.2.1).2)
      (measurable_rest_live tree schedule terminal atom chosen nativeP)

/-- S-finiteness is inherited from the independently constructed actual
past/full-future law, not postulated for a desired output measure. -/
theorem q1217_actual_native_rest_kernel_sfinite (epsilon : ℝ) :
    IsSFiniteKernel (q1217ActualNativeRestKernel (d := d)
      tree schedule terminal atom chosen nativeP epsilon) := by
  letI := isSFiniteKernel_intermediateRegularStateKernel (d := d)
    schedule wf.linePathWellFormed chosen epsilon
    (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index))
  unfold q1217ActualNativeRestKernel
  infer_instance

/-- Each genuine native singleton input produces original contact and
the SAME complete terminal, in its own actual conditional fiber. The
direct comparison is the one produced by the whole-Three source theorem. -/
theorem q1217_actual_native_rest_kernel_support
    (one : (N).atomCount = 1)
    (direct : Direct (terminalPresentations tree chosen terminal atom) (nativeP atom))
    {epsilon : ℝ} (he : 0 < epsilon) (spectators : Rest) (native : Native)
    (contact : ∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon) :
    ∀ᵐ original ∂q1217ActualNativeRestKernel tree schedule terminal atom chosen nativeP
        epsilon (spectators, native),
      (∀ originalAtom, original ∈ (chosen originalAtom).definition73RegularContactStateSet epsilon) ∧
      terminalState tree d (definition73RestrictFixedPhase d data.incidence original.1)
        (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal = native := by
  let live := Top ((nativeP atom).outgoingPhasePair native.1).1 spectators
    ((nativeP atom).outgoingPhasePair native.1).2
  have pair : (terminalPresentations tree chosen terminal atom).outgoingPhasePair native.1 =
      actualTopOutputPair schedule chosen index live := by
    rw [outgoingPhasePair_eq_of_direct direct]
    exact (Prod.ext (topState_second _ _ _ _ _ _) (topState_first _ _ _ _ _ _)).symm
  change ∀ᵐ original ∂intermediateRegularStateKernel schedule wf.linePathWellFormed chosen epsilon
    (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index)) live, _
  filter_upwards [q1217_actual_intermediate_native_contact schedule wf.linePathWellFormed chosen he
      (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index)) live,
    q1217_actual_singleton_conditional_state tree terminal one d schedule chosen nativeP he
      native contact atom live pair] with original originalContact same
  exact ⟨originalContact, same⟩

/-- At EVERY genuine native O state, the measurable kernel integral is
the existing literal original past/full-suffix rest, retaining the SAME
joint Q and real fiber mass. No direct presentation comparison is needed
for this coordinate formula. -/
theorem q1217_actual_native_rest_kernel_lintegral
    (kind : (N).atomKind atom = .O) (epsilon : ℝ) (spectators : Rest) (native : Native)
    (contact : ∀ other, native ∈ (nativeP other).definition73RegularContactStateSet epsilon)
    {Q : State × Native → ℝ≥0∞} (hQ : Measurable Q) :
    wholeSourceRest tree schedule terminal atom chosen epsilon spectators
        (fun original => Q (original, native)) ((nativeP atom).kernelOutputCoordinates native) =
      ∫⁻ original, Q (original, native) ∂q1217ActualNativeRestKernel
        tree schedule terminal atom chosen nativeP epsilon (spectators, native) := by
  let output := (nativeP atom).kernelOutputCoordinates native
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
  have hnative : Measurable (fun original : State => Q (original, native)) :=
    hQ.comp (measurable_id.prodMk measurable_const)
  exact q1217_actual_native_O_rest_source schedule wf.linePathWellFormed chosen index
    originalKind epsilon spectators 0 output strict radius hnative

end

end Boltzmann.HardSphere
