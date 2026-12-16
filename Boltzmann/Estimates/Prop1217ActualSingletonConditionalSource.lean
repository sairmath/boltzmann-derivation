module

public import Boltzmann.Estimates.Prop1217ActualSingletonTopVolume

/-!
# The genuine singleton native source inside every actual original fiber

At each original live input, the true intermediate source is zero or
unit Dirac at a genuine complete original state. Its actual singleton
terminal has the SAME outgoing pair. The independently defined native
backward kernel therefore has unit Dirac mass at that complete terminal.

This gives an exact iterated joint identity at EVERY input, for both C
and O and every nonnegative joint test. The real original conditional
mass remains; neither a source equality nor an independence assumption
is added. Other terminals and all original coordinates remain in the rest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualThreeOriginalAtomReadback ActualCutTreeRegularContact
open BackwardPrefixSuccessor IntermediateRegularSource RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem glue_restrict (d : ℕ) (M : RawIncidence)
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M _ _ ⟨edge, star⟩
  · exact definition73GlueFixedPhase_apply_fixed d M _ _
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf) (schedule : data.incidence.Definition73AtomLinearization)
  (terminal : TerminalComponent tree)
  (one : (terminalData tree terminal).incidence.atomCount = 1)
  (atom : (terminalData tree terminal).incidence.Atom)
  (p : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Native" => Definition73AllEdgeRealAssociatedVariables d N
local notation "Lines" => Definition73LinePhaseConfiguration d data.incidence
local notation "nativePath" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)
local notation "nativeSchedule" => RawIncidence.ParentAcyclic.definition73AtomLinearization
  (MoleculeData.WellFormed.parentAcyclic (terminalWellFormed tree terminal))
local notation "nativeP" => terminalPresentations tree p terminal
local notation "index" => schedule.indexOf (terminalAtomSigmaEquiv tree (Sigma.mk terminal atom))
local notation "read" => fun original : State => terminalState tree d
  (definition73RestrictFixedPhase d data.incidence (Prod.fst original))
  (definition73RestrictStarPhase d data.incidence (Prod.fst original), Prod.snd original) terminal

/-- In every actual intermediate fiber, the complete terminal can be
integrated against its OWN independently constructed native backward
kernel. Genuine original rest mass and the complete joint test remain. -/
theorem q1217_actual_singleton_conditional_native_source
    {epsilon : ℝ} (he : 0 < epsilon) (live : Lines) (Q : State × Native → ℝ≥0∞) :
    let source := intermediateRegularStateKernel schedule wf.linePathWellFormed p epsilon
      (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index)) live
    let chart := q1217ActualSingletonTopPhaseChart tree terminal one atom (nativeP atom)
    (∫⁻ original, Q (original, read original) ∂source) =
      ∫⁻ native, ∫⁻ original, Q (original, native) ∂source
        ∂backwardRegularStateKernel nativeSchedule nativePath nativeP epsilon
          (chart.symm (actualTopOutputPair schedule p index live)) := by
  intro source chart
  rcases q1217_actual_intermediate_zero_or_dirac schedule wf.linePathWellFormed p he
    (Fin.val index + 1) (Nat.succ_le_of_lt (Fin.isLt index)) live with
    zero | ⟨original, contact, _frontier, dirac⟩
  · change source = 0 at zero
    rw [zero]
    simp
  · change source = Measure.dirac original at dirac
    have outAE := q1217_actual_intermediate_output_pair schedule wf.linePathWellFormed p
      index epsilon live
    change ∀ᵐ state ∂source, _ at outAE
    rw [dirac] at outAE
    have output : (p (schedule.atomAt index)).outgoingPhasePair original.1 =
        actualTopOutputPair schedule p index live := by
      simpa only [ae_dirac_eq, Filter.eventually_pure] using outAE
    have glued : ∀ a, (definition73GlueFixedPhase d data.incidence
        (definition73RestrictFixedPhase d data.incidence original.1)
        (definition73RestrictStarPhase d data.incidence original.1), original.2) ∈
          (p a).definition73RegularContactStateSet epsilon := by
      rw [glue_restrict]
      exact contact
    have terminalRead := terminal_atom_readback_of_regular tree d p epsilon
      (definition73RestrictFixedPhase d data.incidence original.1)
      (definition73RestrictStarPhase d data.incidence original.1, original.2)
      glued terminal atom
    rw [glue_restrict] at terminalRead
    have reindex := congrArg (fun a => (p a).outgoingPhasePair original.1)
      (schedule.atomAt_indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩))
    have pair : (nativeP atom).outgoingPhasePair (read original).1 =
        actualTopOutputPair schedule p index live :=
      terminalRead.2.2.2.trans (reindex.symm.trans output)
    have top : (fun line => (read original).1 ((nativePath).lineEnds.topEndOf line).1) =
        chart.symm (actualTopOutputPair schedule p index live) := by
      apply chart.injective
      rw [chart.apply_symm_apply]
      exact (q1217_actual_singleton_top_phase_read tree terminal one atom
        (nativeP atom) (read original)).trans pair
    have nativeDirac := q1217_actual_backward_state_fixed_point nativeSchedule nativePath
      nativeP he (read original)
      (terminal_regularContact_of_allEdge tree d p epsilon original contact terminal)
    rw [top] at nativeDirac
    rw [dirac, nativeDirac]
    simp only [lintegral_dirac]

end

end Boltzmann.HardSphere
