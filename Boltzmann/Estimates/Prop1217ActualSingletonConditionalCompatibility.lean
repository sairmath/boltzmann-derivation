module

public import Boltzmann.Estimates.Prop1217ActualTerminalOutputUniqueness
public import Boltzmann.Estimates.Prop1217ActualNativeORestSource
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.Definition73RawPresentationIndependence

/-!
# Complete native singleton state inside the actual original conditional law

The literal terminal atom chooses its original scheduled index. Every
original intermediate fiber after that atom has genuine original and
terminal contact, and reads the supplied outgoing pair on its actual top
edges. Actual terminal atom readback preserves that pair. Singleton output
uniqueness therefore identifies the COMPLETE terminal state with a given
genuine native state having the same ordered outgoing pair.

The native and inherited presentations may differ: contact transfers via
the original raw kernel's proved presentation independence. All original
state dependence in a joint test remains; the fiber mass is unnormalized.
This is conditional compatibility, not an independent fixed-tail source law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualTerminalAtomPartition ActualThreeOriginalAtomReadback ActualCutTreeRegularContact
open BackwardPrefixSuccessor IntermediateRegularSource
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

private theorem contact_change_family {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (first second : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, state ∈ (first atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, state ∈ (second atom).definition73RegularContactStateSet epsilon := by
  intro atom
  have supported : ∀ᵐ output ∂(second atom).definition73RawAtomStateKernel epsilon state,
      output ∈ (second atom).definition73RegularContactStateSet epsilon :=
    (schedule.ae_definition73RawAtomStateKernel_self_support
      hpath second epsilon atom state).mono (fun _ h => h.2)
  rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RawAtomStateKernel_eq_of_presentation
      hpath (first atom) (second atom) epsilon,
    (first atom).definition73RawAtomStateKernel_eq_dirac_of_mem_regularContactStateSet
      epsilon state (regular atom)] at supported
  exact (ae_dirac_iff ((second atom).measurableSet_definition73RegularContactStateSet epsilon)).mp
    supported

/-- The SAME actual singleton terminal equals the complete native state
inside EVERY supplied intermediate original fiber with its outgoing pair.
No equality of presentations, clocks, or native source laws is assumed. -/
theorem q1217_actual_singleton_conditional_state
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (d : ℕ) (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (nativeP : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (native : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence)
    (nativeContact : ∀ atom, native ∈ (nativeP atom).definition73RegularContactStateSet epsilon)
    (atom : (terminalData tree terminal).incidence.Atom)
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pair : (terminalPresentations tree p terminal atom).outgoingPhasePair native.1 =
      actualTopOutputPair schedule p
        (schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)) live) :
    let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
    ∀ᵐ original ∂intermediateRegularStateKernel schedule wf.linePathWellFormed p epsilon
        (index.val + 1) (Nat.succ_le_of_lt index.isLt) live,
      terminalState tree d (definition73RestrictFixedPhase d data.incidence original.1)
        (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal = native := by
  let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
  have nativeRegular := contact_change_family
    (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    (terminalWellFormed tree terminal).linePathWellFormed nativeP
    (terminalPresentations tree p terminal) epsilon native nativeContact
  filter_upwards [q1217_actual_intermediate_output_pair schedule wf.linePathWellFormed p
      index epsilon live,
    q1217_actual_intermediate_native_contact schedule wf.linePathWellFormed p he
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) live] with original output regular
  have glued : ∀ atom, (definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence original.1)
      (definition73RestrictStarPhase d data.incidence original.1), original.2) ∈
        (p atom).definition73RegularContactStateSet epsilon := by
    rw [glue_restrict]
    exact regular
  have readback := terminal_atom_readback_of_regular tree d p epsilon
    (definition73RestrictFixedPhase d data.incidence original.1)
    (definition73RestrictStarPhase d data.incidence original.1, original.2) glued terminal atom
  rw [glue_restrict] at readback
  have outgoing : (terminalPresentations tree p terminal atom).outgoingPhasePair
      (terminalState tree d (definition73RestrictFixedPhase d data.incidence original.1)
        (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal).1 =
      actualTopOutputPair schedule p index live := by
    apply readback.2.2.2.trans
    have reindex := congrArg (fun originalAtom => (p originalAtom).outgoingPhasePair original.1)
      (schedule.atomAt_indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩))
    exact reindex.symm.trans output
  exact q1217_actual_terminal_singleton_output_unique tree terminal one d
    (terminalPresentations tree p terminal) he _ native
    (terminal_regularContact_of_allEdge tree d p epsilon original regular terminal)
    nativeRegular atom (outgoing.trans pair.symm)

/-- A joint test retains ALL original raw-state dependence while its
actual terminal argument is identified with the supplied genuine native
state. The real conditional mass is retained on both sides. -/
theorem q1217_actual_singleton_conditional_joint
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (one : (terminalData tree terminal).incidence.atomCount = 1)
    (d : ℕ) (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (nativeP : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (native : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence)
    (nativeContact : ∀ atom, native ∈ (nativeP atom).definition73RegularContactStateSet epsilon)
    (atom : (terminalData tree terminal).incidence.Atom)
    (live : Definition73LinePhaseConfiguration d data.incidence)
    (pair : (terminalPresentations tree p terminal atom).outgoingPhasePair native.1 =
      actualTopOutputPair schedule p
        (schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)) live)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞) :
    let index := schedule.indexOf (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩)
    let source := intermediateRegularStateKernel schedule wf.linePathWellFormed p epsilon
      (index.val + 1) (Nat.succ_le_of_lt index.isLt) live
    (∫⁻ original, Q (original, terminalState tree d
      (definition73RestrictFixedPhase d data.incidence original.1)
      (definition73RestrictStarPhase d data.incidence original.1, original.2) terminal)
        ∂source) = ∫⁻ original, Q (original, native) ∂source := by
  apply lintegral_congr_ae
  filter_upwards [q1217_actual_singleton_conditional_state tree terminal one d schedule p
    nativeP he native nativeContact atom live pair] with original same
  rw [same]

end

end Boltzmann.HardSphere
