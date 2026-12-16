module

public import Boltzmann.Molecule.Definition93OrientedActualFreeBottomDisintegration

/-!
# Literal joint fixed-bottom test on the actual free source

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The actual free source retains the joint test of its literal F.bottom0
phase and its complete raw state. Native PhasePoint disintegration supplies
that same phase as the constant tuple on the proved singleton fixed-bottom
carrier. The parameter readback is used only almost everywhere under the
actual retainedFixedBottomKernel at EACH supplied tuple, never by restricting
an ambient-volume AE statement to a singular source.

No product-test, source identity, L1, contact, radius positivity, bond,
exhaustive-two-atom, no-empty or cardinality premise is added. Empty
spectators, signed clocks, the arbitrary actual schedule and real epsilon
remain. This does not identify the original mixed-fixed source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFreeBottomJointTest

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OrientedActualFreeBottomDisintegration
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The arbitrary SAME joint observable retains the literal first bottom
phase alongside every coordinate of the actual free-output state. -/
theorem lintegral_actualFreeJoint_bottom_phase_test
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (freeSchedule : (generalCutOutputData data wellFormed {F} true).incidence.Definition73AtomLinearization)
    (epsilon : ℝ)
    {Q : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
    (∫⁻ state, Q (state.1 ((freePresentations freeAtom).bottomEdgeAtSlot 0), state)
      ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon) =
      ∫⁻ phase : PhasePoint d, ∫⁻ state, Q (phase, state)
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => phase)
        ∂volume := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
  let firstEdge := (freePresentations freeAtom).bottomEdgeAtSlot 0
  have testMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wellFormed {F} true).incidence =>
        Q (state.1 firstEdge, state)) :=
    hQ.comp (((measurable_pi_apply firstEdge).comp measurable_fst).prodMk measurable_id)
  have disintegration := lintegral_actualFreeJoint_eq_phase_retainedFixedBottom
    data wellFormed F G different presentations other fixed_shape freeSchedule epsilon testMeasurable
  obtain ⟨first, firstRead, _only⟩ := free_fixedBottom_singleton
    data wellFormed F G different presentations other fixed_shape
  change first.val.val = firstEdge at firstRead
  refine disintegration.trans ?_
  apply lintegral_congr
  intro phase
  apply lintegral_congr_ae
  filter_upwards [retainedFixedBottomKernel_ae_readback freeSchedule
    (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
    freePresentations epsilon (fun _ => phase)] with state same
  have read := congrFun same first
  change state.1 first.val.val = phase at read
  rw [firstRead] at read
  exact congrArg (fun value => Q (value, state)) read

end

end Boltzmann.Molecule.OrientedActualFreeBottomJointTest
