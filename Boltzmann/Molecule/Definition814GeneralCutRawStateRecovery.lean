module

public import Boltzmann.Molecule.Definition814GeneralCutOutputKernelComposition
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction

/-!
# Exact original raw-state recovery from both actual cut outputs

Locked arXiv:2408.07818v3, Definition 8.12
and Proposition 8.14, printed pages 71--74, used in Proposition 9.3(1).

The literal edge and atom partitions first reassemble the complete whole
cut state. The existing original-phase recovery then retains every original
star, empty and fixed edge, together with every unchanged signed clock.
This is a measurable left inverse on ALL original states, not only on
regular-contact support. It transports the SAME arbitrary original test
to a test on the two actual outputs. It is not a source-measure identity,
an independent source normalization or the printed bottom-anchor bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GeneralCutRawStateRecovery

open Classical MeasureTheory
open GeneralCutOutputKernelComposition
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutPhaseEmbedding

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "Whole" => MoleculeData.incidence (generalCutData data wellFormed selection)
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wellFormed selection side)
local notation "State" M => Definition73AllEdgeRealAssociatedVariables d M

private def wholeState (pair : (State (Out true)) × (State (Out false))) : State Whole :=
  ((fun edge => Sum.elim pair.1.1 pair.2.1
      ((generalCutOutputEdgeSumEquiv data wellFormed selection).symm edge)),
    fun atom => Sum.elim pair.1.2 pair.2.2
      ((generalCutOutputAtomSumEquiv data wellFormed selection).symm atom))

private theorem measurable_wholeState :
    Measurable (wholeState data wellFormed selection d) := by
  apply Measurable.prodMk
  · apply measurable_pi_lambda
    intro edge
    cases split : (generalCutOutputEdgeSumEquiv data wellFormed selection).symm edge with
    | inl free =>
      simp only [Sum.elim_inl]
      exact (measurable_pi_apply free).comp measurable_fst.fst
    | inr fixed =>
      simp only [Sum.elim_inr]
      exact (measurable_pi_apply fixed).comp measurable_snd.fst
  · apply measurable_pi_lambda
    intro atom
    cases split : (generalCutOutputAtomSumEquiv data wellFormed selection).symm atom with
    | inl free =>
      simp only [Sum.elim_inl]
      exact (measurable_pi_apply free).comp measurable_fst.snd
    | inr fixed =>
      simp only [Sum.elim_inr]
      exact (measurable_pi_apply fixed).comp measurable_snd.snd

private theorem wholeState_read (state : State Whole) :
    wholeState data wellFormed selection d
      (generalCutJointOutputState data wellFormed selection state) = state := by
  apply Prod.ext
  · funext edge
    obtain ⟨side, rfl⟩ := (generalCutOutputEdgeSumEquiv data wellFormed selection).surjective edge
    cases side with
    | inl free =>
      simp only [wholeState, Equiv.symm_apply_apply, Sum.elim_inl]
      rfl
    | inr fixed =>
      simp only [wholeState, Equiv.symm_apply_apply, Sum.elim_inr]
      rfl
  · funext atom
    obtain ⟨side, rfl⟩ := (generalCutOutputAtomSumEquiv data wellFormed selection).surjective atom
    cases side with
    | inl free =>
      simp only [wholeState, Equiv.symm_apply_apply, Sum.elim_inl]
      rfl
    | inr fixed =>
      simp only [wholeState, Equiv.symm_apply_apply, Sum.elim_inr]
      rfl

/-- Recover the SAME complete original raw state using literal retained
coordinates; no support or source law is involved in this definition. -/
def recoverOriginalCutPair (pair : (State (Out true)) × (State (Out false))) :
    State data.incidence :=
  let whole := wholeState data wellFormed selection d pair
  (recoverOriginalPhases wellFormed.linePathWellFormed wellFormed.parentAcyclic
    selection d whole.1, whole.2)

theorem measurable_recoverOriginalCutPair :
    Measurable (recoverOriginalCutPair data wellFormed selection d) :=
  ((measurable_recoverOriginalPhases wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection d).comp
      (measurable_wholeState data wellFormed selection d).fst).prodMk
    (measurable_wholeState data wellFormed selection d).snd

/-- Both actual outputs retain enough information to recover EVERY
original raw state, including original fixed ends and empty edges. -/
theorem recoverOriginalCutPair_read (state : State data.incidence) :
    recoverOriginalCutPair data wellFormed selection d
      (generalCutJointOutputState data wellFormed selection
        (generalCutOriginalState wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection state)) = state := by
  unfold recoverOriginalCutPair
  rw [wholeState_read]
  exact Prod.ext (recoverOriginalPhases_reader wellFormed.linePathWellFormed
    wellFormed.parentAcyclic selection d state.1) rfl

end

end Boltzmann.Molecule.GeneralCutRawStateRecovery
