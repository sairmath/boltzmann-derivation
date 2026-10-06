module

public import Boltzmann.Molecule.Definition93OutgoingActualFreeFixedEnd
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# Literal original intermediate state from the actual free F state

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the outgoing-bond source prerequisite for (9.26).

The lift reads the free presentation's second bottom phase, ordered output
pair and signed atom clock. It uses these to update the ORIGINAL F state,
whose seed retains the supplied original fixed-bottom tuple. The lift is
measurable on every free raw state, without asserting that its first bottom
phase agrees with an original fixed parameter.

At the actual free seed followed by an arbitrary local output, the lift
is exactly the original seed followed by that SAME output. Actual bottom1
is proved bottom and nonfixed using the existing no-empty bottom shape
and outgoing fixed-end singleton. No contact, atom-kind, schedule, source,
almost-everywhere alignment or positivity premise is introduced. This is
only a pointwise intermediate-state bridge, not a cut reconstruction,
measure identity, gain estimate or physical Delta assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalMiddleLift

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OrientedTwoAtomCutCarriers
open OutgoingActualFreeFixedEnd RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors

noncomputable section

/-- Read only the actual free second input and local output, then perform
the original F update with the entire supplied original fixed tuple. -/
def originalMiddleLift {M N : RawIncidence} {d : ℕ} {atom : M.Atom} {freeAtom : N.Atom}
    (originalPresentation : M.Definition73AtomBranchPresentation atom)
    (freePresentation : N.Definition73AtomBranchPresentation freeAtom)
    (originalFixed : FixedBottomPhase d M)
    (freeState : Definition73AllEdgeRealAssociatedVariables d N) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  originalPresentation.updateAllEdgePhaseTimeState
    (definition73BottomSeed ((bottomSplit d M).symm
      (originalFixed, fun _ : ComplementBottomEdge M =>
        freeState.1 (freePresentation.bottomEdgeAtSlot 1))))
    (freePresentation.kernelOutputCoordinates freeState)

/-- The literal lift is measurable on the complete free raw carrier. -/
theorem measurable_originalMiddleLift
    {M N : RawIncidence} {d : ℕ} {atom : M.Atom} {freeAtom : N.Atom}
    (originalPresentation : M.Definition73AtomBranchPresentation atom)
    (freePresentation : N.Definition73AtomBranchPresentation freeAtom)
    (originalFixed : FixedBottomPhase d M) :
    Measurable (originalMiddleLift originalPresentation freePresentation originalFixed) := by
  have second : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d N =>
        state.1 (freePresentation.bottomEdgeAtSlot 1)) :=
    (measurable_pi_apply (freePresentation.bottomEdgeAtSlot 1)).comp measurable_fst
  have other : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d N =>
        fun _ : ComplementBottomEdge M => state.1 (freePresentation.bottomEdgeAtSlot 1)) :=
    measurable_pi_lambda _ (fun _ => second)
  have seed : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d N =>
        definition73BottomSeed ((bottomSplit d M).symm
          (originalFixed, fun _ : ComplementBottomEdge M =>
            state.1 (freePresentation.bottomEdgeAtSlot 1)))) :=
    measurable_definition73BottomSeed.comp
      ((bottomSplit d M).symm.measurable.comp (measurable_const.prodMk other))
  exact originalPresentation.measurable_updateAllEdgePhaseTimeState.comp
    (seed.prodMk freePresentation.measurable_kernelOutputCoordinates)

private theorem originalMiddleLift_seed_update
    {M N : RawIncidence} {d : ℕ} {atom : M.Atom} {freeAtom : N.Atom}
    (originalPresentation : M.Definition73AtomBranchPresentation atom)
    (freePresentation : N.Definition73AtomBranchPresentation freeAtom)
    (hpath : N.LinePathWellFormed)
    (secondBottom : N.IsBottomEnd (freePresentation.bottomEdgeAtSlot 1))
    (secondNotFixed : freePresentation.bottomEdgeAtSlot 1 ∉ N.fixedEndEdges)
    (originalFixed : FixedBottomPhase d M) (freeFixed : FixedBottomPhase d N)
    (second : PhasePoint d) (output : Definition73LocalPhaseTimeOutput d) :
    originalMiddleLift originalPresentation freePresentation originalFixed
        (freePresentation.updateAllEdgePhaseTimeState
          (definition73BottomSeed ((bottomSplit d N).symm
            (freeFixed, fun _ : ComplementBottomEdge N => second))) output) =
      originalPresentation.updateAllEdgePhaseTimeState
        (definition73BottomSeed ((bottomSplit d M).symm
          (originalFixed, fun _ : ComplementBottomEdge M => second))) output := by
  let secondEdge : ComplementBottomEdge N :=
    ⟨⟨freePresentation.bottomEdgeAtSlot 1, secondBottom⟩, secondNotFixed⟩
  let bottom := (bottomSplit d N).symm
    (freeFixed, fun _ : ComplementBottomEdge N => second)
  let seed := definition73BottomSeed bottom
  have seedSecond : seed.1 (freePresentation.bottomEdgeAtSlot 1) = second := by
    change (definition73BottomSeed bottom).1 secondEdge.val.val = second
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d N × ComplementBottomPhase d N =>
      pair.2 secondEdge) ((bottomSplit d N).apply_symm_apply
        (freeFixed, fun _ : ComplementBottomEdge N => second))
  have secondRead :
      (freePresentation.updateAllEdgePhaseTimeState seed output).1
        (freePresentation.bottomEdgeAtSlot 1) = second :=
    (freePresentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath
      seed.1 output.1 (freePresentation.bottomEdgeAtSlot 1) secondBottom).trans seedSecond
  have outputRead : freePresentation.kernelOutputCoordinates
      (freePresentation.updateAllEdgePhaseTimeState seed output) = output :=
    Prod.ext
      (freePresentation.updateAllEdgePhaseTimeState_outgoingPhasePair hpath seed output)
      (freePresentation.updateAllEdgePhaseTimeState_time_self seed output)
  change originalMiddleLift originalPresentation freePresentation originalFixed
    (freePresentation.updateAllEdgePhaseTimeState seed output) = _
  unfold originalMiddleLift
  rw [secondRead, outputRead]

/-- For the EXISTING actual free component, the seed/update readback is
derived from its genuine bottom/fixed carriers. It holds for arbitrary
free fixed tuples and arbitrary local outputs; no collision law or
agreement of the free first bottom phase with originalFixed is assumed. -/
theorem originalMiddleLift_actual_free_seed_update
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (freeAtom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (originalFixed : FixedBottomPhase d data.incidence)
    (freeFixed : FixedBottomPhase d
      (generalCutOutputData data wellFormed {F} true).incidence)
    (second : PhasePoint d) (output : Definition73LocalPhaseTimeOutput d) :
    let free := (generalCutOutputData data wellFormed {F} true).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations freeAtom
    originalMiddleLift (presentations F) freePresentation originalFixed
        (freePresentation.updateAllEdgePhaseTimeState
          (definition73BottomSeed ((bottomSplit d free).symm
            (freeFixed, fun _ : ComplementBottomEdge free => second))) output) =
      (presentations F).updateAllEdgePhaseTimeState
        (definition73BottomSeed ((bottomSplit d data.incidence).symm
          (originalFixed, fun _ : ComplementBottomEdge data.incidence => second))) output := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations freeAtom
  let hpath := (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
  have secondBottom := (actual_output_bottom_shape data wellFormed F G exhaustive noEmpty
    true freeAtom freePresentation (freePresentation.bottomEdgeAtSlot 1)).mpr (Or.inr rfl)
  have secondNotFixed : freePresentation.bottomEdgeAtSlot 1 ∉
      (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges := by
    intro member
    have same := (free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations fixed_shape freeAtom (freePresentation.bottomEdgeAtSlot 1)).mp member
    have slots : (1 : Fin 2) = 0 := freePresentation.bottomEdgeAtSlot_injective hpath same
    norm_num at slots
  exact originalMiddleLift_seed_update (presentations F) freePresentation hpath
    secondBottom secondNotFixed originalFixed freeFixed second output

end

end Boltzmann.Molecule.OutgoingOriginalMiddleLift
