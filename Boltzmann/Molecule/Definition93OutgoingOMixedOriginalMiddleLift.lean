module

public import Boltzmann.Molecule.Definition93OutgoingOMixedBottomChart
public import Boltzmann.Molecule.Definition93OrientedTwoAtomFixedEnds
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# Literal original intermediate lift with a mixed-fixed phase pair

Locked arXiv:2408.07818v3,
Proposition 9.3(1), printed pages 78--79.

The original boundary is parameterized by the two literal phase values
(z1,z7), appropriate to original fixed F.bottom0 and G.top1. The actual
three-bottom chart reconstructs the original bottom tuple from z1, the
free state's bottom1 phase and z7. Its original F update uses exactly the
free state's ordered output pair and signed clock. No original
FixedBottomPhase tuple or all-bottom fixed-end classification is used.

The lift is jointly measurable in the phase pair and the complete free
raw state. On the actual free component's seed followed by an arbitrary
local output, the lift is exactly the original seed followed by that SAME
output. The actual free bottom1 is proved bottom and nonfixed using the
original mixed fixed-end shape; no agreement of its bottom0 with z1 is
assumed or inferred on arbitrary free states. This is a pointwise state
identity only, with no contact, radius, kind, source or AE premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedOriginalMiddleLift

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingOMixedBottomChart OrientedTwoAtomCutCarriers
open OrientedTwoAtomFixedEnds RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)

/-- Reconstruct the literal original middle state from a phase pair and
the free second bottom phase, ordered outgoing pair and signed clock. -/
def originalMiddleLift {N : RawIncidence} {d : ℕ} {freeAtom : N.Atom}
    (freePresentation : N.Definition73AtomBranchPresentation freeAtom)
    (boundary : PhasePoint d × PhasePoint d)
    (freeState : Definition73AllEdgeRealAssociatedVariables d N) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  (presentations F).updateAllEdgePhaseTimeState
    (definition73BottomSeed
      ((originalBottomTripleChart data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty d).symm
          (boundary.1, (freeState.1 (freePresentation.bottomEdgeAtSlot 1), boundary.2))))
    (freePresentation.kernelOutputCoordinates freeState)

/-- Joint measurability retains both supplied phase coordinates and every
free raw coordinate. Fixed-boundary sections require only composition. -/
theorem measurable_originalMiddleLift {N : RawIncidence} {d : ℕ} {freeAtom : N.Atom}
    (freePresentation : N.Definition73AtomBranchPresentation freeAtom) :
    Measurable (fun pair : (PhasePoint d × PhasePoint d) ×
        Definition73AllEdgeRealAssociatedVariables d N =>
      originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation pair.1 pair.2) := by
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  have second : Measurable (fun pair : (PhasePoint d × PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d N =>
        pair.2.1 (freePresentation.bottomEdgeAtSlot 1)) :=
    (measurable_pi_apply (freePresentation.bottomEdgeAtSlot 1)).comp
      (measurable_fst.comp measurable_snd)
  have triple : Measurable (fun pair : (PhasePoint d × PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d N =>
        (pair.1.1, (pair.2.1 (freePresentation.bottomEdgeAtSlot 1), pair.1.2))) :=
    measurable_fst.fst.prodMk (second.prodMk measurable_fst.snd)
  have seed : Measurable (fun pair : (PhasePoint d × PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d N =>
        definition73BottomSeed
          (chart.symm (pair.1.1, (pair.2.1 (freePresentation.bottomEdgeAtSlot 1), pair.1.2)))) :=
    measurable_definition73BottomSeed.comp (chart.symm.measurable.comp triple)
  exact (presentations F).measurable_updateAllEdgePhaseTimeState.comp
    (seed.prodMk (freePresentation.measurable_kernelOutputCoordinates.comp measurable_snd))

private theorem originalMiddleLift_seed_update
    {N : RawIncidence} {d : ℕ} {freeAtom : N.Atom}
    (freePresentation : N.Definition73AtomBranchPresentation freeAtom)
    (hpath : N.LinePathWellFormed)
    (secondBottom : N.IsBottomEnd (freePresentation.bottomEdgeAtSlot 1))
    (secondNotFixed : freePresentation.bottomEdgeAtSlot 1 ∉ N.fixedEndEdges)
    (boundary : PhasePoint d × PhasePoint d) (freeFixed : FixedBottomPhase d N)
    (second : PhasePoint d) (output : Definition73LocalPhaseTimeOutput d) :
    originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary
        (freePresentation.updateAllEdgePhaseTimeState
          (definition73BottomSeed ((bottomSplit d N).symm
            (freeFixed, fun _ : ComplementBottomEdge N => second))) output) =
      (presentations F).updateAllEdgePhaseTimeState
        (definition73BottomSeed
          ((originalBottomTripleChart data wellFormed F G different exhaustive presentations
            bond bondForm uniqueBond secondBond noEmpty d).symm
              (boundary.1, (second, boundary.2)))) output := by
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
  change originalMiddleLift data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty freePresentation boundary
    (freePresentation.updateAllEdgePhaseTimeState seed output) = _
  unfold originalMiddleLift
  rw [secondRead, outputRead]

/-- The actual free singleton's original mixed fixed-end classification
proves the needed bottom1 properties. Arbitrary actual free fixed tuples,
phase pairs and local outputs are retained; no contact or alignment premise
is inserted. In particular no original fixed-bottom tuple is introduced. -/
theorem originalMiddleLift_actual_free_seed_update {d : ℕ}
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (freeAtom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (boundary : PhasePoint d × PhasePoint d)
    (freeFixed : FixedBottomPhase d
      (generalCutOutputData data wellFormed {F} true).incidence)
    (second : PhasePoint d) (output : Definition73LocalPhaseTimeOutput d) :
    let free := (generalCutOutputData data wellFormed {F} true).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations freeAtom
    originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary
        (freePresentation.updateAllEdgePhaseTimeState
          (definition73BottomSeed ((bottomSplit d free).symm
            (freeFixed, fun _ : ComplementBottomEdge free => second))) output) =
      (presentations F).updateAllEdgePhaseTimeState
        (definition73BottomSeed
          ((originalBottomTripleChart data wellFormed F G different exhaustive presentations
            bond bondForm uniqueBond secondBond noEmpty d).symm
              (boundary.1, (second, boundary.2)))) output := by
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
      presentations 1 fixed_shape freeAtom (freePresentation.bottomEdgeAtSlot 1)).mp member
    have slots : (1 : Fin 2) = 0 := freePresentation.bottomEdgeAtSlot_injective hpath same
    norm_num at slots
  exact originalMiddleLift_seed_update data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty freePresentation hpath
    secondBottom secondNotFixed boundary freeFixed second output

end

end Boltzmann.Molecule.OutgoingOMixedOriginalMiddleLift
