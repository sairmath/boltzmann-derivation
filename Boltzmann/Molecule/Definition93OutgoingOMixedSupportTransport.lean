module

public import Boltzmann.Molecule.Definition93OutgoingOMixedContactWitness
public import Boltzmann.Molecule.Definition93OutgoingOMixedOriginalMiddleLift

/-!
# One original mixed-fixed O support witness from the actual free-state lift

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, in the outgoing orientation F.top(slot)=G.bottom0.

The supplied boundary pair represents original F.bottom0 and G.top1 in
the mixed-fixed application. Equality of an arbitrary free raw state's
first bottom phase with the first boundary value is an EXPLICIT cutoff.
A nonzero original raw-G fiber at the actual middle lift then supplies
ONE original Q-nonzero witness carrying all readers, both signed clocks,
the original time domain, velocity bounds and strict G contact.

The equality at original G.top1 is derived from the actual G=O contact
output, not asserted for arbitrary updates. The triple-bottom chart is
flag-independent, so no fixed-end shape or original FixedBottomPhase
tuple is needed in this pointwise bridge. No flags are changed, and no F
contact, source alignment, (9.22), layer separation, L1 or positive-radius
premise is inserted. Original layers and the SAME Q are retained. This
is support transport, not an analytic gain or a physical fiber identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedSupportTransport

open Classical MeasureTheory ProbabilityTheory
open OutgoingOMixedBottomChart OutgoingOMixedOriginalMiddleLift
open OutgoingOMixedContactWitness OutgoingUnfixedDoubleUpdateReadback
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open scoped ENNReal

noncomputable section

private theorem contact_readback {d : ℕ} {selected inherited selected' inherited' : PhasePoint d}
    {time epsilon : ℝ} (first : selected = selected') (last : inherited = inherited')
    (strict : time ∈ definition73IncomingTimes
      (selected.1 - inherited.1) (selected.2 - inherited.2))
    (radius : ‖selected.1 - inherited.1 + time • (selected.2 - inherited.2)‖ = epsilon) :
    time ∈ definition73IncomingTimes
      (selected'.1 - inherited'.1) (selected'.2 - inherited'.2) ∧
      ‖selected'.1 - inherited'.1 + time • (selected'.2 - inherited'.2)‖ = epsilon := by
  rw [← first, ← last]
  exact ⟨strict, radius⟩

/-- One SAME original nonzero-Q witness supplies all free-state reader,
original-domain and strict-contact facts. The first-bottom cutoff is
explicit, while original G.top1 is read back from the actual O output. -/
theorem exists_original_support_witness
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (hO : data.incidence.atomKind G = .O)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (freeAtom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (boundary : PhasePoint d × PhasePoint d)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (R : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations freeAtom
    let lift := originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation boundary freeState
    freeState.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1 →
    (∫⁻ originalState, Q originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon lift) ≠ 0 →
    let selected := freeState.1 (freePresentation.topEdgeAtSlot slot)
    ∃ outputG : Definition73LocalPhaseTimeOutput d,
      let originalState := (presentations G).updateAllEdgePhaseTimeState lift outputG
      Q originalState ≠ 0 ∧
        (presentations F).incomingPhasePair originalState.1 =
          freePresentation.incomingPhasePair freeState.1 ∧
        (presentations F).kernelOutputCoordinates originalState =
          freePresentation.kernelOutputCoordinates freeState ∧
        originalState.1 ((presentations G).topEdgeAtSlot 1) = boundary.2 ∧
        originalState.2 F = freeState.2 freeAtom ∧
        originalState.2 G = outputG.2 ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        ‖(freeState.1 (freePresentation.bottomEdgeAtSlot 0)).2‖ ≤ R ∧
        ‖(freeState.1 (freePresentation.bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ‖selected.2‖ ≤ R ∧
        originalState.2 G ∈ definition73IncomingTimes
          (selected.1 - boundary.2.1) (selected.2 - boundary.2.2) ∧
        ‖selected.1 - boundary.2.1 +
          originalState.2 G • (selected.2 - boundary.2.2)‖ = epsilon := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations freeAtom
  change freeState.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1 →
    (∫⁻ originalState, Q originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty freePresentation boundary freeState)) ≠ 0 → _
  intro cutoff nonzero
  let second := freeState.1 (freePresentation.bottomEdgeAtSlot 1)
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let bottom := chart.symm (boundary.1, (second, boundary.2))
  let seed := definition73BottomSeed bottom
  let outputF := freePresentation.kernelOutputCoordinates freeState
  let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
  have rawLocal :
      (∫⁻ originalState, Q originalState
        ∂(presentations G).definition73RawAtomStateKernel epsilon middle) =
      ∫⁻ outputG, Q ((presentations G).updateAllEdgePhaseTimeState middle outputG)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (presentations G).incomingPhasePair middle.1) := by
    have update : Measurable (fun outputG : Definition73LocalPhaseTimeOutput d =>
        (presentations G).updateAllEdgePhaseTimeState middle outputG) :=
      (presentations G).measurable_updateAllEdgePhaseTimeState.comp
        (measurable_const.prodMk measurable_id)
    rw [(presentations G).definition73RawAtomStateKernel_apply,
      lintegral_map hQ update, (presentations G).definition73RawAtomPhaseTimeKernel_apply]
  have localNonzero :
      (∫⁻ outputG, Q ((presentations G).updateAllEdgePhaseTimeState middle outputG)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (presentations G).incomingPhasePair middle.1)) ≠ 0 := by
    rw [← rawLocal]
    exact nonzero
  obtain ⟨outputG, originalNonzero, _firstIncoming, inheritedTop,
      firstTime, secondTime, originalDomain, firstSpeed, secondSpeed,
      selectedSpeed, strictContact, contactRadius⟩ :=
    exists_original_mixed_contact_witness_of_inner_integral_ne_zero
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond hO noEmpty bottom outputF epsilon tau R Q hQ support localNonzero
  let originalState := (presentations G).updateAllEdgePhaseTimeState middle outputG
  obtain ⟨firstInput, firstOutput, _middleInput, _finalInput, _secondOutput, _bottomRead⟩ :=
    double_update_readbacks_without_fixed_shape data wellFormed F G different exhaustive
      presentations slot bond bondForm uniqueBond firstBond secondBond noEmpty bottom outputF outputG
  have tripleRead := originalBottomTripleChart_symm_apply data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d
      (boundary.1, (second, boundary.2))
  let firstEdge : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 0,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩
  let secondEdge : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩
  let lastEdge : data.incidence.BottomEnd :=
    ⟨(presentations G).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩
  have seedFirstBoundary : seed.1 ((presentations F).bottomEdgeAtSlot 0) = boundary.1 :=
    (definition73BottomSeed_bottom bottom firstEdge).trans
      (congrArg (fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
        phases.1) tripleRead)
  have seedFirst : seed.1 ((presentations F).bottomEdgeAtSlot 0) =
      freeState.1 (freePresentation.bottomEdgeAtSlot 0) := seedFirstBoundary.trans cutoff.symm
  have seedSecond : seed.1 ((presentations F).bottomEdgeAtSlot 1) = second :=
    (definition73BottomSeed_bottom bottom secondEdge).trans
      (congrArg (fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
        phases.2.1) tripleRead)
  have seedLast : seed.1 ((presentations G).bottomEdgeAtSlot 1) = boundary.2 :=
    (definition73BottomSeed_bottom bottom lastEdge).trans
      (congrArg (fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
        phases.2.2) tripleRead)
  have firstInputRead : (presentations F).incomingPhasePair originalState.1 =
      freePresentation.incomingPhasePair freeState.1 :=
    firstInput.trans (Prod.ext seedFirst seedSecond)
  have lastRead : originalState.1 ((presentations G).topEdgeAtSlot 1) = boundary.2 :=
    inheritedTop.trans seedLast
  have selectedRead : definition73PhasePairAtSlot outputF.1 slot =
      freeState.1 (freePresentation.topEdgeAtSlot slot) := by
    fin_cases slot <;> rfl
  have firstSpeedRead : ‖(freeState.1 (freePresentation.bottomEdgeAtSlot 0)).2‖ ≤ R :=
    (congrArg (fun phase : PhasePoint d => ‖phase.2‖ ≤ R) seedFirst).mp firstSpeed
  have secondSpeedRead : ‖(freeState.1 (freePresentation.bottomEdgeAtSlot 1)).2‖ ≤ R :=
    (congrArg (fun phase : PhasePoint d => ‖phase.2‖ ≤ R) seedSecond).mp secondSpeed
  have selectedSpeedRead : ‖(freeState.1 (freePresentation.topEdgeAtSlot slot)).2‖ ≤ R := by
    simpa only [selectedRead] using selectedSpeed
  have finalContact := contact_readback selectedRead seedLast strictContact contactRadius
  exact ⟨outputG, originalNonzero, firstInputRead, firstOutput, lastRead,
    firstTime, secondTime, originalDomain, firstSpeedRead, secondSpeedRead,
    selectedSpeedRead, finalContact.1, finalContact.2⟩

end

end Boltzmann.Molecule.OutgoingOMixedSupportTransport
