module

public import Boltzmann.Molecule.Definition93OutgoingOriginalMiddleLift
public import Boltzmann.Molecule.Definition93OutgoingOriginalContactWitness

/-!
# One original support witness from the actual free-state lift

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, for the literal outgoing orientation
F.top(slot)=G.bottom0 with original fixed F.bottom0 and G.bottom1.

For an arbitrary actual free raw state, the equality of its first bottom
phase with the supplied original fixed value is an EXPLICIT cutoff
condition. A nonzero original G fiber then supplies one original Q-nonzero
state. The SAME witness carries the original domain, both clocks, the
actual free incoming/output readers, all needed speed bounds and strict
G contact with the unchanged original G.bottom1 phase.

The original layers are not replaced by cut-output layers. No F contact
is asserted for arbitrary free states; no source alignment, (9.22), layer
separation, L1, kind restriction or positive-radius premise is added.
This pointwise witness is reusable by the existing alternative and
distinct-layer source estimates, but is not itself a source gain or a
general physical cut identity. Empty spectators are excluded only by the
explicit original noEmpty hypothesis used by the carrier/readback APIs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalSupportTransport

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OutgoingOriginalMiddleLift OutgoingOriginalContactWitness
open OutgoingTwoAtomDoubleUpdateReadback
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

/-- One original nonzero-Q witness gives all literal reader and contact
facts simultaneously. The first-phase cutoff is required pointwise;
its almost-everywhere validity belongs to the actual-source profile. -/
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
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (freeAtom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (originalFixed : FixedBottomPhase d data.incidence)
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
    let first : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations F).bottomEdgeAtSlot 0,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let last : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations G).bottomEdgeAtSlot 1,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    freeState.1 (freePresentation.bottomEdgeAtSlot 0) = originalFixed first →
    (∫⁻ originalState, Q originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift (presentations F) freePresentation originalFixed freeState)) ≠ 0 →
    let selected := freeState.1 (freePresentation.topEdgeAtSlot slot)
    ∃ outputG : Definition73LocalPhaseTimeOutput d,
      let originalState := (presentations G).updateAllEdgePhaseTimeState
        (originalMiddleLift (presentations F) freePresentation originalFixed freeState) outputG
      Q originalState ≠ 0 ∧
        (presentations F).incomingPhasePair originalState.1 =
          freePresentation.incomingPhasePair freeState.1 ∧
        (presentations F).kernelOutputCoordinates originalState =
          freePresentation.kernelOutputCoordinates freeState ∧
        originalState.1 ((presentations G).bottomEdgeAtSlot 1) = originalFixed last ∧
        originalState.2 F = freeState.2 freeAtom ∧
        originalState.2 G = outputG.2 ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        ‖(freeState.1 (freePresentation.bottomEdgeAtSlot 0)).2‖ ≤ R ∧
        ‖(freeState.1 (freePresentation.bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ‖selected.2‖ ≤ R ∧
        originalState.2 G ∈ definition73IncomingTimes
          (selected.1 - (originalFixed last).1) (selected.2 - (originalFixed last).2) ∧
        ‖selected.1 - (originalFixed last).1 +
          originalState.2 G • (selected.2 - (originalFixed last).2)‖ = epsilon := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations freeAtom
  let first : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations F).bottomEdgeAtSlot 0,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let last : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations G).bottomEdgeAtSlot 1,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  change freeState.1 (freePresentation.bottomEdgeAtSlot 0) = originalFixed first →
    (∫⁻ originalState, Q originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift (presentations F) freePresentation originalFixed freeState)) ≠ 0 → _
  intro cutoff nonzero
  let second := freeState.1 (freePresentation.bottomEdgeAtSlot 1)
  let bottom := (bottomSplit d data.incidence).symm
    (originalFixed, fun _ : ComplementBottomEdge data.incidence => second)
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
  obtain ⟨outputG, originalNonzero, firstTime, secondTime, originalDomain,
      firstSpeed, secondSpeed, selectedSpeed, strictContact, contactRadius⟩ :=
    exists_original_contact_witness_of_inner_integral_ne_zero
      data wellFormed F G different exhaustive presentations slot bond bondForm
      uniqueBond firstBond secondBond fixed_shape noEmpty bottom outputF epsilon
      tau R Q hQ support localNonzero
  let originalState := (presentations G).updateAllEdgePhaseTimeState middle outputG
  obtain ⟨firstInput, firstOutput, _middleInput, _finalInput, _secondOutput,
      _bottomRead, fixedRead⟩ :=
    double_update_readbacks data wellFormed F G different exhaustive presentations
      slot bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
      bottom outputF outputG
  have seedFixed (edge : FixedBottomEdge data.incidence) :
      seed.1 edge.val.val = originalFixed edge := by
    rw [definition73BottomSeed_bottom]
    exact congrArg
      (fun pair : FixedBottomPhase d data.incidence × ComplementBottomPhase d data.incidence =>
        pair.1 edge)
      ((bottomSplit d data.incidence).apply_symm_apply
        (originalFixed, fun _ : ComplementBottomEdge data.incidence => second))
  let secondEdge := complementBottomEdge data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
  have seedSecond : seed.1 ((presentations F).bottomEdgeAtSlot 1) = second := by
    change (definition73BottomSeed bottom).1 secondEdge.val.val = second
    rw [definition73BottomSeed_bottom]
    exact congrArg
      (fun pair : FixedBottomPhase d data.incidence × ComplementBottomPhase d data.incidence =>
        pair.2 secondEdge)
      ((bottomSplit d data.incidence).apply_symm_apply
        (originalFixed, fun _ : ComplementBottomEdge data.incidence => second))
  have seedFirst : seed.1 ((presentations F).bottomEdgeAtSlot 0) =
      freeState.1 (freePresentation.bottomEdgeAtSlot 0) :=
    (seedFixed first).trans cutoff.symm
  have firstInputRead : (presentations F).incomingPhasePair originalState.1 =
      freePresentation.incomingPhasePair freeState.1 := by
    apply firstInput.trans
    exact Prod.ext seedFirst seedSecond
  have lastRead : originalState.1 ((presentations G).bottomEdgeAtSlot 1) =
      originalFixed last := (fixedRead _ last.property).trans (seedFixed last)
  have selectedRead : definition73PhasePairAtSlot outputF.1 slot =
      freeState.1 (freePresentation.topEdgeAtSlot slot) := by
    fin_cases slot <;> rfl
  have firstSpeedRead : ‖(freeState.1 (freePresentation.bottomEdgeAtSlot 0)).2‖ ≤ R := by
    exact (congrArg (fun phase : PhasePoint d => ‖phase.2‖ ≤ R) seedFirst).mp firstSpeed
  have secondSpeedRead : ‖(freeState.1 (freePresentation.bottomEdgeAtSlot 1)).2‖ ≤ R := by
    exact (congrArg (fun phase : PhasePoint d => ‖phase.2‖ ≤ R) seedSecond).mp secondSpeed
  have selectedSpeedRead : ‖(freeState.1 (freePresentation.topEdgeAtSlot slot)).2‖ ≤ R := by
    simpa only [selectedRead] using selectedSpeed
  have inheritedRead : seed.1 ((presentations G).bottomEdgeAtSlot 1) =
      originalFixed last := seedFixed last
  have finalContact := contact_readback selectedRead inheritedRead strictContact contactRadius
  exact ⟨outputG, originalNonzero, firstInputRead, firstOutput, lastRead,
    firstTime, secondTime, originalDomain, firstSpeedRead, secondSpeedRead,
    selectedSpeedRead, finalContact.1, finalContact.2⟩

end

end Boltzmann.Molecule.OutgoingOriginalSupportTransport
