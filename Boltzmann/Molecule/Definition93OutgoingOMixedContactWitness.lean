module

public import Boltzmann.Molecule.Definition93OutgoingUnfixedDoubleUpdateReadback
public import Boltzmann.Molecule.Definition73RegularContactSupport
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Original mixed-fixed O contact witness from the SAME inner source

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

For F.top(slot)=G.bottom0 with G=O, a nonzero actual inner G
integral gives one original-state witness carrying both signed clocks,
the original time domain, literal F-input/selected-output speed bounds,
and the strict G contact. The SAME witness also reads original F.bottom0
and G.top1 as the supplied first and inherited phases. The latter equality
is derived from this actual O output, never asserted for arbitrary outputs.
No all-bottom fixed shape, flag retagging, contact or L1 premise is added.
This support bridge does not assert a physical source or every-fiber law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedContactWitness

open Classical MeasureTheory ProbabilityTheory
open OutgoingUnfixedDoubleUpdateReadback
open scoped ENNReal

noncomputable section

private theorem exists_local_output_of_lintegral_ne_zero
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (incoming : PhasePoint d × PhasePoint d)
    (f : Definition73LocalPhaseTimeOutput d → ℝ≥0∞) (hf : Measurable f)
    (nonzero : (∫⁻ output, f output
      ∂definition73PhaseTimeRegularContactKernel d kind (epsilon, incoming)) ≠ 0) :
    ∃ output : Definition73LocalPhaseTimeOutput d,
      f output ≠ 0 ∧
        output.2 ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
        ‖incoming.1.1 - incoming.2.1 +
          output.2 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
        output.1 = definition73SerialOutput kind epsilon (output.2, incoming) := by
  by_contra absent
  apply nonzero
  apply (lintegral_eq_zero_iff hf).mpr
  filter_upwards [ae_definition73PhaseTimeRegularContactKernel_support
    kind epsilon incoming] with output contact
  by_contra nonzeroAt
  exact absent ⟨output, nonzeroAt, contact⟩

/-- One nonzero original-state witness simultaneously carries the literal
F and G clocks, original domain D, both F-input speeds, selected F-output
speed, and strict G contact with the inherited original G.bottom1 phase.
All contact information is derived from the actual local kernel. -/
theorem exists_original_mixed_contact_witness_of_inner_integral_ne_zero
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
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (outputF : Definition73LocalPhaseTimeOutput d)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (R : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (nonzero :
      let seed := definition73BottomSeed bottom
      let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
      (∫⁻ outputG, Q ((presentations G).updateAllEdgePhaseTimeState middle outputG)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (presentations G).incomingPhasePair middle.1)) ≠ 0) :
    let seed := definition73BottomSeed bottom
    let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
    let selected := definition73PhasePairAtSlot outputF.1 slot
    let inherited := seed.1 ((presentations G).bottomEdgeAtSlot 1)
    ∃ outputG : Definition73LocalPhaseTimeOutput d,
      let originalState := (presentations G).updateAllEdgePhaseTimeState middle outputG
      Q originalState ≠ 0 ∧
        originalState.1 ((presentations F).bottomEdgeAtSlot 0) =
          seed.1 ((presentations F).bottomEdgeAtSlot 0) ∧
        originalState.1 ((presentations G).topEdgeAtSlot 1) = inherited ∧
        originalState.2 F = outputF.2 ∧
        originalState.2 G = outputG.2 ∧
        originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        ‖(seed.1 ((presentations F).bottomEdgeAtSlot 0)).2‖ ≤ R ∧
        ‖(seed.1 ((presentations F).bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ‖selected.2‖ ≤ R ∧
        originalState.2 G ∈ definition73IncomingTimes
          (selected.1 - inherited.1) (selected.2 - inherited.2) ∧
        ‖selected.1 - inherited.1 +
          originalState.2 G • (selected.2 - inherited.2)‖ = epsilon := by
  let seed := definition73BottomSeed bottom
  let middle := (presentations F).updateAllEdgePhaseTimeState seed outputF
  let selected := definition73PhasePairAtSlot outputF.1 slot
  let inherited := seed.1 ((presentations G).bottomEdgeAtSlot 1)
  have htest : Measurable (fun outputG : Definition73LocalPhaseTimeOutput d =>
      Q ((presentations G).updateAllEdgePhaseTimeState middle outputG)) :=
    hQ.comp ((presentations G).measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id))
  obtain ⟨outputG, originalNonzero, strictContact, contactRadius, serialOutput⟩ :=
    exists_local_output_of_lintegral_ne_zero (data.incidence.atomKind G) epsilon
      ((presentations G).incomingPhasePair middle.1)
      (fun outputG => Q ((presentations G).updateAllEdgePhaseTimeState middle outputG))
      htest nonzero
  let originalState := (presentations G).updateAllEdgePhaseTimeState middle outputG
  obtain ⟨firstInput, firstOutput, middleInput, _finalInput, secondOutput,
      _bottomRead⟩ :=
    double_update_readbacks_without_fixed_shape data wellFormed F G different exhaustive presentations
      slot bond bondForm uniqueBond firstBond secondBond noEmpty
      bottom outputF outputG
  have firstTime : originalState.2 F = outputF.2 := congrArg Prod.snd firstOutput
  have secondTime : originalState.2 G = outputG.2 := congrArg Prod.snd secondOutput
  have firstIncoming : originalState.1 ((presentations F).bottomEdgeAtSlot 0) =
      seed.1 ((presentations F).bottomEdgeAtSlot 0) := congrArg Prod.fst firstInput
  have inheritedTop : originalState.1 ((presentations G).topEdgeAtSlot 1) =
      inherited := by
    have serial : outputG.1 = (selected, inherited) := by
      have actualSerial : outputG.1 = (presentations G).incomingPhasePair middle.1 := by
        simpa only [hO, definition73SerialOutput] using serialOutput
      exact actualSerial.trans middleInput
    change ((presentations G).outgoingPhasePair originalState.1).2 = inherited
    exact (congrArg (fun result : Definition73LocalPhaseTimeOutput d => result.1.2)
      secondOutput).trans (congrArg Prod.snd serial)
  have secondIncoming : originalState.1 ((presentations F).bottomEdgeAtSlot 1) =
      seed.1 ((presentations F).bottomEdgeAtSlot 1) := congrArg Prod.snd firstInput
  have selectedRead : originalState.1 ((presentations F).topEdgeAtSlot slot) =
      selected := by
    calc
      _ = definition73PhasePairAtSlot
          ((presentations F).outgoingPhasePair originalState.1) slot := by
        fin_cases slot <;> rfl
      _ = _ := congrArg (fun phases => definition73PhasePairAtSlot phases slot)
        (congrArg Prod.fst firstOutput)
  obtain ⟨velocities, originalDomain⟩ := support originalState originalNonzero
  have firstSpeed : ‖(seed.1 ((presentations F).bottomEdgeAtSlot 0)).2‖ ≤ R := by
    simpa only [firstIncoming] using velocities ((presentations F).bottomEdgeAtSlot 0)
  have secondSpeed : ‖(seed.1 ((presentations F).bottomEdgeAtSlot 1)).2‖ ≤ R := by
    simpa only [secondIncoming] using velocities ((presentations F).bottomEdgeAtSlot 1)
  have selectedSpeed : ‖selected.2‖ ≤ R := by
    simpa only [selectedRead] using velocities ((presentations F).topEdgeAtSlot slot)
  have strictAtOutput : outputG.2 ∈ definition73IncomingTimes
      (selected.1 - inherited.1) (selected.2 - inherited.2) := by
    exact (congrArg (fun incoming : PhasePoint d × PhasePoint d =>
      outputG.2 ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) middleInput).mp strictContact
  have radiusAtOutput :
      ‖selected.1 - inherited.1 + outputG.2 • (selected.2 - inherited.2)‖ = epsilon := by
    exact (congrArg (fun incoming : PhasePoint d × PhasePoint d =>
      ‖incoming.1.1 - incoming.2.1 +
        outputG.2 • (incoming.1.2 - incoming.2.2)‖ = epsilon) middleInput).mp contactRadius
  refine ⟨outputG, originalNonzero, firstIncoming, inheritedTop, firstTime, secondTime, originalDomain,
    firstSpeed, secondSpeed, selectedSpeed, ?_, ?_⟩
  · exact (congrArg (fun time : ℝ => time ∈ definition73IncomingTimes
      (selected.1 - inherited.1) (selected.2 - inherited.2)) secondTime).mpr strictAtOutput
  · exact (congrArg (fun time : ℝ =>
      ‖selected.1 - inherited.1 + time • (selected.2 - inherited.2)‖ = epsilon)
      secondTime).mpr radiusAtOutput

end

end Boltzmann.Molecule.OutgoingOMixedContactWitness
