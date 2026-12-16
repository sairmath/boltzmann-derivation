module

public import Boltzmann.Molecule.Definition93OutgoingTwoAtomDoubleUpdateReadback
public import Boltzmann.Molecule.Definition73RegularContactSupport
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# One original contact witness for the outgoing two-atom source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79. The explicit geometry is F.top(slot)=G.bottom0,
with the original fixed ends F.bottom0 and G.bottom1.

A nonzero actual G lower integral supplies ONE local output at which the
SAME original Q is nonzero and the actual G kernel satisfies its strict
incoming contact. The original double-update readers then give both
original clocks, the original time-domain tuple, both original incoming F
speed bounds, and the selected outgoing F speed bound at that same state.
G's contact uses its original signed clock, with no time reversal and no
change to the inherited G.bottom1 phase or either atom's C/O kind.

No (9.22) alternative, different-layer premise, source-law identity,
assumed contact support, Bochner integrability, finite source mass or
positivity of epsilon is required. This is a support witness for the
literal outgoing geometry, not a proof of every Proposition 9.3 orientation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalContactWitness

open Classical MeasureTheory ProbabilityTheory
open OutgoingTwoAtomDoubleUpdateReadback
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
theorem exists_original_contact_witness_of_inner_integral_ne_zero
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
  obtain ⟨outputG, originalNonzero, strictContact, contactRadius, _serialOutput⟩ :=
    exists_local_output_of_lintegral_ne_zero (data.incidence.atomKind G) epsilon
      ((presentations G).incomingPhasePair middle.1)
      (fun outputG => Q ((presentations G).updateAllEdgePhaseTimeState middle outputG))
      htest nonzero
  let originalState := (presentations G).updateAllEdgePhaseTimeState middle outputG
  obtain ⟨firstInput, firstOutput, middleInput, _finalInput, secondOutput,
      _bottomRead, _fixedRead⟩ :=
    double_update_readbacks data wellFormed F G different exhaustive presentations
      slot bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
      bottom outputF outputG
  have firstTime : originalState.2 F = outputF.2 := congrArg Prod.snd firstOutput
  have secondTime : originalState.2 G = outputG.2 := congrArg Prod.snd secondOutput
  have firstIncoming : originalState.1 ((presentations F).bottomEdgeAtSlot 0) =
      seed.1 ((presentations F).bottomEdgeAtSlot 0) := congrArg Prod.fst firstInput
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
  refine ⟨outputG, originalNonzero, firstTime, secondTime, originalDomain,
    firstSpeed, secondSpeed, selectedSpeed, ?_, ?_⟩
  · exact (congrArg (fun time : ℝ => time ∈ definition73IncomingTimes
      (selected.1 - inherited.1) (selected.2 - inherited.2)) secondTime).mpr strictAtOutput
  · exact (congrArg (fun time : ℝ =>
      ‖selected.1 - inherited.1 + time • (selected.2 - inherited.2)‖ = epsilon)
      secondTime).mpr radiusAtOutput

end

end Boltzmann.Molecule.OutgoingOriginalContactWitness
