module

public import Boltzmann.Molecule.Definition93OutgoingTwoAtomBottomCarriers
public import Boltzmann.Molecule.Definition93OutgoingTwoAtomForwardSource

/-!
# Native original source with the sole free bottom phase exposed

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, outgoing j=3/j=4 in the explicitly stated orientation.

The original complementary bottom volume is exactly F.bottom1 volume.
Every original fixed bottom tuple is retained. F receives its original
fixed bottom0 and that free phase; G receives the selected actual F output
and its original fixed bottom1. Both original real clocks and every raw
edge coordinate remain inside the SAME original Q after both updates.
No source law, fiber integrability, artificial contact support, atom-kind,
clock reversal, normalization or cut-output hypothesis is introduced.
Other fixed-top and O mixed-fixed orientations remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalSingletonSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OutgoingTwoAtomForwardSource
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The exact original retained source is native free-phase volume and two
dependent actual forward contacts, for every supplied original fixed tuple. -/
theorem lintegral_retainedFixedBottomKernel_eq_two_local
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
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let first : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations F).bottomEdgeAtSlot 0,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let last : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations G).bottomEdgeAtSlot 1,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let seed := fun second : PhasePoint d => definition73BottomSeed
      ((bottomSplit d data.incidence).symm
        (fixed, fun _ : ComplementBottomEdge data.incidence => second))
    (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ second : PhasePoint d, ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
        ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
          Q ((presentations G).updateAllEdgePhaseTimeState
            ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
          ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
            (epsilon, (definition73PhasePairAtSlot outputF.1 slot, fixed last))
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
          (epsilon, (fixed first, second)) ∂volume := by
  let hp := wellFormed.linePathWellFormed
  let first : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations F).bottomEdgeAtSlot 0,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let last : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations G).bottomEdgeAtSlot 1,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let secondEdge := complementBottomEdge data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
  letI := complementBottomUnique data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
  let bottom := fun second : PhasePoint d => (bottomSplit d data.incidence).symm
    (fixed, fun _ : ComplementBottomEdge data.incidence => second)
  let seed := fun second : PhasePoint d => definition73BottomSeed (bottom second)
  have fixedRead (second : PhasePoint d) (edge : FixedBottomEdge data.incidence) :
      (seed second).1 edge.1.1 = fixed edge := by
    change (definition73BottomSeed (bottom second)).1 edge.1.1 = _
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d data.incidence ×
      ComplementBottomPhase d data.incidence => pair.1 edge)
      ((bottomSplit d data.incidence).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge data.incidence => second))
  have incomingF (second : PhasePoint d) :
      (presentations F).incomingPhasePair (seed second).1 = (fixed first, second) := by
    apply Prod.ext
    · exact fixedRead second first
    · change (definition73BottomSeed (bottom second)).1 secondEdge.1.1 = second
      rw [definition73BottomSeed_bottom]
      exact congrArg (fun pair : FixedBottomPhase d data.incidence ×
        ComplementBottomPhase d data.incidence => pair.2 secondEdge)
        ((bottomSplit d data.incidence).apply_symm_apply
          (fixed, fun _ : ComplementBottomEdge data.incidence => second))
  have incomingG (second : PhasePoint d) (outputF : Definition73LocalPhaseTimeOutput d) :
      (presentations G).incomingPhasePair
        ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF).1 =
          (definition73PhasePairAtSlot outputF.1 slot, fixed last) := by
    apply Prod.ext
    · change ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF).1
        ((presentations G).bottomEdgeAtSlot 0) = _
      rw [secondBond, ← firstBond]
      exact (presentations F).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot
        hp (seed second) outputF slot
    · change (presentations F).updateOutgoingAllEdgePhase (seed second).1 outputF.1
        last.1.1 = fixed last
      rw [(presentations F).updateOutgoingAllEdgePhase_apply_bottomEnd hp
        (seed second).1 outputF.1 last.1.1 last.1.2]
      exact fixedRead second last
  have nativeVolume : MeasurePreserving
      (MeasurableEquiv.funUnique (ComplementBottomEdge data.incidence) (PhasePoint d))
      (volume : Measure (ComplementBottomPhase d data.incidence))
      (volume : Measure (PhasePoint d)) := by
    convert measurePreserving_complementBottomPhaseChart
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty d using 1 <;> congr 2
    exact Subsingleton.elim _ _
  change (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
    ∫⁻ second : PhasePoint d, ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
      ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
        Q ((presentations G).updateAllEdgePhaseTimeState
          ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (definition73PhasePairAtSlot outputF.1 slot, fixed last))
      ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
        (epsilon, (fixed first, second)) ∂volume
  calc
    _ = ∫⁻ other, ∫⁻ state, Q state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          ((bottomSplit d data.incidence).symm (fixed, other))
        ∂(volume : Measure (ComplementBottomPhase d data.incidence)) :=
      lintegral_retainedFixedBottomKernel schedule presentations epsilon fixed hQ
    _ = ∫⁻ second : PhasePoint d, ∫⁻ state, Q state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          (bottom second) ∂volume := by
      exact MeasurePreserving.lintegral_map_equiv
        (fun other : ComplementBottomPhase d data.incidence => ∫⁻ state, Q state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
            ((bottomSplit d data.incidence).symm (fixed, other)))
        (MeasurableEquiv.funUnique (ComplementBottomEdge data.incidence) (PhasePoint d)).symm
        (nativeVolume.symm
          (MeasurableEquiv.funUnique (ComplementBottomEdge data.incidence) (PhasePoint d)))
    _ = _ := by
      apply lintegral_congr
      intro second
      rw [lintegral_rawBottomBoundaryKernel_two_forward hp schedule F G different exhaustive
        presentations slot (firstBond.trans secondBond.symm) epsilon (bottom second) hQ]
      change (∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
        ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
          Q ((presentations G).updateAllEdgePhaseTimeState
            ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
          ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
            (epsilon, (presentations G).incomingPhasePair
              ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF).1)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
          (epsilon, (presentations F).incomingPhasePair (seed second).1)) = _
      rw [incomingF second]
      apply lintegral_congr
      intro outputF
      rw [incomingG second outputF]

end

end Boltzmann.Molecule.OutgoingOriginalSingletonSource
