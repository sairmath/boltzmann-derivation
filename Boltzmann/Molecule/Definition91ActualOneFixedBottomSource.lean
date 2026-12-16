module

public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Mathlib.Data.List.OfFn

/-!
# The actual one-fixed-bottom source retains the second bottom phase volume

Locked source: arXiv:2408.07818v3, Proposition 9.1(2),
equation (9.5), printed pages 75--77. This is only the original-source bridge
before the position/sphere change of variables and epsilon normalization.

The literal bottom shape excludes additional empty-edge spectators. The
fixed shape selects the first ORIGINAL bottom edge; actual port injectivity
then identifies the complementary carrier with precisely the second edge.
Its native product volume becomes full PhasePoint volume, not a Dirac or a
probability marginal. Every supplied fixed tuple is retained pointwise.

The existing singleton scheduled kernel supplies the original ordered local
phase/time law and the existing update of the complete original raw state.
The SAME measurable nonnegative test retains all phases and the signed real
clock. No positivity, dimension, contact, integrability, source-equivalence
or normalization premise is added. This is not a physical-indicator,
weak-contact AE, unrestricted Delta or native cut-composition theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedBottomSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- The genuine retained source is the remaining ORIGINAL second phase
volume followed by the actual local law and literal original state update.
The bottom and fixed hypotheses are exact edge identities, not cardinality
or source-law assumptions. -/
theorem lintegral_retainedFixedBottomKernel_eq_local
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge,
      M.IsBottomEnd edge ↔
        edge = (presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
        edge = (presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔
        edge = (presentations (schedule.atomAt
          (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (epsilon : ℝ) (fixed : FixedBottomPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let first : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let seed := fun second : PhasePoint d =>
      definition73BottomSeed ((bottomSplit d M).symm
        (fixed, fun _ : ComplementBottomEdge M => second))
    (∫⁻ state, Q state
      ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ second : PhasePoint d, ∫⁻ output,
        Q ((presentations atom).updateAllEdgePhaseTimeState (seed second) output)
        ∂definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
          (epsilon, (fixed first, second)) ∂volume := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  have bottomShape : ∀ edge : M.Edge,
      M.IsBottomEnd edge ↔ edge = presentation.bottomEdgeAtSlot 0 ∨
        edge = presentation.bottomEdgeAtSlot 1 := bottom_shape
  have fixedShape : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ edge = presentation.bottomEdgeAtSlot 0 := fixed_shape
  let first : FixedBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 0,
      (bottomShape _).mpr (Or.inl rfl)⟩, (fixedShape _).mpr rfl⟩
  have secondNotFixed : presentation.bottomEdgeAtSlot 1 ∉ M.fixedEndEdges := by
    intro member
    have slots : (1 : Fin 2) = 0 :=
      presentation.bottomEdgeAtSlot_injective hpath ((fixedShape _).mp member)
    norm_num at slots
  let secondEdge : ComplementBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 1,
      (bottomShape _).mpr (Or.inr rfl)⟩, secondNotFixed⟩
  letI : Unique (ComplementBottomEdge M) :=
    { default := secondEdge
      uniq := fun edge => by
        rcases (bottomShape edge.1.1).mp edge.1.2 with firstCase | secondCase
        · exact False.elim (edge.2 ((fixedShape _).mpr firstCase))
        · apply Subtype.ext
          apply Subtype.ext
          exact secondCase }
  let bottom := fun second : PhasePoint d =>
    (bottomSplit d M).symm (fixed, fun _ : ComplementBottomEdge M => second)
  let seed := fun second : PhasePoint d => definition73BottomSeed (bottom second)
  change (∫⁻ state, Q state
      ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
    ∫⁻ second : PhasePoint d, ∫⁻ output,
      Q (presentation.updateAllEdgePhaseTimeState (seed second) output)
      ∂definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
        (epsilon, (fixed first, second)) ∂volume
  have incoming : ∀ second : PhasePoint d,
      presentation.incomingPhasePair (seed second).1 = (fixed first, second) := by
    intro second
    have splitRead := (bottomSplit d M).apply_symm_apply
      (fixed, fun _ : ComplementBottomEdge M => second)
    have firstRead : bottom second first.1 = fixed first :=
      congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
        pair.1 first) splitRead
    have secondRead : bottom second secondEdge.1 = second :=
      congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
        pair.2 secondEdge) splitRead
    apply Prod.ext
    · change (definition73BottomSeed (bottom second)).1 first.1.1 = fixed first
      rw [definition73BottomSeed_bottom]
      exact firstRead
    · change (definition73BottomSeed (bottom second)).1 secondEdge.1.1 = second
      rw [definition73BottomSeed_bottom]
      exact secondRead
  have atoms : List.ofFn schedule.atomAt = [atom] := by
    calc
      _ = List.ofFn (fun index : Fin 1 =>
          schedule.atomAt (Fin.cast one.symm index)) :=
        List.ofFn_congr one schedule.atomAt
      _ = _ := by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rfl
  have uniqueVolume : MeasurePreserving
      (MeasurableEquiv.funUnique (ComplementBottomEdge M) (PhasePoint d))
      (volume : Measure (ComplementBottomPhase d M))
      (volume : Measure (PhasePoint d)) :=
    volume_preserving_piUnique (fun _ : ComplementBottomEdge M => PhasePoint d)
  calc
    _ = ∫⁻ other, ∫⁻ state, Q state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          ((bottomSplit d M).symm (fixed, other))
        ∂(volume : Measure (ComplementBottomPhase d M)) :=
      lintegral_retainedFixedBottomKernel schedule presentations epsilon fixed hQ
    _ = ∫⁻ second : PhasePoint d, ∫⁻ state, Q state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          (bottom second) ∂volume := by
      exact MeasurePreserving.lintegral_map_equiv
        (fun other : ComplementBottomPhase d M => ∫⁻ state, Q state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
            ((bottomSplit d M).symm (fixed, other)))
        (MeasurableEquiv.funUnique (ComplementBottomEdge M) (PhasePoint d)).symm
        (uniqueVolume.symm
          (MeasurableEquiv.funUnique (ComplementBottomEdge M) (PhasePoint d)))
    _ = _ := by
      apply lintegral_congr
      intro second
      have updateMeasurable : Measurable
          (fun output : Definition73LocalPhaseTimeOutput d =>
            presentation.updateAllEdgePhaseTimeState (seed second) output) :=
        presentation.measurable_updateAllEdgePhaseTimeState.comp
          (measurable_prodMk_left (x := seed second))
      rw [schedule.definition73RawBottomBoundaryKernel_apply, atoms,
        List.map_singleton]
      change (∫⁻ state, Q state ∂definition73ForwardKernelComposition
        [presentation.definition73RawAtomStateKernel epsilon] (seed second)) = _
      simp only [definition73ForwardKernelComposition, List.foldl_cons, List.foldl_nil,
        Kernel.comp_id]
      rw [presentation.definition73RawAtomStateKernel_apply,
        presentation.definition73RawAtomPhaseTimeKernel_apply, incoming second]
      exact lintegral_map hQ updateMeasurable

end

end Boltzmann.Molecule.ActualOneFixedBottomSource
