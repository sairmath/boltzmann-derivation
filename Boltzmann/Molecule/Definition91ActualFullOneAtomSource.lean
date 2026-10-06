module

public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Mathlib.Data.List.OfFn
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The original one-atom source in its two actual bottom coordinates

Locked source: arXiv:2408.07818v3, Proposition 9.1(3),
equation (9.6), printed pages 75--77. This is the raw-source bridge before
the angular change of variables and the original epsilon normalization.

The literal bottom shape excludes additional empty-edge spectators. The
ordered chart reads the two original bottom slots, and its inverse supplies
the EXISTING bottom seed. Native bottom volume is genuinely transported to
the product of the two PhasePoint volumes, with scalar one. The actual
singleton schedule then executes its original local phase/time law and
updates the complete original edge/time state.

No fixed flag is changed. This scheduled joint source integrates ALL bottom
phases regardless of their flags, so this raw identity needs no fullness
assumption. A later full-associated consumer must supply fullness itself.
The SAME measurable nonnegative Q is retained, including zero/infinite
integrals, arbitrary dimensions, real epsilon and C/O kind. No assumed
source identity, contact, support, L1, probability normalization, physical
indicator, unrestricted Delta or native cut-composition claim is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullOneAtomSource

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {atom : M.Atom}

attribute [local instance 2000] Fintype.ofFinite

private def bottomSlotEquiv
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1) :
    Fin 2 ≃ M.BottomEnd := by
  have bottom_mem (slot : Fin 2) : M.IsBottomEnd (presentation.bottomEdgeAtSlot slot) := by
    apply (bottom_shape _).mpr
    fin_cases slot
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact Equiv.ofBijective
    (fun slot => ⟨presentation.bottomEdgeAtSlot slot, bottom_mem slot⟩)
    ⟨by
      intro first second same
      exact presentation.bottomEdgeAtSlot_injective hpath (congrArg Subtype.val same), by
      intro edge
      rcases (bottom_shape edge.1).mp edge.2 with first | second
      · exact ⟨0, Subtype.ext first.symm⟩
      · exact ⟨1, Subtype.ext second.symm⟩⟩

/-- The literal first and second original bottom phases, in presentation
order. This uses the actual edge equivalence, not only its cardinality. -/
def bottomPairChart (d : ℕ)
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1) :
    Definition73BottomEndPhaseConfiguration d M ≃ᵐ PhasePoint d × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft (fun _ : M.BottomEnd => PhasePoint d)
    (bottomSlotEquiv hpath presentation bottom_shape)).symm.trans
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))

/-- Both coordinates are literal original edge readers. -/
theorem bottomPairChart_apply (d : ℕ)
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    bottomPairChart d hpath presentation bottom_shape bottom =
      (bottom ⟨presentation.bottomEdgeAtSlot 0, (bottom_shape _).mpr (Or.inl rfl)⟩,
        bottom ⟨presentation.bottomEdgeAtSlot 1, (bottom_shape _).mpr (Or.inr rfl)⟩) := rfl

/-- Inverting the actual chart and using the original seed gives exactly
the supplied ordered incoming pair at every parameter value. -/
theorem bottomPairChart_symm_incoming (d : ℕ)
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1)
    (phases : PhasePoint d × PhasePoint d) :
    presentation.incomingPhasePair
      (definition73BottomSeed
        ((bottomPairChart d hpath presentation bottom_shape).symm phases)).1 = phases := by
  let bottom := (bottomPairChart d hpath presentation bottom_shape).symm phases
  let first : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 0, (bottom_shape _).mpr (Or.inl rfl)⟩
  let second : M.BottomEnd :=
    ⟨presentation.bottomEdgeAtSlot 1, (bottom_shape _).mpr (Or.inr rfl)⟩
  have readers := (bottomPairChart d hpath presentation bottom_shape).apply_symm_apply phases
  rw [bottomPairChart_apply] at readers
  apply Prod.ext
  · change (definition73BottomSeed bottom).1 first.1 = phases.1
    rw [definition73BottomSeed_bottom]
    exact congrArg Prod.fst readers
  · change (definition73BottomSeed bottom).1 second.1 = phases.2
    rw [definition73BottomSeed_bottom]
    exact congrArg Prod.snd readers

/-- Native bottom product volume becomes two original phase volumes with
coefficient one. No singular output law is replaced by ordinary volume. -/
theorem measurePreserving_bottomPairChart (d : ℕ)
    (hpath : M.LinePathWellFormed)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = presentation.bottomEdgeAtSlot 0 ∨ edge = presentation.bottomEdgeAtSlot 1) :
    MeasurePreserving (bottomPairChart d hpath presentation bottom_shape)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : M.BottomEnd => PhasePoint d)
    (bottomSlotEquiv hpath presentation bottom_shape)).symm
      (MeasurableEquiv.piCongrLeft (fun _ : M.BottomEnd => PhasePoint d)
        (bottomSlotEquiv hpath presentation bottom_shape))
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp reindex

/-- The original scheduled source is its genuine two-bottom-volume
integral followed by the actual sole local law and original state update.
Fullness is deliberately not required by this raw-source identity. -/
theorem lintegral_scheduledRegularJointMeasure_eq_local
    {d : ℕ} (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    let actualAtom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let seedPair := fun phases : PhasePoint d × PhasePoint d =>
      definition73BottomSeed ((bottomPairChart d hpath
        (presentations actualAtom) bottom_shape).symm phases)
    (∫⁻ state, Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ first : PhasePoint d, ∫⁻ second : PhasePoint d, ∫⁻ output,
        Q ((presentations actualAtom).updateAllEdgePhaseTimeState
          (seedPair (first, second)) output)
        ∂definition73PhaseTimeRegularContactKernel d (M.atomKind actualAtom)
          (epsilon, (first, second)) ∂volume ∂volume := by
  let actualAtom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations actualAtom
  let chart := bottomPairChart d hpath presentation bottom_shape
  let seedPair := fun phases : PhasePoint d × PhasePoint d =>
    definition73BottomSeed (chart.symm phases)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI := schedule.isSFiniteKernel_definition73RawBottomBoundaryKernel
    (d := d) presentations epsilon
  have hinner : Measurable
      (fun bottom : Definition73BottomEndPhaseConfiguration d M =>
        ∫⁻ state, Q state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom) :=
    hQ.lintegral_kernel
  have atoms : List.ofFn schedule.atomAt = [actualAtom] := by
    calc
      _ = List.ofFn (fun index : Fin 1 =>
          schedule.atomAt (Fin.cast one.symm index)) :=
        List.ofFn_congr one schedule.atomAt
      _ = _ := by
        simp only [List.ofFn_succ, List.ofFn_zero]
        rfl
  change (∫⁻ state, Q state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ first : PhasePoint d, ∫⁻ second : PhasePoint d, ∫⁻ output,
      Q (presentation.updateAllEdgePhaseTimeState (seedPair (first, second)) output)
      ∂definition73PhaseTimeRegularContactKernel d (M.atomKind actualAtom)
        (epsilon, (first, second)) ∂volume ∂volume
  calc
    _ = ∫⁻ bottom, ∫⁻ state, Q state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) :=
      schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon hQ
    _ = ∫⁻ phases : PhasePoint d × PhasePoint d, ∫⁻ state, Q state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon (chart.symm phases)
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
      MeasurePreserving.lintegral_map_equiv _ chart.symm
        ((measurePreserving_bottomPairChart d hpath presentation bottom_shape).symm chart)
    _ = ∫⁻ first : PhasePoint d, ∫⁻ second : PhasePoint d, ∫⁻ state, Q state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          (chart.symm (first, second)) ∂volume ∂volume :=
      lintegral_prod _ (hinner.comp chart.symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro first
      apply lintegral_congr
      intro second
      have updateMeasurable : Measurable
          (fun output : Definition73LocalPhaseTimeOutput d =>
            presentation.updateAllEdgePhaseTimeState (seedPair (first, second)) output) :=
        presentation.measurable_updateAllEdgePhaseTimeState.comp
          (measurable_prodMk_left (x := seedPair (first, second)))
      rw [schedule.definition73RawBottomBoundaryKernel_apply, atoms, List.map_singleton]
      change (∫⁻ state, Q state ∂definition73ForwardKernelComposition
        [presentation.definition73RawAtomStateKernel epsilon] (seedPair (first, second))) = _
      simp only [definition73ForwardKernelComposition, List.foldl_cons, List.foldl_nil,
        Kernel.comp_id]
      rw [presentation.definition73RawAtomStateKernel_apply,
        presentation.definition73RawAtomPhaseTimeKernel_apply]
      have incoming : presentation.incomingPhasePair (seedPair (first, second)).1 =
          (first, second) :=
        bottomPairChart_symm_incoming d hpath presentation bottom_shape (first, second)
      rw [incoming]
      exact lintegral_map hQ updateMeasurable

end

end Boltzmann.Molecule.ActualFullOneAtomSource
