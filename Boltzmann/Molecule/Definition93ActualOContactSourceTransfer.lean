module

public import Boltzmann.Molecule.Definition91ActualAngularSourceSupport

/-!
# The legal O second-output contact branch under the actual retained source

Locked arXiv:2408.07818v3,
Proposition 9.3(1), equations (9.26)--(9.29), printed pages 78--79.

For the original one-fixed-bottom O atom, the FULL phase on literal top
slot one equals the phase on literal bottom slot one almost everywhere
for the actual retained source, at every supplied fixed tuple. This is
proved on each original angular input using the actual overlap output
and bottom-seed/update readbacks, then transported by the established
source-support theorem. No ambient-AE assertion is restricted to a fiber.

The measurable equality-set cutoff of any measurable ENNReal test is
source-AE the SAME test and has the SAME lower integral. Nonzero cutoff
values retain original support and give the exact phase equality
pointwise. Thus a later original O j=4 contact condition may be read as
the incoming j=2 condition without assuming that its existential time
projection is measurable. Signed clocks and all original coordinates
remain unchanged, and no integrability or source identity is assumed.

This module does not assert the forbidden O j=3 contact gain, a two-atom
mixed-fixed cut identity, unrestricted Delta or full Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOContactSourceTransfer

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- Full original top-slot-one and bottom-slot-one phases agree for the
actual retained O source, not on arbitrary raw states or ambient volume. -/
theorem ae_retainedFixedBottomKernel_O_second_phase_eq
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M) :
    let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
      state.1 (presentation.topEdgeAtSlot 1) =
        state.1 (presentation.bottomEdgeAtSlot 1) := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  have kind : M.atomKind atom = .O := hO
  let first : FixedBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  have secondNotFixed : presentation.bottomEdgeAtSlot 1 ∉ M.fixedEndEdges := by
    intro member
    have slots : (1 : Fin 2) = 0 :=
      presentation.bottomEdgeAtSlot_injective hpath ((fixed_shape _).mp member)
    norm_num at slots
  let secondEdge : ComplementBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 1,
      (bottom_shape _).mpr (Or.inr rfl)⟩, secondNotFixed⟩
  let z₁ := fixed first
  let seed := fun second : PhasePoint d =>
    definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => second))
  let second (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      PhasePoint d := (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :=
    presentation.updateAllEdgePhaseTimeState (seed (second time omega v₂))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, (z₁, second time omega v₂)), time)
  let equalPhases : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | state.1 (presentation.topEdgeAtSlot 1) =
      state.1 (presentation.bottomEdgeAtSlot 1)}
  have measurable_equalPhases : MeasurableSet equalPhases :=
    measurableSet_eq_fun
      ((measurable_pi_apply (presentation.topEdgeAtSlot 1)).comp measurable_fst)
      ((measurable_pi_apply (presentation.bottomEdgeAtSlot 1)).comp measurable_fst)
  have second_seed (z : PhasePoint d) : (seed z).1 secondEdge.1.1 = z := by
    change (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => z))).1 secondEdge.1.1 = z
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => z))
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 secondEdge.1.1 = second time omega v₂ := by
    change presentation.updateOutgoingAllEdgePhase _ _ secondEdge.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ secondEdge.1.1 secondEdge.1.2]
    exact second_seed _
  have top_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 (presentation.topEdgeAtSlot 1) = second time omega v₂ := by
    change presentation.updateOutgoingAllEdgePhase _ _ (presentation.topEdgeAtSlot 1) = _
    simp only [presentation.updateOutgoingAllEdgePhase_apply_topEdgeAtSlot hpath,
      definition73PhasePairAtSlot_one, kind, definition73SerialOutput]
  have angular_mem (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      input time omega v₂ ∈ equalPhases := by
    change (input time omega v₂).1 (presentation.topEdgeAtSlot 1) =
      (input time omega v₂).1 secondEdge.1.1
    rw [top_read, second_read]
  change ∀ᵐ state ∂retainedFixedBottomKernel schedule presentations epsilon fixed,
    state ∈ equalPhases
  exact ActualAngularSourceSupport.ae_mem_retainedFixedBottomKernel_of_angular
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed
    equalPhases measurable_equalPhases (by
      change ∀ (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d),
        input time omega v₂ ∈ equalPhases
      exact angular_mem)

/-- Cutting off only where the two literal phases agree preserves the
actual ENNReal source integral. Nonzero cutoff values inherit the SAME
original test support and permit pointwise O-output-to-input contact reads. -/
theorem measurable_cutoff_and_lintegral_O_second_phase_eq
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    let equalPhases : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | state.1 (presentation.topEdgeAtSlot 1) =
        state.1 (presentation.bottomEdgeAtSlot 1)}
    let cutoff := equalPhases.indicator Q
    Measurable cutoff ∧
      (∀ state, cutoff state ≠ 0 → Q state ≠ 0 ∧
        state.1 (presentation.topEdgeAtSlot 1) =
          state.1 (presentation.bottomEdgeAtSlot 1)) ∧
      cutoff =ᵐ[retainedFixedBottomKernel schedule presentations epsilon fixed] Q ∧
      (∫⁻ state, cutoff state
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
        ∫⁻ state, Q state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed := by
  let presentation := presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
  let equalPhases : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | state.1 (presentation.topEdgeAtSlot 1) =
      state.1 (presentation.bottomEdgeAtSlot 1)}
  let cutoff := equalPhases.indicator Q
  have measurable_equalPhases : MeasurableSet equalPhases :=
    measurableSet_eq_fun
      ((measurable_pi_apply (presentation.topEdgeAtSlot 1)).comp measurable_fst)
      ((measurable_pi_apply (presentation.bottomEdgeAtSlot 1)).comp measurable_fst)
  have nonzero_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) : Q state ≠ 0 ∧ state ∈ equalPhases := by
    have member : state ∈ equalPhases := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    exact ⟨by simpa only [cutoff, Set.indicator_of_mem member] using nonzero, member⟩
  have same_source :
      cutoff =ᵐ[retainedFixedBottomKernel schedule presentations epsilon fixed] Q := by
    filter_upwards [ae_retainedFixedBottomKernel_O_second_phase_eq
      hd schedule hpath presentations one bottom_shape fixed_shape hO he fixed] with state phases
    exact Set.indicator_of_mem (show state ∈ equalPhases from phases) Q
  exact ⟨hQ.indicator measurable_equalPhases, nonzero_support,
    same_source, lintegral_congr_ae same_source⟩

end

end Boltzmann.Molecule.ActualOContactSourceTransfer
