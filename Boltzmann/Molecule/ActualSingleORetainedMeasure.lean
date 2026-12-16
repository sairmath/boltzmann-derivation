module

public import Boltzmann.Molecule.ActualOneFixedTopSlotOneSource
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The retained single-O measure in its original fixed-top coordinates

The proved original slot-zero and slot-one nonnegative source laws identify
the complete retained measure with the measurable raw decoder applied to
other-top volume followed by the original ordered O-contact kernel. The
schedule, presentation family, fixed tuple, branch owners and event clock
are unchanged. Both identities hold at every supplied fixed tuple.

The signed readbacks below use only the integral map theorem. They do not
exchange signed integrals or assert integrability of an arbitrary input.
For the I3 physical signed marginal, integrability of the actual
section14InputQ and the physical event comparison remain separate steps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleORetainedMeasure

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Decode the actual sole scheduled atom, retaining its original bottom
owners, ordered phase pair, complete all-edge state and original time.
The two source theorems supply precisely their original ordered top pair. -/
def singleORetainedRawDecode
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (fixed : FixedTopPhase d M)
    (orderedPair : PhasePoint d → PhasePoint d × PhasePoint d)
    (point : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d))) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let owners := actualBottomOwnerPair schedule presentations index
  let top := (topSplit hpath).symm
    (fixed, fun _ : ComplementTopLine hpath => point.1)
  terminalRawChart schedule hpath presentations index one.symm
    (definition73GrowingHistoryAppend 0
      (backwardZeroHistory hpath
        (Function.update (Function.update top owners.1 point.2.2.1)
          owners.2 point.2.2.2),
        (orderedPair point.1, point.2.1)))

/-- The original complete-state decoder is measurable whenever its
supplied ordered top-pair reader is measurable. -/
theorem measurable_singleORetainedRawDecode
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (fixed : FixedTopPhase d M)
    (orderedPair : PhasePoint d → PhasePoint d × PhasePoint d)
    (pairMeasurable : Measurable orderedPair) :
    Measurable (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair) := by
  classical
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let owners := actualBottomOwnerPair schedule presentations index
  let top := fun other : PhasePoint d =>
    (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => other)
  have topMeasurable : Measurable top :=
    (topSplit hpath).symm.measurable.comp
      (measurable_const.prodMk
        (Measurable.of_eval (f := fun other _ => other) (fun _ => measurable_id)))
  have firstUpdate : Measurable (fun point :
      PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      Function.update (top point.1) owners.1 point.2.2.1) :=
    measurable_update'.comp
      ((topMeasurable.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have bothUpdates : Measurable (fun point :
      PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      Function.update (Function.update (top point.1) owners.1 point.2.2.1)
        owners.2 point.2.2.2) :=
    measurable_update'.comp
      (firstUpdate.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact (terminalRawChart schedule hpath presentations index one.symm).measurable.comp
    ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
      (((measurable_backwardZeroHistory (d := d) hpath).comp bothUpdates).prodMk
        ((pairMeasurable.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))))

/-- Every original fixed tuple in literal slot zero has its exact
retained measure, with no parameter-null exception and no target-law
premise, as the original raw decoder of other-top volume and O contact. -/
theorem retainedFixedTopKernel_eq_map_compProd_O_slotZero
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (kindEq : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (epsilon : ℝ) (fixed : FixedTopPhase d M) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let first : FixedTopEdge M :=
      ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let orderedPair := fun other : PhasePoint d => (fixed first, other)
    let fiber := (definition73RegularContactKernel d .O).comap
      (fun other : PhasePoint d => (epsilon, orderedPair other))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    retainedFixedTopKernel schedule hpath presentations epsilon fixed =
      Measure.map (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair)
        ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) := by
  classical
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  let first : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let orderedPair := fun other : PhasePoint d => (fixed first, other)
  let fiber := (definition73RegularContactKernel d .O).comap
    (fun other : PhasePoint d => (epsilon, orderedPair other))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
    isSFiniteKernel_definition73RegularContactKernel d .O
  have decoderMeasurable : Measurable
      (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair) :=
    measurable_singleORetainedRawDecode schedule hpath presentations one fixed orderedPair
      (measurable_const.prodMk measurable_id)
  change retainedFixedTopKernel schedule hpath presentations epsilon fixed =
    Measure.map (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair)
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber)
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [lintegral_map hQ decoderMeasurable]
  rw [Measure.lintegral_compProd
    (f := fun point => Q (singleORetainedRawDecode
      schedule hpath presentations one fixed orderedPair point))
    (hQ.comp decoderMeasurable)]
  have original := ActualOneFixedTopSource.lintegral_retainedFixedTopKernel_eq_local
    schedule hpath presentations one top_shape fixed_shape epsilon fixed hQ
  simp only [kindEq] at original
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
    ∫⁻ other : PhasePoint d, ∫⁻ output,
      Q (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair (other, output))
      ∂definition73RegularContactKernel d .O (epsilon, orderedPair other) ∂volume at original
  exact original

/-- The same every-fixed retained measure in literal slot one keeps the
ordered input `(other, fixed)`. No presentation or branch owner is swapped. -/
theorem retainedFixedTopKernel_eq_map_compProd_O_slotOne
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (kindEq : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (epsilon : ℝ) (fixed : FixedTopPhase d M) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let second : FixedTopEdge M :=
      ⟨⟨presentation.topEdgeAtSlot 1, (top_shape _).mpr (Or.inr rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let orderedPair := fun other : PhasePoint d => (other, fixed second)
    let fiber := (definition73RegularContactKernel d .O).comap
      (fun other : PhasePoint d => (epsilon, orderedPair other))
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    retainedFixedTopKernel schedule hpath presentations epsilon fixed =
      Measure.map (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair)
        ((volume : Measure (PhasePoint d)) ⊗ₘ fiber) := by
  classical
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  let second : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 1, (top_shape _).mpr (Or.inr rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let orderedPair := fun other : PhasePoint d => (other, fixed second)
  let fiber := (definition73RegularContactKernel d .O).comap
    (fun other : PhasePoint d => (epsilon, orderedPair other))
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
    isSFiniteKernel_definition73RegularContactKernel d .O
  have decoderMeasurable : Measurable
      (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair) :=
    measurable_singleORetainedRawDecode schedule hpath presentations one fixed orderedPair
      (measurable_id.prodMk measurable_const)
  change retainedFixedTopKernel schedule hpath presentations epsilon fixed =
    Measure.map (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair)
      ((volume : Measure (PhasePoint d)) ⊗ₘ fiber)
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [lintegral_map hQ decoderMeasurable]
  rw [Measure.lintegral_compProd
    (f := fun point => Q (singleORetainedRawDecode
      schedule hpath presentations one fixed orderedPair point))
    (hQ.comp decoderMeasurable)]
  have original := ActualOneFixedTopSlotOneSource.lintegral_retainedFixedTopKernel_eq_local_O_slotOne
    schedule hpath presentations one kindEq top_shape fixed_shape epsilon fixed hQ
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
    ∫⁻ other : PhasePoint d, ∫⁻ output,
      Q (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair (other, output))
      ∂definition73RegularContactKernel d .O (epsilon, orderedPair other) ∂volume at original
  exact original

/-- A measurable signed complete-state input reads back through the
slot-zero measure map. No signed exchange of the two source integrals is
made, and no integrability of an arbitrary input is claimed. -/
theorem integral_retainedFixedTopKernel_eq_joint_O_slotZero
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (kindEq : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (epsilon : ℝ) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ} (hQ : Measurable Q) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let first : FixedTopEdge M :=
      ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let orderedPair := fun other : PhasePoint d => (fixed first, other)
    let fiber := (definition73RegularContactKernel d .O).comap
      (fun other : PhasePoint d => (epsilon, orderedPair other))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    (∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫ point, Q (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point)
        ∂((volume : Measure (PhasePoint d)) ⊗ₘ fiber) := by
  rw [retainedFixedTopKernel_eq_map_compProd_O_slotZero schedule hpath presentations
    one kindEq top_shape fixed_shape epsilon fixed]
  exact integral_map_of_stronglyMeasurable
    (measurable_singleORetainedRawDecode schedule hpath presentations one fixed _
      (measurable_const.prodMk measurable_id)) hQ.stronglyMeasurable

/-- The measurable signed map readback in original slot one, with the
same complete raw decoder and the original `(other, fixed)` O kernel. -/
theorem integral_retainedFixedTopKernel_eq_joint_O_slotOne
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (kindEq : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (epsilon : ℝ) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ} (hQ : Measurable Q) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let second : FixedTopEdge M :=
      ⟨⟨presentation.topEdgeAtSlot 1, (top_shape _).mpr (Or.inr rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let orderedPair := fun other : PhasePoint d => (other, fixed second)
    let fiber := (definition73RegularContactKernel d .O).comap
      (fun other : PhasePoint d => (epsilon, orderedPair other))
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    (∫ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫ point, Q (singleORetainedRawDecode schedule hpath presentations one fixed orderedPair point)
        ∂((volume : Measure (PhasePoint d)) ⊗ₘ fiber) := by
  rw [retainedFixedTopKernel_eq_map_compProd_O_slotOne schedule hpath presentations
    one kindEq top_shape fixed_shape epsilon fixed]
  exact integral_map_of_stronglyMeasurable
    (measurable_singleORetainedRawDecode schedule hpath presentations one fixed _
      (measurable_id.prodMk measurable_const)) hQ.stronglyMeasurable

end
end Boltzmann.Molecule.ActualSingleORetainedMeasure
