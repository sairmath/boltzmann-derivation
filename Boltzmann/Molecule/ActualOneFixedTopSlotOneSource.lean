module

public import Boltzmann.Molecule.ActualOneFixedTopSource

/-!
# The original slot-one fixed-top source for a sole O atom

Locked arXiv:2408.07818v3, Definition 7.3, Remark 7.7 and equation (14.2).
The actual Section-14 physical row may have its fixed root top in the
original presentation's second slot. Its retained source is then first-top
volume followed by the original ordered O kernel at `(other, fixed)`.

The original schedule, presentation family, branch owners and stored
ordered history are all retained. The existing singleton backward law is
read at every supplied fixed tuple, with coefficient-one complementary
volume. No presentation replacement, physical-event identity, contact,
positive diameter/dimension, fixed-parameter AE or integral-equality premise
is used. The physical signed-row event producer remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopSlotOneSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open TerminalFreeBackwardKernel ActualReverseLivePairIntegral
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- A sole original O atom with its literal second top fixed has the
other-first local overlap formula at every fixed tuple. The complete raw
decoder keeps the original branch order and the original event clock. -/
theorem lintegral_retainedFixedTopKernel_eq_local_O_slotOne
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (kindEq : M.atomKind (schedule.atomAt
      (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (epsilon : ℝ) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let second : FixedTopEdge M :=
      ⟨⟨presentation.topEdgeAtSlot 1, (top_shape _).mpr (Or.inr rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let owners := actualBottomOwnerPair schedule presentations index
    let top := fun other : PhasePoint d =>
      (topSplit hpath).symm
        (fixed, fun _ : ComplementTopLine hpath => other)
    let backward : Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
    let decode := fun (other : PhasePoint d)
        (output : ℝ × (PhasePoint d × PhasePoint d)) =>
      terminalRawChart schedule hpath presentations index one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hpath
            (Function.update (Function.update (top other)
              owners.1 output.2.1) owners.2 output.2.2),
            ((other, fixed second), output.1)))
    (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ other : PhasePoint d, ∫⁻ output, Q (decode other output)
        ∂backward (other, fixed second) ∂volume := by
  classical
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  have kind : M.atomKind (schedule.atomAt index) = .O := kindEq
  have topShape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.topEdgeAtSlot 1 :=
    top_shape
  have fixedShape : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ edge = presentation.topEdgeAtSlot 1 := fixed_shape
  let second : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 1, (topShape _).mpr (Or.inr rfl)⟩,
      (fixedShape _).mpr rfl⟩
  let firstEdge : M.TopEnd :=
    ⟨presentation.topEdgeAtSlot 0, (topShape _).mpr (Or.inl rfl)⟩
  have firstNotFixed : presentation.topEdgeAtSlot 0 ∉ M.fixedEndEdges := by
    intro member
    have slots : (0 : Fin 2) = 1 :=
      presentation.topEdgeAtSlot_injective hpath ((fixedShape _).mp member)
    norm_num at slots
  let firstLine : ComplementTopLine hpath :=
    ⟨M.lineOfEdge firstEdge.1, by
      rw [hpath.lineEnds.topEndOf_lineOfEdge firstEdge]
      exact firstNotFixed⟩
  letI : Unique (ComplementTopLine hpath) :=
    { default := firstLine
      uniq := fun line => by
        rcases (topShape _).mp (hpath.lineEnds.topEndOf line.1).2 with
          firstCase | secondCase
        · apply Subtype.ext
          exact (hpath.lineEnds.lineOfEdge_topEndOf line.1).symm.trans
            (congrArg M.lineOfEdge firstCase)
        · exact False.elim (line.2 ((fixedShape _).mpr secondCase)) }
  let owners := actualBottomOwnerPair schedule presentations index
  let top := fun other : PhasePoint d =>
    (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => other)
  let backward : Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d .O).comap
      (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
      (measurable_const.prodMk measurable_id)
  let decode := fun (other : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath
          (Function.update (Function.update (top other)
            owners.1 output.2.1) owners.2 output.2.2),
          ((other, fixed second), output.1)))
  have ownerFirst : owners.1 = M.lineOfEdge (presentation.topEdgeAtSlot 0) := by
    have edge : presentation.topEdgeAtSlot 0 =
        (hpath.lineEnds.topEndOf owners.1).1 :=
      terminal_topFirst_eq_originalTop schedule hpath presentations index one.symm
    exact (hpath.lineEnds.lineOfEdge_topEndOf owners.1).symm.trans
      (congrArg M.lineOfEdge edge.symm)
  have ownerSecond : owners.2 = M.lineOfEdge (presentation.topEdgeAtSlot 1) := by
    have edge : presentation.topEdgeAtSlot 1 =
        (hpath.lineEnds.topEndOf owners.2).1 :=
      terminal_topSecond_eq_originalTop schedule hpath presentations index one.symm
    exact (hpath.lineEnds.lineOfEdge_topEndOf owners.2).symm.trans
      (congrArg M.lineOfEdge edge.symm)
  have topPair (other : PhasePoint d) :
      actualTopOutputPair schedule presentations index (top other) =
        (other, fixed second) := by
    have splitRead := (topSplit (d := d) hpath).apply_symm_apply
      (fixed, fun _ : ComplementTopLine hpath => other)
    rw [topSplit_apply] at splitRead
    have firstRead := congrArg
      (fun pair : FixedTopPhase d M × ComplementTopPhase d hpath => pair.2 firstLine)
      splitRead
    have secondRead := congrArg
      (fun pair : FixedTopPhase d M × ComplementTopPhase d hpath => pair.1 second)
      splitRead
    change top other (M.lineOfEdge (presentation.topEdgeAtSlot 0)) = other
      at firstRead
    change top other (M.lineOfEdge (presentation.topEdgeAtSlot 1)) = fixed second
      at secondRead
    change (top other owners.1, top other owners.2) = (other, fixed second)
    rw [ownerFirst, ownerSecond]
    exact Prod.ext firstRead secondRead
  have uniqueVolume : MeasurePreserving
      (MeasurableEquiv.funUnique (ComplementTopLine hpath) (PhasePoint d))
      (volume : Measure (ComplementTopPhase d hpath))
      (volume : Measure (PhasePoint d)) :=
    volume_preserving_piUnique (fun _ : ComplementTopLine hpath => PhasePoint d)
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
    ∫⁻ other : PhasePoint d, ∫⁻ output, Q (decode other output)
      ∂backward (other, fixed second) ∂volume
  calc
    _ = ∫⁻ other, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hpath presentations epsilon
          ((topSplit hpath).symm (fixed, other))
        ∂(volume : Measure (ComplementTopPhase d hpath)) :=
      lintegral_retainedFixedTopKernel schedule hpath presentations epsilon fixed hQ
    _ = ∫⁻ other : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hpath presentations epsilon (top other)
        ∂volume := by
      exact MeasurePreserving.lintegral_map_equiv
        (fun other : ComplementTopPhase d hpath => ∫⁻ state, Q state
          ∂backwardRegularStateKernel schedule hpath presentations epsilon
            ((topSplit hpath).symm (fixed, other)))
        (MeasurableEquiv.funUnique (ComplementTopLine hpath) (PhasePoint d)).symm
        (uniqueVolume.symm
          (MeasurableEquiv.funUnique (ComplementTopLine hpath) (PhasePoint d)))
    _ = _ := by
      apply lintegral_congr
      intro other
      let stepState := fun step : ℝ × Definition73LinePhaseConfiguration d M =>
        terminalRawChart schedule hpath presentations index one.symm
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hpath step.2,
              (actualTopOutputPair schedule presentations index (top other), step.1)))
      have stepMeasurable : Measurable stepState :=
        (terminalRawChart schedule hpath presentations index one.symm).measurable.comp
          ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
            (((measurable_backwardZeroHistory (d := d) hpath).comp measurable_snd).prodMk
              (measurable_const.prodMk measurable_fst)))
      have sourceMap :
          (actualReverseLiveKernel schedule hpath presentations index epsilon
            (top other)).map stepState =
          backwardRegularStateKernel schedule hpath presentations epsilon (top other) :=
        singletonBackwardRegularState_map_explicit
          schedule hpath presentations one epsilon (top other)
      rw [← sourceMap, lintegral_map hQ stepMeasurable]
      have pairLaw := lintegral_actualReverseLiveKernel_pair
        schedule hpath presentations index epsilon (top other) (hQ.comp stepMeasurable)
      simp only [kind] at pairLaw
      change (∫⁻ step, Q (stepState step)
          ∂actualReverseLiveKernel schedule hpath presentations index epsilon (top other)) =
        ∫⁻ output, Q (stepState (output.1,
          Function.update (Function.update (top other)
            owners.1 output.2.1) owners.2 output.2.2))
          ∂backward (actualTopOutputPair schedule presentations index (top other)) at pairLaw
      simpa only [stepState, topPair other, decode] using pairLaw

end

end Boltzmann.Molecule.ActualOneFixedTopSlotOneSource
