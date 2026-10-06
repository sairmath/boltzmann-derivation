module

public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Boltzmann.Molecule.Definition814TerminalFreeBackwardKernel
public import Boltzmann.Molecule.Definition93ActualReverseLivePairIntegral

/-!
# The actual one-fixed-top singleton source in its native free top phase


Locked arXiv:2408.07818v3, Proposition 9.1(2), equation (9.5), and
Proposition 9.2(1), printed pages 75--78. The paper's fixed-edge symmetry
requires treating an original fixed TOP edge as well as a bottom edge.
Here the literal two-top shape and sole fixed top-first edge identify the
existing complementary top-line carrier with exactly the other top phase.
Its native volume has coefficient one; no fixed flag or edge is retagged.

The existing singleton backward recursion and complete terminal raw chart
give the SAME measurable original all-edge/time test at EACH supplied
fixed-top tuple. The local law is kind-dependent: C uses the already proved
reverseContactKernel, including its original signed clock; O uses its
ordinary overlap kernel without time or velocity reversal. No source-law,
contact, positivity, dimension, integrability or measure-finiteness premise
is added. The literal shape excludes empty spectator top ends rather than
silently deleting them. Angular normalization, estimates, physical fixed
fibers and a full Proposition 9.2 conclusion are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open TerminalFreeBackwardKernel ActualReverseLivePairIntegral CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Native second-top volume followed by the actual C reverse or O overlap
law, with the original complete state and signed time decoded explicitly.
The fixed tuple is arbitrary, not chosen outside a parameter-null set. -/
theorem lintegral_retainedFixedTopKernel_eq_local
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (epsilon : ℝ) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let first : FixedTopEdge M :=
      ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    let owners := actualBottomOwnerPair schedule presentations index
    let top := fun second : PhasePoint d =>
      (topSplit hpath).symm
        (fixed, fun _ : ComplementTopLine hpath => second)
    let backward : Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      match M.atomKind (schedule.atomAt index) with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    let decode := fun (second : PhasePoint d)
        (output : ℝ × (PhasePoint d × PhasePoint d)) =>
      terminalRawChart schedule hpath presentations index one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hpath
            (Function.update (Function.update (top second)
              owners.1 output.2.1) owners.2 output.2.2),
            ((fixed first, second), output.1)))
    (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ second : PhasePoint d, ∫⁻ output, Q (decode second output)
        ∂backward (fixed first, second) ∂volume := by
  classical
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  have topShape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = presentation.topEdgeAtSlot 0 ∨ edge = presentation.topEdgeAtSlot 1 :=
    top_shape
  have fixedShape : ∀ edge : M.Edge,
      edge ∈ M.fixedEndEdges ↔ edge = presentation.topEdgeAtSlot 0 := fixed_shape
  let first : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 0, (topShape _).mpr (Or.inl rfl)⟩,
      (fixedShape _).mpr rfl⟩
  let secondEdge : M.TopEnd :=
    ⟨presentation.topEdgeAtSlot 1, (topShape _).mpr (Or.inr rfl)⟩
  have secondNotFixed : presentation.topEdgeAtSlot 1 ∉ M.fixedEndEdges := by
    intro member
    have slots : (1 : Fin 2) = 0 :=
      presentation.topEdgeAtSlot_injective hpath ((fixedShape _).mp member)
    norm_num at slots
  let secondLine : ComplementTopLine hpath :=
    ⟨M.lineOfEdge secondEdge.1, by
      rw [hpath.lineEnds.topEndOf_lineOfEdge secondEdge]
      exact secondNotFixed⟩
  letI : Unique (ComplementTopLine hpath) :=
    { default := secondLine
      uniq := fun line => by
        rcases (topShape _).mp (hpath.lineEnds.topEndOf line.1).2 with
          firstCase | secondCase
        · exact False.elim (line.2 ((fixedShape _).mpr firstCase))
        · apply Subtype.ext
          exact (hpath.lineEnds.lineOfEdge_topEndOf line.1).symm.trans
            (congrArg M.lineOfEdge secondCase) }
  let owners := actualBottomOwnerPair schedule presentations index
  let top := fun second : PhasePoint d =>
    (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => second)
  let backward : Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    match M.atomKind (schedule.atomAt index) with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  let decode := fun (second : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2),
          ((fixed first, second), output.1)))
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
  have topPair (second : PhasePoint d) :
      actualTopOutputPair schedule presentations index (top second) =
        (fixed first, second) := by
    have splitRead := (topSplit (d := d) hpath).apply_symm_apply
      (fixed, fun _ : ComplementTopLine hpath => second)
    rw [topSplit_apply] at splitRead
    have firstRead := congrArg
      (fun pair : FixedTopPhase d M × ComplementTopPhase d hpath => pair.1 first)
      splitRead
    have secondRead := congrArg
      (fun pair : FixedTopPhase d M × ComplementTopPhase d hpath => pair.2 secondLine)
      splitRead
    change top second (M.lineOfEdge (presentation.topEdgeAtSlot 0)) = fixed first
      at firstRead
    change top second (M.lineOfEdge (presentation.topEdgeAtSlot 1)) = second
      at secondRead
    change (top second owners.1, top second owners.2) = (fixed first, second)
    rw [ownerFirst, ownerSecond]
    exact Prod.ext firstRead secondRead
  have uniqueVolume : MeasurePreserving
      (MeasurableEquiv.funUnique (ComplementTopLine hpath) (PhasePoint d))
      (volume : Measure (ComplementTopPhase d hpath))
      (volume : Measure (PhasePoint d)) :=
    volume_preserving_piUnique (fun _ : ComplementTopLine hpath => PhasePoint d)
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
    ∫⁻ second : PhasePoint d, ∫⁻ output, Q (decode second output)
      ∂backward (fixed first, second) ∂volume
  calc
    _ = ∫⁻ other, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hpath presentations epsilon
          ((topSplit hpath).symm (fixed, other))
        ∂(volume : Measure (ComplementTopPhase d hpath)) :=
      lintegral_retainedFixedTopKernel schedule hpath presentations epsilon fixed hQ
    _ = ∫⁻ second : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hpath presentations epsilon (top second)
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
      intro second
      let stepState := fun step : ℝ × Definition73LinePhaseConfiguration d M =>
        terminalRawChart schedule hpath presentations index one.symm
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hpath step.2,
              (actualTopOutputPair schedule presentations index (top second), step.1)))
      have stepMeasurable : Measurable stepState :=
        (terminalRawChart schedule hpath presentations index one.symm).measurable.comp
          ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
            (((measurable_backwardZeroHistory (d := d) hpath).comp measurable_snd).prodMk
              (measurable_const.prodMk measurable_fst)))
      have sourceMap :
          (actualReverseLiveKernel schedule hpath presentations index epsilon
            (top second)).map stepState =
          backwardRegularStateKernel schedule hpath presentations epsilon (top second) :=
        singletonBackwardRegularState_map_explicit
          schedule hpath presentations one epsilon (top second)
      rw [← sourceMap, lintegral_map hQ stepMeasurable]
      have pairLaw := lintegral_actualReverseLiveKernel_pair
        schedule hpath presentations index epsilon (top second) (hQ.comp stepMeasurable)
      change (∫⁻ step, Q (stepState step)
          ∂actualReverseLiveKernel schedule hpath presentations index epsilon (top second)) =
        ∫⁻ output, Q (stepState (output.1,
          Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2))
          ∂backward (actualTopOutputPair schedule presentations index (top second)) at pairLaw
      simpa only [stepState, topPair second, decode] using pairLaw

end

end Boltzmann.Molecule.ActualOneFixedTopSource
