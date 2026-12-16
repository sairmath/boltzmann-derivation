module

public import Boltzmann.HardSphere.Section5StructuralSpliceState
public import Boltzmann.Molecule.Section5ActualLifespanShears

/-!
# True physical interface matching identifies compression-end phases

The original final and initial readers convert matching adjacent physical
states to equality of absolute virtual phases. Every actual maximal empty
run is then crossed one original interface at a time. Its interior empty
occurrences have the same literal top and bottom edge, so the equality
reaches the actual lower-top and upper-bottom compression endpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5CompressionPhases
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Section15StructuralSequence parameters ell H)

private theorem compression_eq_of_interfaces {V : Type*}
    (phases : Equation588TaggedEdge sequence → V)
    (interfaces : ∀ interface : Equation588InterfaceOccurrence sequence,
      phases ⟨interface.1.1,
        ((sequence.pieces interface.1.1).1.wellFormed.lineEndWellFormed.topEndOf interface.2.1).1⟩ =
      phases ⟨equation588AdjacentInterfaceNext interface.1,
        ((sequence.pieces (equation588AdjacentInterfaceNext interface.1)).1.wellFormed.lineEndWellFormed.bottomEndOf
          (sequence.interfaceLineEquiv interface.1.1 (equation588AdjacentInterfaceNext interface.1)
            (equation588AdjacentInterface_succ_next interface.1) interface.2).1).1⟩)
    (bond : Equation588GlobalCompressionBond sequence) :
    phases (equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop) =
      phases (equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom) := by
  let run := equation588GlobalCompressionBondRun bond
  have go (n : ℕ) : ∀ current : Equation588PushoutLineOccurrence sequence bond.1,
      current.1.1.1 = n → run.lower.1.1.1 < n → n ≤ run.upper.1.1.1 →
      phases (equation588PushoutLineOccurrenceTopEdge run.lower) =
        phases (equation588PushoutLineOccurrenceBottomEdge current) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro current index after before
      have lowerPositive := (Finset.mem_Icc.mp run.lower.1.1.2).1
      have upperBound := (Finset.mem_Icc.mp run.upper.1.1.2).2
      let cutPiece : PositiveCumulantLayerIndex ell.1 :=
        ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let cut : Equation588AdjacentInterfaceIndex ell := ⟨cutPiece, by dsimp [cutPiece]; omega⟩
      obtain ⟨crossing, crossingIndex⟩ :=
        equation588MaximalEmptyRunCompression_exists_interface_at_cut run cut
          (by dsimp [cut, cutPiece]; omega)
          (by dsimp [cut, cutPiece, equation588AdjacentInterfaceNext]; omega)
      let left : Equation588PushoutLineOccurrence sequence bond.1 :=
        ⟨⟨crossing.1.1.1, crossing.1.2.1⟩, crossing.2⟩
      let right : Equation588PushoutLineOccurrence sequence bond.1 :=
        ⟨⟨equation588AdjacentInterfaceNext crossing.1.1,
          (sequence.interfaceLineEquiv crossing.1.1.1 (equation588AdjacentInterfaceNext crossing.1.1)
            (equation588AdjacentInterface_succ_next crossing.1.1) crossing.1.2).1⟩,
         (equation588PushoutLineMk_interface_eq sequence crossing.1.1.1
           (equation588AdjacentInterfaceNext crossing.1.1)
           (equation588AdjacentInterface_succ_next crossing.1.1) crossing.1.2).symm.trans crossing.2⟩
      have leftIndex : left.1.1.1 = n - 1 := by
        change crossing.1.1.1.1 = n - 1
        rw [crossingIndex]
      have rightIndex : right.1.1.1 = n := by
        change crossing.1.1.1.1 + 1 = n
        have lowerIndex := leftIndex
        change crossing.1.1.1.1 = n - 1 at lowerIndex
        omega
      have rightEq : right = current :=
        equation588PushoutLineOccurrencePiece_injective (Subtype.ext (rightIndex.trans index.symm))
      have step : phases (equation588PushoutLineOccurrenceTopEdge left) =
          phases (equation588PushoutLineOccurrenceBottomEdge right) := interfaces crossing.1
      rw [rightEq] at step
      apply Eq.trans _ step
      by_cases first : left.1.1.1 = run.lower.1.1.1
      · have same : left = run.lower :=
          equation588PushoutLineOccurrencePiece_injective (Subtype.ext first)
        rw [same]
      · have earlier : run.lower.1.1.1 < left.1.1.1 := by omega
        have inside : left.1.1.1 < run.upper.1.1.1 := by omega
        have inherited := ih (n - 1) (by omega) left leftIndex (by omega) (by omega)
        have empty := run.interior_empty left earlier inside
        exact inherited.trans (congrArg phases
          (equation588PushoutLineOccurrence_topEdge_eq_bottomEdge_of_empty left empty)).symm
  exact go run.upper.1.1.1 run.upper rfl run.lower_lt_upper le_rfl

private theorem adjacent_absolute_phases
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (trajectories : ∀ piece, RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
    (reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
      (trajectories piece) tau.1)
    (domains : ∀ piece, (reductions piece).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau)
    (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
    (line : RootLine (sequence.pieces current).1.data.layers)
    (matching : trajectories next 0
        ((reductions next).lineParticleEquiv (sequence.interfaceLineEquiv current next adjacent line).1) =
      trajectories current tau.1 ((reductions current).lineParticleEquiv line.1)) :
    (reductions current).absoluteClockEdgePhase
        ((sequence.pieces current).1.wellFormed.lineEndWellFormed.topEndOf line.1).1 =
      (reductions next).absoluteClockEdgePhase
        ((sequence.pieces next).1.wellFormed.lineEndWellFormed.bottomEndOf
          (sequence.interfaceLineEquiv current next adjacent line).1).1 := by
  have horizon : associatedTransportTime (sequence.pieces current).1.data tau.1 = tau.1 := by
    simp only [associatedTransportTime, associatedLayerCount, (sequence.piece_singleLayer current).1,
      (sequence.piece_singleLayer current).2, Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  have clock : (associatedTransportTime (sequence.pieces current).1.data tau.1 : ℝ) +
      (reductions current).realClockOrigin = (reductions next).realClockOrigin := by
    rw [horizon]
    unfold AssociatedTopologicalReduction.realClockOrigin
    rw [(sequence.piece_singleLayer current).1, (sequence.piece_singleLayer next).1, ← adjacent]
    push_cast
    ring
  have finalRead := (reductions current).finalPhase_eq_freeTransport_absoluteTop_of_mem_realAssociatedTimeDomain
    (domains current) line.1
  have initialRead := (reductions next).absoluteClockEdgePhase_bottomEndOf_eq_initial
    (sequence.interfaceLineEquiv current next adjacent line).1
  change (reductions next).absoluteClockEdgePhase _ = Kinetic.freeTransport (-(reductions next).realClockOrigin)
    (trajectories next 0 ((reductions next).lineParticleEquiv _)) at initialRead
  rw [matching] at initialRead
  rw [clock, horizon] at finalRead
  rw [finalRead, ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero] at initialRead
  exact initialRead.symm

/-- Actual adjacent physical endpoint matching forces the original absolute
phases at both real endpoints of every compression bond to agree. Empty
runs of any length are traversed through their genuine original interfaces;
no compression-end phase equality is supplied as a premise. -/
theorem actualPieceReductions_compressionEndPhases
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (trajectories : ∀ piece, RawTrajectory d (sequence.pieces piece).1.data.incidence.lineCount)
    (reductions : ∀ piece, AssociatedTopologicalReduction (sequence.pieces piece).1.data epsilon
      (trajectories piece) tau.1)
    (domains : ∀ piece, (reductions piece).absoluteClockAtomTimes ∈
      definition73RealAssociatedTimeDomain (sequence.pieces piece).1.data.layers tau)
    (matching : ∀ (current next : PositiveCumulantLayerIndex ell.1) (adjacent : current.1 + 1 = next.1)
      (line : RootLine (sequence.pieces current).1.data.layers),
      trajectories next 0 ((reductions next).lineParticleEquiv
        (sequence.interfaceLineEquiv current next adjacent line).1) =
      trajectories current tau.1 ((reductions current).lineParticleEquiv line.1)) :
    ∀ bond : Equation588GlobalCompressionBond sequence,
      let first := equation588GlobalCompressionBoundaryEdgeByRole bond .leftTop
      let second := equation588GlobalCompressionBoundaryEdgeByRole bond .rightBottom
      (reductions first.1).absoluteClockEdgePhase first.2 =
        (reductions second.1).absoluteClockEdgePhase second.2 := by
  let phases : Equation588TaggedEdge sequence → PhasePoint d :=
    fun edge => (reductions edge.1).absoluteClockEdgePhase edge.2
  apply compression_eq_of_interfaces sequence phases
  intro interface
  exact adjacent_absolute_phases sequence trajectories reductions domains interface.1.1
    (equation588AdjacentInterfaceNext interface.1) (equation588AdjacentInterface_succ_next interface.1)
    interface.2 (matching _ _ _ _)

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5CompressionPhases
