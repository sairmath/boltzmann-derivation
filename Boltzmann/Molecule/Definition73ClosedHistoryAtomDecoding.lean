module

public import Boltzmann.Molecule.Definition73ActualCollisionWordDecoder
public import Boltzmann.HardSphere.ClosedHistoryCanonicalPhysicalWord

/-!
# Original atom decoding is determined by the closed incoming history

Two regular whole-domain states of the SAME original C-molecule, with the
SAME physical labels and positive layer width, may have different branch
presentations and different future trajectories. Equality of their actual
closed incoming histories gives equality of their complete strict unordered
collision-pair lists. Forgetting orientation does not forget event order or
repeated pairs. Both lists feed the SAME causal decoder, so its proved actual
outputs are equal as lists of literal ORIGINAL atoms, not merely in count.

Only after this list equality do we derive equality of the original strict
time filters and the existing Definition 3.17 gates for every intrinsic
physical pair. No atom matching, candidate, reduction oracle, oracle
acceptance or equality of future trajectories is assumed.

The history premise is exactly `TrajectoryPrefixEquivalent`: equality on
the closed interval `[0,query]`. The decoded history is strictly before
query. Query-time collisions and outgoing germs are intentionally excluded;
no terminal noncollision or positive-query assumption is introduced. The
empty history at query zero remains included. This does not define a global
history oracle or prove the paper's semantic prefix acceptance condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {target : MoleculeData} {d : ℕ}
    (hWF : target.WellFormed) (hC : target.IsCMolecule)
    (firstLayer : target.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling target.incidence)
    (firstPresentations secondPresentations :
      target.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (firstState secondState : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (firstRegular : ∀ atom,
      firstState ∈ (firstPresentations atom).definition73RegularContactStateSet epsilon)
    (secondRegular : ∀ atom,
      secondState ∈ (secondPresentations atom).definition73RegularContactStateSet epsilon)
    (firstD : firstState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (secondD : secondState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau)
    (firstInjective : Function.Injective firstState.2)
    (secondInjective : Function.Injective secondState.2) (query : ℝ≥0)
    (history : TrajectoryPrefixEquivalent query
      (hWF.linePathWellFormed.definition73AssembledTrajectory labels firstState.1 firstState.2)
      (hWF.linePathWellFormed.definition73AssembledTrajectory labels secondState.1 secondState.2))

local notation "FirstRegular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels firstPresentations hepsilon
      firstState firstRegular (And.right firstD) firstInjective query
local notation "SecondRegular" =>
  RawIncidence.LinePathWellFormed.regularTrajectoryOn_definition73AssembledTrajectory_of_allRegular
    (MoleculeData.WellFormed.linePathWellFormed hWF) labels secondPresentations hepsilon
      secondState secondRegular (And.right secondD) secondInjective query
local notation "FirstAtomAt" =>
  (fun index : Fin (FirstRegular).strictPastCollisionCount =>
    Subtype.val (Subtype.val
      (RawIncidence.LinePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
        (MoleculeData.WellFormed.linePathWellFormed hWF) labels firstPresentations hepsilon
          firstState firstRegular (And.right firstD) firstInjective query index)))
local notation "SecondAtomAt" =>
  (fun index : Fin (SecondRegular).strictPastCollisionCount =>
    Subtype.val (Subtype.val
      (RawIncidence.LinePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
        (MoleculeData.WellFormed.linePathWellFormed hWF) labels secondPresentations hepsilon
          secondState secondRegular (And.right secondD) secondInjective query index)))
local notation "FirstPairAt" =>
  (fun index : Fin (FirstRegular).strictPastCollisionCount =>
    (Subtype.mk
      (CollisionOccurrenceOn.particlePair
        (Subtype.val (RegularTrajectoryOn.strictPastCollisionOccurrenceEquiv FirstRegular index)))
      (CollisionOccurrenceOn.particlePair_not_isDiag
        (Subtype.val (RegularTrajectoryOn.strictPastCollisionOccurrenceEquiv FirstRegular index))) :
      DistinctParticlePair target.incidence.lineCount))
local notation "SecondPairAt" =>
  (fun index : Fin (SecondRegular).strictPastCollisionCount =>
    (Subtype.mk
      (CollisionOccurrenceOn.particlePair
        (Subtype.val (RegularTrajectoryOn.strictPastCollisionOccurrenceEquiv SecondRegular index)))
      (CollisionOccurrenceOn.particlePair_not_isDiag
        (Subtype.val (RegularTrajectoryOn.strictPastCollisionOccurrenceEquiv SecondRegular index))) :
      DistinctParticlePair target.incidence.lineCount))

include history in
private theorem intrinsicPairLists_eq :
    List.ofFn FirstPairAt = List.ofFn SecondPairAt := by
  apply (List.map_injective_iff.mpr
    (show Function.Injective
      (fun pair : DistinctParticlePair target.incidence.lineCount => pair.1)
      from Subtype.val_injective))
  rw [definition73AssembledIntrinsicCollisionPairs_eq_orderedPairs hWF labels
      firstPresentations tau hepsilon firstState firstRegular firstD firstInjective query,
    definition73AssembledIntrinsicCollisionPairs_eq_orderedPairs hWF labels
      secondPresentations tau hepsilon secondState secondRegular secondD secondInjective query]
  simpa only [List.map_map, Function.comp_def, distinctParticlePair_val] using
    history.strictPastCollisionUnorderedWord_eq FirstRegular SecondRegular

include hC firstLayer hepsilon firstRegular secondRegular firstD secondD
  firstInjective secondInjective history

/-- The actual chronological lists of literal original atoms agree because
the SAME finite decoder receives equal complete intrinsic pair histories. -/
theorem definition73ChronologicalAtoms_eq_of_closedHistory :
    List.ofFn FirstAtomAt = List.ofFn SecondAtomAt := by
  have pairsEqual := intrinsicPairLists_eq hWF labels firstPresentations secondPresentations
    tau hepsilon firstState secondState firstRegular secondRegular firstD secondD
    firstInjective secondInjective query history
  have decoded := congrArg (definition317DecodeCollisionPairs target labels ∅) pairsEqual
  have firstDecoded := definition73DecodeActualCollisionPairs_eq_chronologicalAtoms hWF hC firstLayer
    labels firstPresentations tau hepsilon firstState firstRegular firstD firstInjective query
  have secondDecoded := definition73DecodeActualCollisionPairs_eq_chronologicalAtoms hWF hC firstLayer
    labels secondPresentations tau hepsilon secondState secondRegular secondD secondInjective query
  exact Option.some.inj (firstDecoded.symm.trans (decoded.trans secondDecoded))

/-- Equality of closed histories determines the original strict completed
atom set. This is read from the proved literal chronological list equality. -/
theorem definition73StrictAtomFilter_eq_of_closedHistory :
    Finset.univ.filter (fun atom : target.incidence.Atom => firstState.2 atom < (query : ℝ)) =
      Finset.univ.filter (fun atom : target.incidence.Atom => secondState.2 atom < (query : ℝ)) := by
  calc
    _ = (List.ofFn FirstAtomAt).toFinset :=
      (definition73AssembledChronologicalCollisionAtoms_toFinset hWF hC firstLayer
        labels firstPresentations tau hepsilon firstState firstRegular firstD firstInjective query).symm
    _ = (List.ofFn SecondAtomAt).toFinset := congrArg List.toFinset
      (definition73ChronologicalAtoms_eq_of_closedHistory hWF hC firstLayer labels
        firstPresentations secondPresentations tau hepsilon firstState secondState
        firstRegular secondRegular firstD secondD firstInjective secondInjective query history)
    _ = _ := definition73AssembledChronologicalCollisionAtoms_toFinset hWF hC firstLayer
      labels secondPresentations tau hepsilon secondState secondRegular secondD secondInjective query

/-- The EXISTING gate, on each actual strict completed set and any intrinsic
physical pair, depends only on the common closed incoming history in this
proved original-molecule state class. No new governing predicate is defined. -/
theorem definition73MoleculePrescribedGate_iff_of_closedHistory
    (pair : DistinctParticlePair target.incidence.lineCount) :
    MoleculePrescribedGate target labels
        (Finset.univ.filter (fun atom => firstState.2 atom < (query : ℝ))) pair ↔
      MoleculePrescribedGate target labels
        (Finset.univ.filter (fun atom => secondState.2 atom < (query : ℝ))) pair := by
  rw [definition73StrictAtomFilter_eq_of_closedHistory hWF hC firstLayer labels
    firstPresentations secondPresentations tau hepsilon firstState secondState
    firstRegular secondRegular firstD secondD firstInjective secondInjective query history]

end

end Boltzmann.Molecule.MoleculeData.WellFormed
