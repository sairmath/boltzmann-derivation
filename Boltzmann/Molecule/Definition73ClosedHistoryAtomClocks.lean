module

public import Boltzmann.Molecule.Definition73ClosedHistoryAtomDecoding

/-!
# The literal retained atom clocks are determined by the incoming history

For the SAME original C-molecule and physical labels, two regular whole-D
states may use independent branch presentations. The proved chronological
atom LIST equality identifies the same atom at each actual index, transported
only by the actual collision-count equality. The actual sorted TIME equality
then identifies the original real clock of every strict retained atom.

This is an eventwise coordinate consequence of equal CLOSED histories,
not an inference from equal cardinalities or finite sets. Query-time clocks
and future atoms are not identified. No future agreement, terminal exclusion,
fullness, dimension bound, oracle, candidate or supplied matching is assumed.
The original lowest-layer-one hypothesis derives nonnegative retained times.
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
include hC firstLayer hepsilon firstRegular secondRegular firstD secondD
  firstInjective secondInjective history

private theorem originalAtomAt_cast_eq
    (index : Fin (FirstRegular).strictPastCollisionCount) :
    (FirstAtomAt) index =
      (SecondAtomAt) (Fin.cast
        (history.strictPastCollisionCount_eq FirstRegular SecondRegular) index) := by
  have lists := definition73ChronologicalAtoms_eq_of_closedHistory hWF hC firstLayer
    labels firstPresentations secondPresentations tau hepsilon firstState secondState
    firstRegular secondRegular firstD secondD firstInjective secondInjective query history
  have reindexed :
      List.ofFn FirstAtomAt = List.ofFn
        (fun i : Fin (FirstRegular).strictPastCollisionCount =>
          (SecondAtomAt) (Fin.cast
            (history.strictPastCollisionCount_eq FirstRegular SecondRegular) i)) := by
    exact lists.trans (List.ofFn_congr
      (history.strictPastCollisionCount_eq FirstRegular SecondRegular).symm SecondAtomAt)
  exact congrFun (List.ofFn_injective reindexed) index

/-- Each literal ORIGINAL atom strictly before the observation time has
the SAME real clock in both states. The shared event index is derived from
the full chronological atom list, not selected by equal cardinalities. -/
theorem definition73RetainedAtomTime_eq_of_closedHistory
    (atom : target.incidence.Atom) (before : firstState.2 atom < (query : ℝ)) :
    firstState.2 atom = secondState.2 atom := by
  have nonnegative : 0 ≤ firstState.2 atom :=
    (mem_definition73NonnegativeTimeOrthant_iff.mp
      (definition73RealAssociatedTimeDomain_subset_nonnegativeOrthant target.layers tau
        (by simpa only [firstLayer] using (le_refl 1)) firstD)) atom
  obtain ⟨index, retainedReader⟩ :=
    (hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv
      labels firstPresentations hepsilon firstState firstRegular firstD.2
        firstInjective query).surjective ⟨⟨atom, hC atom⟩, nonnegative, before⟩
  have firstReader : (FirstAtomAt) index = atom :=
    congrArg (fun retained => retained.1.1) retainedReader
  have secondReader : (SecondAtomAt)
      (Fin.cast (history.strictPastCollisionCount_eq FirstRegular SecondRegular) index) = atom :=
    (originalAtomAt_cast_eq hWF hC firstLayer labels firstPresentations secondPresentations
      tau hepsilon firstState secondState firstRegular secondRegular firstD secondD
      firstInjective secondInjective query history index).symm.trans firstReader
  calc
    firstState.2 atom = ((FirstRegular).strictPastCollisionTime index : ℝ) := by
      simpa only [firstReader] using
        hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv_time
          labels firstPresentations hepsilon firstState firstRegular firstD.2
          firstInjective query index
    _ = ((SecondRegular).strictPastCollisionTime
        (Fin.cast (history.strictPastCollisionCount_eq FirstRegular SecondRegular) index) : ℝ) :=
      congrArg (fun time : ℝ≥0 => (time : ℝ))
        (history.strictPastCollisionTime_eq FirstRegular SecondRegular index)
    _ = secondState.2 atom := by
      simpa only [secondReader] using
        (hWF.linePathWellFormed.definition73AssembledChronologicalCollisionAtomEquiv_time
          labels secondPresentations hepsilon secondState secondRegular secondD.2
          secondInjective query
          (Fin.cast (history.strictPastCollisionCount_eq FirstRegular SecondRegular) index)).symm

end

end Boltzmann.Molecule.MoleculeData.WellFormed
