module

public import Boltzmann.HardSphere.ClosedHistoryChronologicalWordAgreement
public import Boltzmann.HardSphere.CanonicalPhysicalCollisionWord

/-!
# Literal strict chronological words of equal incoming histories

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, including Footnote 6, printed pages 27--30.
The existing finite actual time enumeration and canonical physical
collision word are unchanged. Equal closed histories give equal complete
lists of strict event times and unordered physical pairs, in their
original chronological order and with repeated pairs retained.

The only index transport is the equality of actual strict event counts
already derived from history locality. We do not identify the arbitrary
orientations of chosen ordered collision witnesses. The physical-word
statement first uses its proved equality to the original ordered-pair
list, then forgets only each pair's orientation.

Regularity is explicit for each actual trajectory. Query-time events and
outgoing germs remain outside the strict words; no terminal exclusion,
governing certificate, source converse, oracle or measurable-code claim
is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.TrajectoryPrefixEquivalent

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N}
  {query : ℝ≥0}
variable (history : TrajectoryPrefixEquivalent query gamma delta)
variable (source : RegularTrajectoryOn epsilon gamma query)
  (target : RegularTrajectoryOn epsilon delta query)

include history

/-- The complete literal sorted lists of actual strict event times agree. -/
theorem strictPastCollisionTimeList_eq :
    List.ofFn source.strictPastCollisionTime =
      List.ofFn target.strictPastCollisionTime := by
  rw [List.ofFn_congr (history.strictPastCollisionCount_eq source target)]
  apply congrArg List.ofFn
  funext index
  have same := history.strictPastCollisionTime_eq source target
    (Fin.cast (history.strictPastCollisionCount_eq source target).symm index)
  simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using same

/-- Forgetting only each ordered witness's orientation, the EXISTING
canonical physical-pair lists are equal in their original order. -/
theorem strictPastCollisionUnorderedWord_eq :
    source.strictPastCollisionOrderedPairs.map (fun pair => Sym2.mk pair.1.1 pair.1.2) =
      target.strictPastCollisionOrderedPairs.map (fun pair => Sym2.mk pair.1.1 pair.1.2) := by
  unfold RegularTrajectoryOn.strictPastCollisionOrderedPairs
  rw [List.map_ofFn, List.map_ofFn,
    List.ofFn_congr (history.strictPastCollisionCount_eq source target)]
  apply congrArg List.ofFn
  funext index
  have same := history.strictPastCollisionOrderedPair_sym2_eq source target
    (Fin.cast (history.strictPastCollisionCount_eq source target).symm index)
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using same

end

end Boltzmann.HardSphere.TrajectoryPrefixEquivalent

namespace Boltzmann.HardSphere.TrajectoryPrefixEquivalent

open Boltzmann.Molecule
open scoped NNReal

/-- The SAME existing canonical line words, mapped to original physical
labels and forgetting only orientation, give equal chronological lists. -/
theorem strictPastCanonicalCollisionPhysicalUnorderedWord_eq
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {gamma delta : RawTrajectory d M.lineCount} {query : ℝ≥0}
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query)
    (labels : NormalizedLineLabeling M) :
    (source.strictPastCanonicalCollisionPhysicalWord labels).map
        (fun pair => Sym2.mk pair.1.1 pair.1.2) =
      (target.strictPastCanonicalCollisionPhysicalWord labels).map
        (fun pair => Sym2.mk pair.1.1 pair.1.2) := by
  rw [source.strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs labels,
    target.strictPastCanonicalCollisionPhysicalWord_eq_orderedPairs labels]
  exact history.strictPastCollisionUnorderedWord_eq source target

end Boltzmann.HardSphere.TrajectoryPrefixEquivalent
