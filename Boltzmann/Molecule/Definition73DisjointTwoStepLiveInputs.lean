module

public import Boltzmann.Molecule.Definition73GrowingLivePhaseReader
public import Boltzmann.Molecule.Definition73TiedAtomIncomingLines

/-!
# Actual next input after an update on disjoint original lines

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and
7.3, with Remark 7.4(1), printed pages 26--27 and 64--65. The
two adjacent indices are actual indices of the original atom schedule.
Their line sets are the actual owners of their ordered bottom ports.
The first full output, INCLUDING its time, is appended to the genuine
growing history; only its two phase coordinates change the live reader.

If the second owner's pair is disjoint from the first owner's pair, its
actual causal input after that arbitrary append is exactly the pair read
from the live configuration BEFORE the first update. The proof uses the
actual frontier/input and append identities, not a supplied alignment.
The count equality only transports the identical complete history carrier.

The tied-time specialization derives this disjointness from strict Parent
order. It does not require those auxiliary times to equal arbitrary
stored output times. No regularity, contact, time injectivity, independent
input law, product-measure factorization, nullity or normalization is
asserted. All original lines, bottom phases and earlier time slots remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The actual second input after an arbitrary complete first output reads
the same two original live coordinates as BEFORE the first update. -/
theorem definition73CausalHistoryIncomingPhasePair_append_of_disjoint
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Fin M.atomCount) (adjacent : first.val + 1 = second.val)
    (disjoint : Disjoint
      ({M.lineOfEdge (M.portEdge (presentations (schedule.atomAt first)).bottomFirst),
        M.lineOfEdge (M.portEdge (presentations (schedule.atomAt first)).bottomSecond)} :
        Finset M.Line)
      ({M.lineOfEdge (M.portEdge (presentations (schedule.atomAt second)).bottomFirst),
        M.lineOfEdge (M.portEdge (presentations (schedule.atomAt second)).bottomSecond)} :
        Finset M.Line))
    (earlierData : Definition73GrowingHistoryPrefix d M first.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    let secondPresentation := presentations (schedule.atomAt second)
    let live := schedule.definition73GrowingLivePhaseReader hpath presentations first.val
      (Nat.le_of_lt first.isLt) earlierData
    schedule.definition73CausalHistoryIncomingPhasePair hpath presentations second
        (definition73GrowingHistoryPhaseProjection second.val
          (Eq.mp (congrArg (Definition73GrowingHistoryPrefix d M) adjacent)
            (definition73GrowingHistoryAppend first.val (earlierData, output)))) =
      (live (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)),
        live (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond))) := by
  rcases second with ⟨secondValue, secondBound⟩
  dsimp only [Fin.val] at adjacent
  subst secondValue
  dsimp only
  let firstPresentation := presentations (schedule.atomAt first)
  let secondPresentation := presentations (schedule.atomAt ⟨first.val + 1, secondBound⟩)
  change Disjoint
    ({M.lineOfEdge (M.portEdge firstPresentation.bottomFirst),
      M.lineOfEdge (M.portEdge firstPresentation.bottomSecond)} : Finset M.Line)
    ({M.lineOfEdge (M.portEdge secondPresentation.bottomFirst),
      M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)} : Finset M.Line) at disjoint
  have outside {line : M.Line}
      (member : line ∈ ({M.lineOfEdge (M.portEdge secondPresentation.bottomFirst),
        M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)} : Finset M.Line)) :
      line ≠ M.lineOfEdge (M.portEdge firstPresentation.bottomFirst) ∧
        line ≠ M.lineOfEdge (M.portEdge firstPresentation.bottomSecond) := by
    constructor
    · intro same
      exact (Finset.disjoint_left.mp disjoint) (a := line) (by simp [same]) member
    · intro same
      exact (Finset.disjoint_left.mp disjoint) (a := line) (by simp [same]) member
  have firstOutside := outside
    (line := M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)) (by simp)
  have secondOutside := outside
    (line := M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)) (by simp)
  rw [definition73CausalHistoryIncomingPhasePair_eq_growingLive]
  dsimp only
  change
    (schedule.definition73GrowingLivePhaseReader hpath presentations (first.val + 1)
        (Nat.succ_le_of_lt first.isLt) (definition73GrowingHistoryAppend first.val
          (earlierData, output)) (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)),
      schedule.definition73GrowingLivePhaseReader hpath presentations (first.val + 1)
        (Nat.succ_le_of_lt first.isLt) (definition73GrowingHistoryAppend first.val
          (earlierData, output)) (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond))) =
    (schedule.definition73GrowingLivePhaseReader hpath presentations first.val
        (Nat.le_of_lt first.isLt) earlierData
          (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)),
      schedule.definition73GrowingLivePhaseReader hpath presentations first.val
        (Nat.le_of_lt first.isLt) earlierData
          (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond)))
  rw [definition73GrowingLivePhaseReader_append]
  apply Prod.ext
  · exact (Function.update_of_ne firstOutside.2 _ _).trans
      (Function.update_of_ne firstOutside.1 _ _)
  · exact (Function.update_of_ne secondOutside.2 _ _).trans
      (Function.update_of_ne secondOutside.1 _ _)

/-- Distinct adjacent equal-time atoms have disjoint original owners by
the actual strict Parent order, so the arbitrary append cannot alter the
second actual input. No equality with the stored output time is required. -/
theorem definition73CausalHistoryIncomingPhasePair_append_of_tied
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (times : Definition73RealAtomTimes M)
    (horder : ∀ parent child, M.Parent parent child → times child < times parent)
    (first second : Fin M.atomCount) (adjacent : first.val + 1 = second.val)
    (tied : times (schedule.atomAt first) = times (schedule.atomAt second))
    (earlierData : Definition73GrowingHistoryPrefix d M first.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    let secondPresentation := presentations (schedule.atomAt second)
    let live := schedule.definition73GrowingLivePhaseReader hpath presentations first.val
      (Nat.le_of_lt first.isLt) earlierData
    schedule.definition73CausalHistoryIncomingPhasePair hpath presentations second
        (definition73GrowingHistoryPhaseProjection second.val
          (Eq.mp (congrArg (Definition73GrowingHistoryPrefix d M) adjacent)
            (definition73GrowingHistoryAppend first.val (earlierData, output)))) =
      (live (M.lineOfEdge (M.portEdge secondPresentation.bottomFirst)),
        live (M.lineOfEdge (M.portEdge secondPresentation.bottomSecond))) := by
  have different : schedule.atomAt first ≠ schedule.atomAt second := by
    intro equal
    have sameIndex := congrArg Fin.val (schedule.atomAt.injective equal)
    omega
  exact schedule.definition73CausalHistoryIncomingPhasePair_append_of_disjoint
    hpath presentations first second adjacent
    (hpath.definition73TiedAtomIncomingLines_disjoint times horder different tied
      (presentations (schedule.atomAt first)) (presentations (schedule.atomAt second)))
    earlierData output

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
