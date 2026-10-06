module

public import Boltzmann.Molecule.Definition814GeneralCutOutputScheduleAlignment
public import Boltzmann.Molecule.Definition83GeneralCutParent
public import Mathlib.Order.Hom.Set

/-!
# Original-rank schedules on the actual terminal singleton cut

Locked paper: Definition 7.3, Definition 8.3, Definition 8.12 and
Proposition 8.14, printed pages 64--75. Cutting retains atom identities and
their clocks. The actual general-cut parent construction reflects every
new parent path to a genuine original path, so the SAME original atom
enumeration is already a lawful schedule for the whole cut.

The existing output-schedule construction then restricts those original
ranks to the actual complete-component outputs. For a singleton terminal
selection, the free atom carrier is a singleton, and the fixed atom carrier
is explicitly equivalent to the original strict prefix Fin last.val.
The constructed fixed schedule reads exactly the original prefix indices,
not an unrelated permutation or an assumed schedule compatibility.

No all-C or fullness premise is needed for these atom-carrier results.
They supply only a finite schedule dependency for the planned all-C native
cut comparison. Original/cut line and fixed-top boundary classification,
backward-kernel restriction, native volume and measure equality remain
separate. No port, physical time, phase or source measure is changed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalCutSchedule

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutOutputScheduleAlignment
open RawIncidence.OvSegment.GeneralCutParent

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)

/-- The SAME original enumeration is lawful on the actual whole cut:
new parent paths are reflected to genuine original ancestor paths. -/
def originalRankWholeCutSchedule (selection : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization) :
    (generalCutData data wellFormed selection).incidence.Definition73AtomLinearization where
  atomAt := schedule.atomAt
  index_lt_of_precedes := by
    intro child parent precedes
    exact schedule.indexOf_lt_of_precedes
      (generalCutRaw_transGen_parent_original wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection parent child precedes)

theorem wholeCut_atomCount (selection : Finset data.incidence.Atom) :
    (generalCutData data wellFormed selection).incidence.atomCount =
      data.incidence.atomCount := rfl

theorem originalRankWholeCutSchedule_atomAt (selection : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization) :
    (originalRankWholeCutSchedule data wellFormed selection schedule).atomAt =
      schedule.atomAt := rfl

theorem originalRankWholeCutSchedule_indexOf (selection : Finset data.incidence.Atom)
    (schedule : data.incidence.Definition73AtomLinearization) (atom : data.incidence.Atom) :
    (originalRankWholeCutSchedule data wellFormed selection schedule).indexOf atom =
      schedule.indexOf atom := rfl

variable (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

/-- Literal output restrictions of the original-rank whole-cut schedule,
using the existing lawful finite-rank construction on the actual outputs. -/
def terminalOutputSchedule (side : Bool) :
    (generalCutOutputData data wellFormed {schedule.atomAt last} side).incidence.Definition73AtomLinearization :=
  generalCutOutputSchedule data wellFormed {schedule.atomAt last} side
    (originalRankWholeCutSchedule data wellFormed {schedule.atomAt last} schedule)

/-- Every atom of the actual free output is the one selected original atom.
This is literal decoder equality, not a statement about cardinality only. -/
theorem terminalFree_originalAtom
    (atom : (generalCutOutputData data wellFormed {schedule.atomAt last} true).incidence.Atom) :
    (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} true atom).val =
      schedule.atomAt last := by
  have member := of_decide_eq_true
    (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} true atom).property
  exact Finset.mem_singleton.mp member

theorem terminalFree_atomCount :
    (generalCutOutputData data wellFormed {schedule.atomAt last} true).incidence.atomCount = 1 := by
  have cardinal : Fintype.card
      (generalCutOutputData data wellFormed {schedule.atomAt last} true).incidence.Atom = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    let chosen := (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} true).symm
      ⟨schedule.atomAt last, by simp⟩
    refine ⟨chosen, ?_⟩
    intro atom
    apply (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} true).injective
    apply Subtype.ext
    exact (terminalFree_originalAtom data wellFormed schedule last atom).trans
      (terminalFree_originalAtom data wellFormed schedule last chosen).symm
  simpa only [Identity.card] using cardinal

/-- The sole actual free-output schedule slot retains the original last atom. -/
theorem terminalFreeSchedule_originalAtom
    (position : Fin
      (generalCutOutputData data wellFormed {schedule.atomAt last} true).incidence.atomCount) :
    (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} true
      ((terminalOutputSchedule data wellFormed schedule last true).atomAt position)).val =
        schedule.atomAt last :=
  terminalFree_originalAtom data wellFormed schedule last _

/-- Every complementary atom is strictly before the original last index.
This derives the prefix bound from actual output membership and terminality. -/
theorem terminalFixed_originalRank_lt
    (hlast : last.val + 1 = data.incidence.atomCount)
    (atom : (generalCutOutputData data wellFormed {schedule.atomAt last} false).incidence.Atom) :
    (schedule.indexOf
      (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false atom).val).val <
        last.val := by
  let original := (generalCutOutputAtomEquiv
    data wellFormed {schedule.atomAt last} false atom).val
  have absent : original ≠ schedule.atomAt last := by
    exact fun same => of_decide_eq_false
      (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false atom).property
        (Finset.mem_singleton.mpr same)
  have notLast : (schedule.indexOf original).val ≠ last.val := by
    intro same
    apply absent
    calc
      original = schedule.atomAt (schedule.indexOf original) :=
        (schedule.atomAt_indexOf original).symm
      _ = schedule.atomAt last := congrArg schedule.atomAt (Fin.ext same)
  have bound := (schedule.indexOf original).isLt
  change (schedule.indexOf original).val < last.val
  omega

/-- Explicit fixed-output atom/original-prefix equivalence. The inverse
uses the original schedule at the SAME numerical index and the actual
component atom decoder, including the empty prefix case. -/
def terminalFixedIndexEquiv (hlast : last.val + 1 = data.incidence.atomCount) :
    (generalCutOutputData data wellFormed {schedule.atomAt last} false).incidence.Atom ≃
      Fin last.val where
  toFun atom := ⟨(schedule.indexOf
    (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false atom).val).val,
      terminalFixed_originalRank_lt data wellFormed schedule last hlast atom⟩
  invFun position :=
    (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false).symm
      ⟨schedule.atomAt ⟨position.val, Nat.lt_trans position.isLt last.isLt⟩, by
        apply decide_eq_false
        intro selected
        have same := schedule.atomAt.injective (Finset.mem_singleton.mp selected)
        have values := congrArg Fin.val same
        change position.val = last.val at values
        have bound := position.isLt
        omega⟩
  left_inv atom := by
    apply (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    exact schedule.atomAt_indexOf _
  right_inv position := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, schedule.indexOf_atomAt]

theorem terminalFixedIndexEquiv_val
    (hlast : last.val + 1 = data.incidence.atomCount)
    (atom : (generalCutOutputData data wellFormed {schedule.atomAt last} false).incidence.Atom) :
    (terminalFixedIndexEquiv data wellFormed schedule last hlast atom).val =
      (schedule.indexOf
        (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false atom).val).val := rfl

theorem terminalFixedIndexEquiv_symm_originalAtom
    (hlast : last.val + 1 = data.incidence.atomCount) (position : Fin last.val) :
    (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false
      ((terminalFixedIndexEquiv data wellFormed schedule last hlast).symm position)).val =
        schedule.atomAt ⟨position.val, Nat.lt_trans position.isLt last.isLt⟩ := by
  exact congrArg Subtype.val
    ((generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false).apply_symm_apply _)

/-- The fixed output has exactly the original strict-prefix atom count. -/
theorem terminalFixed_atomCount (hlast : last.val + 1 = data.incidence.atomCount) :
    (generalCutOutputData data wellFormed {schedule.atomAt last} false).incidence.atomCount =
      last.val := by
  simpa only [Identity.card, Fintype.card_fin] using
    Fintype.card_congr (terminalFixedIndexEquiv data wellFormed schedule last hlast)

/-- The EXISTING restricted schedule has precisely the original numerical
prefix ranks. Strictly increasing finite enumeration forces this equality;
no equality of two arbitrary schedules is assumed. -/
theorem terminalFixedSchedule_originalIndex
    (hlast : last.val + 1 = data.incidence.atomCount)
    (position : Fin
      (generalCutOutputData data wellFormed {schedule.atomAt last} false).incidence.atomCount) :
    (schedule.indexOf
      (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false
        ((terminalOutputSchedule data wellFormed schedule last false).atomAt position)).val).val =
          position.val := by
  let enumerated := (terminalOutputSchedule data wellFormed schedule last false).atomAt.trans
    (terminalFixedIndexEquiv data wellFormed schedule last hlast)
  have increasing : StrictMono enumerated := by
    intro first second before
    have ordered := generalCutOutputSchedule_rank_strictMono
      data wellFormed {schedule.atomAt last} false
      (originalRankWholeCutSchedule data wellFormed {schedule.atomAt last} schedule) before
    change ((schedule.indexOf
      (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false
        ((terminalOutputSchedule data wellFormed schedule last false).atomAt first)).val).val : ℝ) <
      ((schedule.indexOf
        (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false
          ((terminalOutputSchedule data wellFormed schedule last false).atomAt second)).val).val : ℝ)
      at ordered
    change (schedule.indexOf
      (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false
        ((terminalOutputSchedule data wellFormed schedule last false).atomAt first)).val).val <
      (schedule.indexOf
        (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false
          ((terminalOutputSchedule data wellFormed schedule last false).atomAt second)).val).val
    exact_mod_cast ordered
  let ordered : Fin
      (generalCutOutputData data wellFormed {schedule.atomAt last} false).incidence.atomCount ≃o
        Fin last.val :=
    { toEquiv := enumerated
      map_rel_iff' := increasing.le_iff_le }
  have same : ordered = Fin.castOrderIso
      (terminalFixed_atomCount data wellFormed schedule last hlast) := Subsingleton.elim _ _
  exact congrArg (fun equiv => (equiv position).val) same

/-- Exact original-atom readback at every actual fixed-output schedule
position, suitable for a later recursion comparison at the same index. -/
theorem terminalFixedSchedule_originalAtom
    (hlast : last.val + 1 = data.incidence.atomCount)
    (position : Fin
      (generalCutOutputData data wellFormed {schedule.atomAt last} false).incidence.atomCount) :
    (generalCutOutputAtomEquiv data wellFormed {schedule.atomAt last} false
      ((terminalOutputSchedule data wellFormed schedule last false).atomAt position)).val =
        schedule.atomAt ⟨position.val, by
          have size := terminalFixed_atomCount data wellFormed schedule last hlast
          have bound := position.isLt
          omega⟩ := by
  apply schedule.indexOf_injective
  apply Fin.ext
  rw [schedule.indexOf_atomAt]
  exact terminalFixedSchedule_originalIndex data wellFormed schedule last hlast position

end

end Boltzmann.Molecule.TerminalCutSchedule
