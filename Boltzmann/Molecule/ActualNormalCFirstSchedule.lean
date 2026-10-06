module

public import Boltzmann.Molecule.ActualNormalCSourceReadback

/-!
# Literal first-site tail coordinates for the actual normal-C free child

The free schedule, inherited ordered presentations and old-line embedding
are the existing actual co-singleton-cut constructions. When the omitted
original site is first, the filtered free word visits precisely original
indices i + 1. Its count, actual atom, kind and both ordered owner lines are
proved here; no cardinality-only schedule alignment is assumed.

These finite identities feed the existing start = 1 genuine suffix/source
consumer for the top-fixed C orientation of (9.65)--(9.66). No source law,
history reconstruction, angular identity or generic reversal framework is
claimed. Physical clocks and all actual empty components are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalCFirstSchedule

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule TerminalFixedLine
open ActualNormalCSourceReadback BackwardPrefixSuccessor

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

private theorem free_originalRank_pos
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) (atom : (Free).Atom) :
    0 < (schedule.indexOf (generalCutOutputAtomEquiv source wf S true atom).val).val := by
  let original := (generalCutOutputAtomEquiv source wf S true atom).val
  have absent : original ≠ site :=
    (Finset.mem_erase.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv source wf S true atom).property)).1
  have nonzero : (schedule.indexOf original).val ≠ 0 := by
    intro zero
    apply absent
    exact schedule.indexOf_injective (Fin.ext (zero.trans first.symm))
  change 0 < (schedule.indexOf original).val
  omega

/-- Actual free atoms are the original indices strictly after the omitted
first atom. The inverse uses the original schedule at position i + 1. -/
def tailIndexEquiv (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) :
    (Free).Atom ≃ Fin ((M).atomCount - 1) where
  toFun atom :=
    ⟨(schedule.indexOf (generalCutOutputAtomEquiv source wf S true atom).val).val - 1, by
      have positive := free_originalRank_pos source wf site schedule first atom
      have bounded :=
        (schedule.indexOf (generalCutOutputAtomEquiv source wf S true atom).val).isLt
      omega⟩
  invFun position := (generalCutOutputAtomEquiv source wf S true).symm
    ⟨schedule.atomAt ⟨position.val + 1, by have bounded := position.isLt; omega⟩, by
      apply decide_eq_true
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      intro same
      have indices := congrArg schedule.indexOf same
      rw [schedule.indexOf_atomAt] at indices
      have values := congrArg Fin.val indices
      change position.val + 1 = (schedule.indexOf site).val at values
      omega⟩
  left_inv atom := by
    apply (generalCutOutputAtomEquiv source wf S true).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    let original := (generalCutOutputAtomEquiv source wf S true atom).val
    have positive := free_originalRank_pos source wf site schedule first atom
    change schedule.atomAt ⟨(schedule.indexOf original).val - 1 + 1, _⟩ = original
    calc
      _ = schedule.atomAt (schedule.indexOf original) := by
        apply congrArg schedule.atomAt
        apply Fin.ext
        change (schedule.indexOf original).val - 1 + 1 = (schedule.indexOf original).val
        change 0 < (schedule.indexOf original).val at positive
        omega
      _ = original := schedule.atomAt_indexOf original
  right_inv position := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, schedule.indexOf_atomAt]
    omega

/-- The actual free count is obtained from the literal tail equivalence,
including the empty free atom carrier when the original count is one. -/
theorem free_atomCount_eq_sub_one
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) :
    (Free).atomCount = (M).atomCount - 1 := by
  simpa only [Identity.card, Fintype.card_fin] using
    Fintype.card_congr (tailIndexEquiv source wf site schedule first)

theorem free_atomCount_succ
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) :
    (Free).atomCount + 1 = (M).atomCount := by
  have positive : 0 < (M).atomCount := by
    have bounded := (schedule.indexOf site).isLt
    omega
  rw [free_atomCount_eq_sub_one source wf site schedule first]
  omega

/-- The existing original-rank free schedule is exactly the shifted tail,
not an arbitrary enumeration with the same number of atoms. -/
theorem freeSchedule_originalIndex
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (position : Fin (Free).atomCount) :
    (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt position)).val).val = position.val + 1 := by
  let enumerated := (freeSchedule source wf site schedule).atomAt.trans
    (tailIndexEquiv source wf site schedule first)
  have increasing : StrictMono enumerated := by
    intro earlier later before
    have ordered := generalCutOutputSchedule_rank_strictMono source wf S true
      (originalRankWholeCutSchedule source wf S schedule) before
    change ((schedule.indexOf (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt earlier)).val).val : ℝ) <
      ((schedule.indexOf (generalCutOutputAtomEquiv source wf S true
        ((freeSchedule source wf site schedule).atomAt later)).val).val : ℝ) at ordered
    have orderedNat :
        (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
          ((freeSchedule source wf site schedule).atomAt earlier)).val).val <
        (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
          ((freeSchedule source wf site schedule).atomAt later)).val).val := by
      exact_mod_cast ordered
    have positive := free_originalRank_pos source wf site schedule first
      ((freeSchedule source wf site schedule).atomAt earlier)
    change (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt earlier)).val).val - 1 <
      (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
        ((freeSchedule source wf site schedule).atomAt later)).val).val - 1
    omega
  let ordered : Fin (Free).atomCount ≃o Fin ((M).atomCount - 1) :=
    { toEquiv := enumerated
      map_rel_iff' := increasing.le_iff_le }
  have same : ordered =
      Fin.castOrderIso (free_atomCount_eq_sub_one source wf site schedule first) :=
    Subsingleton.elim _ _
  have values := congrArg (fun equiv => (equiv position).val) same
  change (schedule.indexOf (generalCutOutputAtomEquiv source wf S true
    ((freeSchedule source wf site schedule).atomAt position)).val).val - 1 = position.val at values
  have positive := free_originalRank_pos source wf site schedule first
    ((freeSchedule source wf site schedule).atomAt position)
  omega

/-- The actual original index corresponding to a free schedule position.
The bound comes from the proved exact count, not an additional alignment. -/
def shiftedIndex (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) (position : Fin (Free).atomCount) :
    Fin (M).atomCount :=
  ⟨position.val + 1, by
    have count := free_atomCount_succ source wf site schedule first
    have bounded := position.isLt
    omega⟩

/-- Every actual free atom is literally the original atom at the shifted
index, with no relabeling of its identity or stored signed clock. -/
theorem freeSchedule_originalAtom
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) (position : Fin (Free).atomCount) :
    (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt position)).val =
        schedule.atomAt (shiftedIndex source wf site schedule first position) := by
  apply schedule.indexOf_injective
  apply Fin.ext
  rw [schedule.indexOf_atomAt]
  exact freeSchedule_originalIndex source wf site schedule first position

/-- Both ordered original owner lines agree at the actual shifted atom.
The embedding retains the complete actual free line carrier, including
isolated empty components; there is no boundary-class bijection assumption. -/
theorem free_tail_owners
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (position : Fin (Free).atomCount) :
    let owners := actualBottomOwnerPair (freeSchedule source wf site schedule)
      (freePresentations source wf site presentations) position
    (freeLineEmbedding source wf site full kind shape owners.1,
      freeLineEmbedding source wf site full kind shape owners.2) =
      actualBottomOwnerPair schedule presentations
        (shiftedIndex source wf site schedule first position) := by
  have owners := outputOldLine_originalPresentation_bottomOwners source wf S true
    presentations ((freeSchedule source wf site schedule).atomAt position)
  dsimp only at owners
  rw [freeSchedule_originalAtom source wf site schedule first] at owners
  simpa only [freeLineEmbedding, Function.Embedding.coeFn_mk,
    freePresentations, actualBottomOwnerPair] using owners

/-- The actual tail atom keeps its original C/O kind, so mixed free
complements can use the existing genuine local kernels without retagging. -/
theorem free_tail_kind
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) (position : Fin (Free).atomCount) :
    (M).atomKind (schedule.atomAt (shiftedIndex source wf site schedule first position)) =
      (Free).atomKind ((freeSchedule source wf site schedule).atomAt position) := by
  rw [generalCutOutput_atomKind]
  change (M).atomKind (schedule.atomAt _) =
    (M).atomKind (generalCutOutputAtomEquiv source wf S true
      ((freeSchedule source wf site schedule).atomAt position)).val
  rw [freeSchedule_originalAtom source wf site schedule first]

end

end Boltzmann.Molecule.ActualNormalCFirstSchedule
