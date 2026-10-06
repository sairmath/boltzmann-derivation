module

public import Boltzmann.Molecule.Section14OriginalBinarySplit
public import Boltzmann.Molecule.Section14DescendantSubmolecule

/-! # Proposition 14.4: the original overlap sign at the actual binary split -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical
noncomputable section

/-- The original overlap count is the root's C/O contribution plus the
two actual original descendant overlap counts, including empty branches. -/
theorem section14_original_overlap_count_split (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root) :
    M.data.incidence.overlapAtoms.card =
      (if M.data.incidence.atomKind root = .O then 1 else 0) +
      ((M.section14OriginalChildDescendants root presentation 0).filter (fun atom => M.data.incidence.atomKind atom = .O)).card +
      ((M.section14OriginalChildDescendants root presentation 1).filter (fun atom => M.data.incidence.atomKind atom = .O)).card := by
  let first := M.section14OriginalChildDescendants root presentation 0
  let second := M.section14OriginalChildDescendants root presentation 1
  have splitTree := M.section14_original_binary_root_split root allDescendants rhoZero presentation
  have separated : Disjoint first second := splitTree.1
  have rootAbsent : root ∉ first ∪ second := by
    intro member
    have reconstruct : (Finset.univ : Finset M.data.incidence.Atom) = first ∪ second :=
      splitTree.2.1.trans (Finset.insert_eq_of_mem member)
    have cardinal := congrArg Finset.card reconstruct
    rw [Finset.card_univ, Identity.card, Finset.card_union_of_disjoint separated] at cardinal
    have total := splitTree.2.2
    change M.data.incidence.atomCount = 1 + first.card + second.card at total
    omega
  have filtered := congrArg (Finset.filter (fun atom : M.data.incidence.Atom => M.data.incidence.atomKind atom = .O)) splitTree.2.1
  have filteredDisjoint : Disjoint (first.filter (fun atom => M.data.incidence.atomKind atom = .O))
      (second.filter (fun atom => M.data.incidence.atomKind atom = .O)) :=
    separated.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have filteredAbsent : root ∉ first.filter (fun atom => M.data.incidence.atomKind atom = .O) ∪
      second.filter (fun atom => M.data.incidence.atomKind atom = .O) := by
    intro member
    rcases Finset.mem_union.mp member with firstMember | secondMember
    · exact rootAbsent (Finset.mem_union_left _ (Finset.mem_filter.mp firstMember).1)
    · exact rootAbsent (Finset.mem_union_right _ (Finset.mem_filter.mp secondMember).1)
  have cardinal := congrArg Finset.card filtered
  change M.data.incidence.overlapAtoms.card = _ at cardinal
  rw [Finset.filter_insert, Finset.filter_union] at cardinal
  by_cases overlap : M.data.incidence.atomKind root = .O
  · rw [ite_eq_left overlap, Finset.card_insert_of_notMem filteredAbsent, Finset.card_union_of_disjoint filteredDisjoint] at cardinal
    rw [ite_eq_left overlap]
    dsimp only [first, second] at cardinal
    omega
  · rw [ite_eq_right overlap, Finset.card_union_of_disjoint filteredDisjoint] at cardinal
    rw [ite_eq_right overlap, zero_add]
    exact cardinal

/-- The coefficient in (14.18) factors into the actual C/O root sign and
the two original child signs; an absent child has exponent zero. -/
theorem section14_original_overlap_sign_split (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root) :
    (-1 : ℝ) ^ M.data.incidence.overlapAtoms.card =
      (if M.data.incidence.atomKind root = .O then -1 else 1) *
      ((-1 : ℝ) ^ ((M.section14OriginalChildDescendants root presentation 0).filter
        (fun atom => M.data.incidence.atomKind atom = .O)).card) *
      ((-1 : ℝ) ^ ((M.section14OriginalChildDescendants root presentation 1).filter
        (fun atom => M.data.incidence.atomKind atom = .O)).card) := by
  rw [M.section14_original_overlap_count_split root allDescendants rhoZero presentation, pow_add, pow_add]
  by_cases overlap : M.data.incidence.atomKind root = .O
  · simp only [ite_eq_left overlap, pow_one]
  · simp only [ite_eq_right overlap, pow_zero]

end
end Boltzmann.Molecule.LabeledMolecule
