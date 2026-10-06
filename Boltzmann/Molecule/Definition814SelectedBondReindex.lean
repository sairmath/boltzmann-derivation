module

public import Boltzmann.Molecule.Definition814OriginalBondChainMeasure
public import Boltzmann.Molecule.Definition814SelectedAnchorMeasure
public import Mathlib.Data.List.FinRange

/-!
# Exact selected-first permutation of original segment bonds

Both lists below retain the original high-to-low order. Concatenating the
selected list with its complement is proved to enumerate exactly the SAME
original bond subtype, without duplicates. This makes the selected-first
measure representation explicit; it does not identify a selected atom with
a child bond when that bond does not exist.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}

/-- The original bond subtype in the exact original high-to-low order. -/
def originalBondList (segment : M.OvSegment) : List (OriginalBond segment) :=
  List.ofFn (bondIndexEquiv segment)

/-- Every original bond occurs in the original ordered list. -/
theorem mem_originalBondList (segment : M.OvSegment) (bond : OriginalBond segment) :
    bond ∈ originalBondList segment := by
  simp only [originalBondList, List.mem_ofFn]
  exact ⟨(bondIndexEquiv segment).symm bond, (bondIndexEquiv segment).apply_symm_apply bond⟩

/-- The ordered list retains each original bond exactly once. -/
theorem nodup_originalBondList (segment : M.OvSegment) :
    (originalBondList segment).Nodup :=
  List.nodup_ofFn_ofInjective (bondIndexEquiv segment).injective

/-- The selected bonds retain their original high-to-low order. -/
def selectedBondList (segment : M.OvSegment) (selected : Finset (OriginalBond segment)) :
    List (OriginalBond segment) := by
  classical
  exact (originalBondList segment).filter fun bond => bond ∈ selected

/-- The remaining bonds also retain their original high-to-low order. -/
def unselectedBondList (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) : List (OriginalBond segment) := by
  classical
  exact (originalBondList segment).filter fun bond => bond ∉ selected

/-- The actual selected-first coordinate list used for the chain/star factors. -/
def selectedFirstBondList (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) : List (OriginalBond segment) :=
  selectedBondList segment selected ++ unselectedBondList segment selected

/-- Stable selection merely permutes the original carrier. -/
theorem selectedFirstBondList_perm (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) :
    (selectedFirstBondList segment selected).Perm (originalBondList segment) := by
  classical
  simpa only [selectedFirstBondList, selectedBondList, unselectedBondList,
    decide_not] using List.filter_append_perm
      (fun bond : OriginalBond segment => decide (bond ∈ selected)) (originalBondList segment)

/-- Selected-first order neither duplicates nor drops an original bond. -/
theorem nodup_selectedFirstBondList (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) :
    (selectedFirstBondList segment selected).Nodup :=
  (selectedFirstBondList_perm segment selected).nodup_iff.mpr
    (nodup_originalBondList segment)

/-- Every original bond has a selected-first coordinate. -/
theorem mem_selectedFirstBondList (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) (bond : OriginalBond segment) :
    bond ∈ selectedFirstBondList segment selected :=
  (selectedFirstBondList_perm segment selected).mem_iff.mpr (mem_originalBondList segment bond)

/-- A selected-first coordinate is explicitly a get-index in the two filtered
original lists, not a choice of a surrogate finite carrier. -/
def selectedFirstBondIndexEquiv (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) :
    Fin (selectedFirstBondList segment selected).length ≃ OriginalBond segment := by
  classical
  exact List.Nodup.getEquivOfForallMemList _
    (nodup_selectedFirstBondList segment selected) (mem_selectedFirstBondList segment selected)

/-- Exact list lookup underlying the selected-first coordinate. -/
theorem selectedFirstBondIndexEquiv_apply (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment))
    (index : Fin (selectedFirstBondList segment selected).length) :
    selectedFirstBondIndexEquiv segment selected index =
      (selectedFirstBondList segment selected).get index := rfl

/-- The first coordinate block consists exactly of selected original bonds;
the rest is its complement. This verifies the meaning of the causal schedule. -/
theorem selectedFirstBondIndexEquiv_mem_iff (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment))
    (index : Fin (selectedFirstBondList segment selected).length) :
    selectedFirstBondIndexEquiv segment selected index ∈ selected ↔
      index.val < (selectedBondList segment selected).length := by
  classical
  rw [selectedFirstBondIndexEquiv_apply]
  change (selectedBondList segment selected ++ unselectedBondList segment selected)[index.val]
      ∈ selected ↔ _
  by_cases before : index.val < (selectedBondList segment selected).length
  · rw [List.getElem_append_left before]
    have member : (selectedBondList segment selected)[index.val] ∈
        selectedBondList segment selected := List.getElem_mem before
    have selectedMember : (selectedBondList segment selected)[index.val] ∈ selected := by
      exact of_decide_eq_true (List.mem_filter.mp member).2
    exact iff_of_true selectedMember before
  · rw [List.getElem_append_right (Nat.le_of_not_lt before)]
    have offset : index.val - (selectedBondList segment selected).length <
        (unselectedBondList segment selected).length := by
      have total := index.isLt
      simp only [selectedFirstBondList, List.length_append] at total
      omega
    have member := List.getElem_mem offset
    have notMember :
        (unselectedBondList segment selected)[index.val - (selectedBondList segment selected).length]
          ∉ selected := by
      have condition := (List.mem_filter.mp member).2
      simpa only [unselectedBondList, decide_eq_true_eq] using condition
    exact iff_of_false notMember before

/-- The selected first block is nonempty exactly when the actual selected
bond set is nonempty. This does not assume every selected atom has a child. -/
theorem selectedBondList_length_pos (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) (nonempty : selected.Nonempty) :
    0 < (selectedBondList segment selected).length := by
  classical
  obtain ⟨bond, member⟩ := nonempty
  have inList : bond ∈ selectedBondList segment selected := by
    simp only [selectedBondList, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem_originalBondList segment bond, member⟩
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem inList)

/-- The recursive selected/star coordinate count is derived from the actual
two lists, including zero unselected bonds and a singleton selected set. -/
theorem selectedFirstBondList_length_eq (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) (nonempty : selected.Nonempty) :
    (selectedFirstBondList segment selected).length =
      ((selectedBondList segment selected).length - 1 +
        (unselectedBondList segment selected).length) + 1 := by
  have positive := selectedBondList_length_pos segment selected nonempty
  simp only [selectedFirstBondList, List.length_append]
  omega

/-- The exact index equivalence for the independently constructed selected
chain and anchor star. -/
def selectedAnchorBondIndexEquiv (segment : M.OvSegment)
    (selected : Finset (OriginalBond segment)) (nonempty : selected.Nonempty) :
    Fin ((selectedBondList segment selected).length - 1 +
      (unselectedBondList segment selected).length + 1) ≃ OriginalBond segment :=
  (Equiv.cast (congrArg Fin (selectedFirstBondList_length_eq segment selected nonempty).symm)).trans
    (selectedFirstBondIndexEquiv segment selected)

/-- The genuine selected/star measure on the SAME original bond coordinates.
Its factors are defined by causal residual-Dirac binds before transport. -/
def selectedAnchorMeasureOnOriginalBonds (segment : M.OvSegment) (d : ℕ)
    (selected : Finset (OriginalBond segment)) (nonempty : selected.Nonempty) :
    Measure (OriginalBond segment → PhasePoint d) :=
  (definition814SelectedAnchorMeasure d ((selectedBondList segment selected).length - 1)
    (unselectedBondList segment selected).length).map
      (definition814ChainCoordinateReader (selectedAnchorBondIndexEquiv segment selected nonempty))

/-- The transported selected/star factors have exactly the original
one-root-volume normalization, with no additional density or Jacobian. -/
theorem selectedAnchorMeasureOnOriginalBonds_eq_diagonal
    (segment : M.OvSegment) (d : ℕ)
    (selected : Finset (OriginalBond segment)) (nonempty : selected.Nonempty) :
    selectedAnchorMeasureOnOriginalBonds segment d selected nonempty =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d => fun _ : OriginalBond segment => root) := by
  rw [selectedAnchorMeasureOnOriginalBonds, definition814SelectedAnchorMeasure_eq_copyChain]
  exact definition814ChainMeasureOnCarrier_eq_diagonal
    (selectedAnchorBondIndexEquiv segment selected nonempty)

/-- Equations (8.5)--(8.6)'s local chain/star measure equality on the SAME
original bond carrier, for an actual nonempty chosen bond set. The separate
atom-to-child and output-copy assignment bridge is not assumed or asserted. -/
theorem selectedAnchorMeasureOnOriginalBonds_eq_originalChain
    (segment : M.OvSegment) (d n : ℕ)
    (lengthEq : (bondEdgesHighToLow segment).length = n + 1)
    (selected : Finset (OriginalBond segment)) (nonempty : selected.Nonempty) :
    selectedAnchorMeasureOnOriginalBonds segment d selected nonempty =
      definition814ChainMeasureOnCarrier (d := d) (chainBondIndexEquiv segment n lengthEq) := by
  rw [selectedAnchorMeasureOnOriginalBonds_eq_diagonal, chainMeasureOnOriginalBonds_eq_diagonal]

end
end Boltzmann.Molecule.RawIncidence.OvSegment
