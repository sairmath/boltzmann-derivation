module

public import Boltzmann.Molecule.Cutting.Section15FinalCellPartitionInput

/-!
# The original finite profile family is a disjoint splitting

Source: Definition 8.8 and Proposition 15.1's splitting step. Distinct
combined profiles define disjoint original cells on both carriers. Hence
the literal same-Q indicator pieces have pairwise disjoint supports,
whose union is exactly the original support, including when Q is zero.
The existing `section15FinalInputCellPartition_sum` at `Q := fun _ => 1`
already gives the exact integrated indicator partition of unity.

Only this finite original profile subdivision is asserted. No new cutting
operation type, branch gain assumption, or substitute error function is
introduced, and no exact-root equation (3.20) application is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Two distinct full profiles cannot both be the actual profile of one
original all-edge variable. -/
theorem section15CombinedCell_pairwise_disjoint (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) :
    Pairwise (fun first second : M.Section15CombinedProfile orientation =>
      Disjoint (M.section15CombinedCell orientation d epsilon first)
        (M.section15CombinedCell orientation d epsilon second)) := by
  intro first second different
  apply Set.disjoint_left.mpr
  intro z inFirst inSecond
  exact different (((M.section15CombinedCell_iff orientation d epsilon first z).mp inFirst).symm.trans
    ((M.section15CombinedCell_iff orientation d epsilon second z).mp inSecond))

/-- Preimages through the SAME full original reader retain disjointness. -/
theorem section15CombinedInputCell_pairwise_disjoint (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ) :
    Pairwise (fun first second : M.Section15CombinedProfile orientation =>
      Disjoint (M.section15CombinedInputCell full orientation d epsilon first)
        (M.section15CombinedInputCell full orientation d epsilon second)) := by
  intro first second different
  apply Set.disjoint_left.mpr
  intro z inFirst inSecond
  exact Set.disjoint_left.mp
    (M.section15CombinedCell_pairwise_disjoint orientation d epsilon different) inFirst inSecond

theorem section15FinalCellPartition_pairwise_support_disjoint
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    Pairwise (fun first second : M.Section15CombinedProfile orientation =>
      Disjoint (Function.support (M.section15FinalCellPartition orientation d epsilon Q first))
        (Function.support (M.section15FinalCellPartition orientation d epsilon Q second))) := by
  intro first second different
  rw [section15FinalCellPartition_support, section15FinalCellPartition_support]
  exact (M.section15CombinedCell_pairwise_disjoint orientation d epsilon different).mono
    Set.inter_subset_right Set.inter_subset_right

theorem section15FinalInputCellPartition_pairwise_support_disjoint (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ) :
    Pairwise (fun first second : M.Section15CombinedProfile orientation =>
      Disjoint (Function.support (M.section15FinalInputCellPartition full orientation d epsilon Q first))
        (Function.support (M.section15FinalInputCellPartition full orientation d epsilon Q second))) := by
  intro first second different
  rw [section15FinalInputCellPartition_support, section15FinalInputCellPartition_support]
  exact (M.section15CombinedInputCell_pairwise_disjoint full orientation d epsilon different).mono
    Set.inter_subset_right Set.inter_subset_right

/-- No original supported point is lost, and the pieces introduce no new
supported points. This is an exact union, not an almost-everywhere claim. -/
theorem section15FinalCellPartition_iUnion_support (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    (⋃ profile : M.Section15CombinedProfile orientation,
      Function.support (M.section15FinalCellPartition orientation d epsilon Q profile)) =
      Function.support Q := by
  ext z
  constructor
  · intro member
    obtain ⟨profile, supported⟩ := Set.mem_iUnion.mp member
    rw [section15FinalCellPartition_support] at supported
    exact supported.1
  · intro supported
    apply Set.mem_iUnion.mpr
    refine ⟨M.section15CombinedProfile orientation d epsilon z, ?_⟩
    rw [section15FinalCellPartition_support]
    exact ⟨supported, (M.section15CombinedCell_iff orientation d epsilon _ z).mpr rfl⟩

/-- The disjoint integrated pieces cover exactly the original Q support
on its original Definition 7.3 carrier. -/
theorem section15FinalInputCellPartition_iUnion_support (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ) :
    (⋃ profile : M.Section15CombinedProfile orientation,
      Function.support (M.section15FinalInputCellPartition full orientation d epsilon Q profile)) =
      Function.support Q := by
  ext z
  constructor
  · intro member
    obtain ⟨profile, supported⟩ := Set.mem_iUnion.mp member
    rw [section15FinalInputCellPartition_support] at supported
    exact supported.1
  · intro supported
    apply Set.mem_iUnion.mpr
    refine ⟨M.section15CombinedProfile orientation d epsilon
      ((M.toyFullRealAssociatedReaderEquiv full d) z), ?_⟩
    rw [section15FinalInputCellPartition_support]
    exact ⟨supported, (M.section15CombinedCell_iff orientation d epsilon _ _).mpr rfl⟩

end
end Boltzmann.Molecule.RawIncidence
