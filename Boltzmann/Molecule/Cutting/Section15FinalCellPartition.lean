module

public import Boltzmann.Molecule.Cutting.Section15CombinedProfiles

/-!
# Exact finite profile partition of the original all-edge input

Source: Proposition 15.1's splitting budget and Definition 15.9's weak
profile subdivision. Each piece is literally the indicator of one
original combined cell times the supplied original input Q, not an
alternative error function. The finite family sums exactly to Q. Its
supports retain both the original support and the same original cell,
and inherit parent-time order. Measurability uses the proved cell sets.

This constructs this strong/weak profile family only, not the complete
cutting algorithm, all final branches, or an equation (3.20) application.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Literal same-input all-edge indicator family on the original carrier. -/
def section15FinalCellPartition (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (profile : M.Section15CombinedProfile orientation) :
    Definition73AllEdgeRealAssociatedVariables d M → ℝ :=
  (M.section15CombinedCell orientation d epsilon profile).indicator Q

theorem section15FinalCellPartition_sum (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    ∑ profile : M.Section15CombinedProfile orientation,
      M.section15FinalCellPartition orientation d epsilon Q profile = Q :=
  M.section15CombinedCell_sum_indicator orientation d epsilon Q

/-- The support is exactly the original support intersected with this
same cell; no larger or independently selected physical support appears. -/
theorem section15FinalCellPartition_support (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (profile : M.Section15CombinedProfile orientation) :
    Function.support (M.section15FinalCellPartition orientation d epsilon Q profile) =
      Function.support Q ∩ M.section15CombinedCell orientation d epsilon profile := by
  rw [section15FinalCellPartition, Set.support_indicator, Set.inter_comm]

theorem section15FinalCellPartition_support_subset (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (originalSupport : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (supported : Function.support Q ⊆ originalSupport)
    (profile : M.Section15CombinedProfile orientation) :
    Function.support (M.section15FinalCellPartition orientation d epsilon Q profile) ⊆
      originalSupport ∩ M.section15CombinedCell orientation d epsilon profile := by
  rw [section15FinalCellPartition_support]
  exact Set.inter_subset_inter_left _ supported

theorem section15FinalCellPartition_ordered (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (ordered : ∀ z ∈ Function.support Q, ∀ a b, M.Parent a b → z.2 b ≤ z.2 a)
    (profile : M.Section15CombinedProfile orientation) :
    ∀ z ∈ Function.support (M.section15FinalCellPartition orientation d epsilon Q profile),
      ∀ a b, M.Parent a b → z.2 b ≤ z.2 a := by
  intro z member
  rw [section15FinalCellPartition_support] at member
  exact ordered z member.1

theorem section15FinalCellPartition_measurable (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (measurable : Measurable Q) (profile : M.Section15CombinedProfile orientation) :
    Measurable (M.section15FinalCellPartition orientation d epsilon Q profile) :=
  measurable.indicator (M.section15CombinedCell_measurableSet orientation d epsilon profile)

/-- The finite family size in terms of the original atom carrier, with
the proved explicit profile base and no further algorithm subcases. -/
theorem section15FinalCellPartition_card_le (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.Section15CombinedProfile orientation) ≤ (2 ^ 82 : ℕ) ^ M.atomCount := by
  simpa only [Identity.card] using M.section15CombinedProfile_card_le orientation top bottom

end
end Boltzmann.Molecule.RawIncidence
