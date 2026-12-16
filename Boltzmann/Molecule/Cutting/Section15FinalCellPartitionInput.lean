module

public import Boltzmann.Molecule.Cutting.Section15FinalCellPartition

/-!
# The same finite partition on the original integrated carrier

Source: Proposition 15.1's splitting and Definition 7.3's input carrier.
Each summand is the literal same-Q indicator on the existing combined
input cell. The full original reader gives an exact function conjugacy
and exact support image identity, without changing molecule identities,
atom times, or the original function. This does not apply equation (3.20)
or replace its exact-root error input by an arbitrary function.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- The original integrated-carrier family, using the existing full
reader's preimage cells and keeping exactly the original input Q. -/
def section15FinalInputCellPartition (full : M.IsFull) (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73RealAssociatedVariables d M → ℝ)
    (profile : M.Section15CombinedProfile orientation) : Definition73RealAssociatedVariables d M → ℝ :=
  (M.section15CombinedInputCell full orientation d epsilon profile).indicator Q

theorem section15FinalInputCellPartition_sum (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ) :
    ∑ profile : M.Section15CombinedProfile orientation,
      M.section15FinalInputCellPartition full orientation d epsilon Q profile = Q :=
  M.section15CombinedInputCell_sum_indicator full orientation d epsilon Q

theorem section15FinalInputCellPartition_support (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (profile : M.Section15CombinedProfile orientation) :
    Function.support (M.section15FinalInputCellPartition full orientation d epsilon Q profile) =
      Function.support Q ∩ M.section15CombinedInputCell full orientation d epsilon profile := by
  rw [section15FinalInputCellPartition, Set.support_indicator, Set.inter_comm]

/-- Exact same-reader conjugacy, not a replacement of Q by an arbitrary
all-edge function or of the original integrated input carrier. -/
theorem section15FinalInputCellPartition_reader (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (profile : M.Section15CombinedProfile orientation) :
    M.section15FinalInputCellPartition full orientation d epsilon Q profile =
      M.section15FinalCellPartition orientation d epsilon
        (Q ∘ (M.toyFullRealAssociatedReaderEquiv full d).symm) profile ∘
          M.toyFullRealAssociatedReaderEquiv full d := by
  funext z
  change (M.section15CombinedInputCell full orientation d epsilon profile).indicator Q z =
    (M.section15CombinedCell orientation d epsilon profile).indicator
      (Q ∘ (M.toyFullRealAssociatedReaderEquiv full d).symm)
      ((M.toyFullRealAssociatedReaderEquiv full d) z)
  rw [section15CombinedInputCell, ← Set.indicator_comp_right]
  simp only [Function.comp_def, MeasurableEquiv.symm_apply_apply]

/-- The literal reader image of each integrated support retains the
original support image and exactly the same original all-edge cell. -/
theorem section15FinalInputCellPartition_reader_support (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (profile : M.Section15CombinedProfile orientation) :
    (M.toyFullRealAssociatedReaderEquiv full d) ''
        Function.support (M.section15FinalInputCellPartition full orientation d epsilon Q profile) =
      ((M.toyFullRealAssociatedReaderEquiv full d) '' Function.support Q) ∩
        M.section15CombinedCell orientation d epsilon profile := by
  ext z
  constructor
  · rintro ⟨input, member, rfl⟩
    rw [section15FinalInputCellPartition_support] at member
    exact ⟨⟨input, member.1, rfl⟩, member.2⟩
  · rintro ⟨⟨input, member, rfl⟩, cell⟩
    refine ⟨input, ?_, rfl⟩
    rw [section15FinalInputCellPartition_support]
    exact ⟨member, cell⟩

theorem section15FinalInputCellPartition_reader_ordered (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ)
    (ordered : ∀ z ∈ Function.support Q, ∀ a b, M.Parent a b → z.2 b ≤ z.2 a)
    (profile : M.Section15CombinedProfile orientation) :
    ∀ z ∈ (M.toyFullRealAssociatedReaderEquiv full d) ''
        Function.support (M.section15FinalInputCellPartition full orientation d epsilon Q profile),
      ∀ a b, M.Parent a b → z.2 b ≤ z.2 a := by
  intro z member
  rw [section15FinalInputCellPartition_reader_support] at member
  obtain ⟨input, supported, rfl⟩ := member.1
  exact ordered input supported

theorem section15FinalInputCellPartition_measurable (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ) (measurable : Measurable Q)
    (profile : M.Section15CombinedProfile orientation) :
    Measurable (M.section15FinalInputCellPartition full orientation d epsilon Q profile) :=
  measurable.indicator (M.section15CombinedInputCell_measurableSet full orientation d epsilon profile)

end
end Boltzmann.Molecule.RawIncidence
