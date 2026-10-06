module

public import Boltzmann.Molecule.Cutting.Section15StrongSplitting
public import Boltzmann.Molecule.Cutting.Section15WeakProfileRestriction

/-!
# One finite strong/weak partition of the original input

Source: Proposition 15.1 and the indicator preamble of Definition 15.9.
One global original weak profile restricts to every prospective base and
also decides every original bond-time comparison used in the nonprimitive
repair. Together with the strong profile this uses at most (2^82)^|M|
cells. Each cell is measurable and the indicator sum is exactly the SAME
input function, on both its all-edge and original integrated carriers.

This controls this explicit splitting family only; it is not a claim that
the final cutting sequence and all its good/bad bounds have been assembled.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

abbrev Section15CombinedProfile (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) :=
  (M.Section15StrongTest orientation → Bool) ×
    (M.Section15WeakTest orientation Finset.univ → Bool)

instance section15CombinedProfileFintype (orientation : M.BondOrientationWellFormed) :
    Fintype (M.Section15CombinedProfile orientation) := by
  letI : Fintype (M.Section15StrongTest orientation → Bool) := inferInstance
  letI : Fintype (M.Section15WeakTest orientation Finset.univ → Bool) := inferInstance
  infer_instance

def section15CombinedProfile (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (z : Definition73AllEdgeRealAssociatedVariables d M) :
    M.Section15CombinedProfile orientation :=
  ⟨M.section15StrongProfile orientation d epsilon z,
    M.section15WeakProfile orientation d epsilon z⟩

def section15CombinedCell (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15CombinedProfile orientation) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  M.section15StrongCell orientation d epsilon profile.1 ∩
    M.section15WeakCell orientation d epsilon profile.2

theorem section15CombinedCell_iff (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15CombinedProfile orientation)
    (z : Definition73AllEdgeRealAssociatedVariables d M) :
    z ∈ M.section15CombinedCell orientation d epsilon profile ↔
      M.section15CombinedProfile orientation d epsilon z = profile := by
  change (_ = profile.1 ∧ _ = profile.2) ↔ (_, _) = profile
  constructor
  · rintro ⟨strong, weak⟩
    exact Prod.ext strong weak
  · intro same
    exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem section15CombinedProfile_card_le (orientation : M.BondOrientationWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.Section15CombinedProfile orientation) ≤
      (2 ^ 82 : ℕ) ^ Fintype.card M.Atom := by
  simp only [Section15CombinedProfile, Fintype.card_prod]
  have strong := M.section15StrongProfile_card_le orientation top bottom
  have weak := M.section15WeakProfile_card_le orientation top bottom Finset.univ
  simp only [Finset.card_univ] at weak
  calc
    _ ≤ (2 ^ 64 : ℕ) ^ Fintype.card M.Atom * (2 ^ 18 : ℕ) ^ Fintype.card M.Atom :=
      Nat.mul_le_mul strong weak
    _ = _ := by rw [← mul_pow, ← pow_add]

theorem section15CombinedCell_measurableSet (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15CombinedProfile orientation) :
    MeasurableSet (M.section15CombinedCell orientation d epsilon profile) :=
  (M.section15StrongCell_measurableSet orientation d epsilon profile.1).inter
    (M.section15WeakCell_measurableSet orientation d epsilon profile.2)

theorem section15CombinedCell_sum_indicator (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    ∑ profile : M.Section15CombinedProfile orientation,
      (M.section15CombinedCell orientation d epsilon profile).indicator Q = Q := by
  funext z
  rw [Finset.sum_apply, Finset.sum_eq_single (M.section15CombinedProfile orientation d epsilon z)]
  · exact Set.indicator_of_mem ((M.section15CombinedCell_iff orientation d epsilon _ z).mpr rfl) Q
  · intro profile _ different
    exact Set.indicator_of_notMem
      (fun member => different ((M.section15CombinedCell_iff orientation d epsilon profile z).mp member).symm) Q
  · simp

theorem section15CombinedCell_support_subset (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15CombinedProfile orientation)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) :
    Function.support ((M.section15CombinedCell orientation d epsilon profile).indicator Q) ⊆
      M.section15CombinedCell orientation d epsilon profile := Set.support_indicator_subset

def section15CombinedInputCell (full : M.IsFull) (orientation : M.BondOrientationWellFormed)
    (d : ℕ) (epsilon : ℝ) (profile : M.Section15CombinedProfile orientation) :
    Set (Definition73RealAssociatedVariables d M) :=
  (M.toyFullRealAssociatedReaderEquiv full d) ⁻¹'
    M.section15CombinedCell orientation d epsilon profile

theorem section15CombinedInputCell_measurableSet (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (profile : M.Section15CombinedProfile orientation) :
    MeasurableSet (M.section15CombinedInputCell full orientation d epsilon profile) :=
  (M.section15CombinedCell_measurableSet orientation d epsilon profile).preimage
    (M.toyFullRealAssociatedReaderEquiv full d).measurable

theorem section15CombinedInputCell_sum_indicator (full : M.IsFull)
    (orientation : M.BondOrientationWellFormed) (d : ℕ) (epsilon : ℝ)
    (Q : Definition73RealAssociatedVariables d M → ℝ) :
    ∑ profile : M.Section15CombinedProfile orientation,
      (M.section15CombinedInputCell full orientation d epsilon profile).indicator Q = Q := by
  funext z
  rw [Finset.sum_apply, Finset.sum_eq_single
    (M.section15CombinedProfile orientation d epsilon ((M.toyFullRealAssociatedReaderEquiv full d) z))]
  · apply Set.indicator_of_mem
    exact (M.section15CombinedCell_iff orientation d epsilon _ _).mpr rfl
  · intro profile _ different
    apply Set.indicator_of_notMem
    intro member
    exact different ((M.section15CombinedCell_iff orientation d epsilon profile _).mp member).symm
  · simp

end
end Boltzmann.Molecule.RawIncidence
