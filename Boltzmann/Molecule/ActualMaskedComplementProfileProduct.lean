module

public import Boltzmann.Molecule.ActualComplementProductProfile
public import Boltzmann.Molecule.Definition814MaskedVectorRemainder
public import Mathlib.Data.Fintype.BigOperators

/-!
# Actual masked local profiles are the native complementary tensor profile


Proposition 8.14 and Remark 8.15, printed pp. 72--74. The consumed
coordinates are the actual original atom/Bool mask, not all O coordinates.
At exactly those coordinates the masked local factor is one. Every
unconsumed original phase coordinate and EVERY original radial coordinate
therefore occur once in the already constructed complementary product
profile. Its existing native compact-support and unit-mass results are
reused rather than assumed or reconstructed here.

The equalities below are pointwise on arbitrary full residuals and original
all-edge states. No contact, affected-bond diagonal, source-support, or
epsilon sign hypothesis is needed. Positive dilation and nonnegative real
local profiles justify the exact ENNReal-to-real conversion. The exponent
is the real dimension of the SAME complementary residual space. Both
consumed branches, empty masks, empty atom carriers and dimension zero are
retained. The printed incoming flux appears once per original atom; this
algebra alone asserts no integral identity or profile limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedComplementProfileProduct

open Classical MeasureTheory
open ActualConsumedResidualSlice ActualMaskedBranchRemainder
open ActualComplementProductProfile MaskedVectorRemainder
open RawIncidence.OvSegment.OriginalChainBranchResidual
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

local notation "U" => {coordinate : M.Atom × Bool //
  coordinate ∉ actualConsumedMask hpath presentations selection}
local notation "C" => ComplementResidual hpath presentations selection d

private theorem maskedResidualProfiles_product_eq
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) :
    (∏ atom : M.Atom, maskedResidualProfiles
      (actualConsumedMask hpath presentations selection) vectorProfiles radialProfiles
      atom (residual atom)) =
      (∏ coordinate : U, vectorProfiles coordinate.val.1 coordinate.val.2
        ((projectResidual hpath presentations selection residual).1 coordinate)) *
      (∏ atom : M.Atom, radialProfiles atom (residual atom).2) := by
  let factor : M.Atom × Bool → ℝ≥0∞ := fun coordinate =>
    maskedVectorCoordinateProfile (actualConsumedMask hpath presentations selection)
      vectorProfiles coordinate.1 coordinate.2
      (if coordinate.2 then (residual coordinate.1).1.2 else (residual coordinate.1).1.1)
  have allCoordinates :
      (∏ atom : M.Atom,
        maskedVectorCoordinateProfile (actualConsumedMask hpath presentations selection)
          vectorProfiles atom false (residual atom).1.1 *
        maskedVectorCoordinateProfile (actualConsumedMask hpath presentations selection)
          vectorProfiles atom true (residual atom).1.2) =
      ∏ coordinate : M.Atom × Bool, factor coordinate := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro atom _
    rw [Fintype.prod_bool]
    change _ * _ =
      maskedVectorCoordinateProfile (actualConsumedMask hpath presentations selection)
        vectorProfiles atom true (residual atom).1.2 *
      maskedVectorCoordinateProfile (actualConsumedMask hpath presentations selection)
        vectorProfiles atom false (residual atom).1.1
    exact mul_comm _ _
  have unconsumedCoordinates :
      (∏ coordinate : U, vectorProfiles coordinate.val.1 coordinate.val.2
        ((projectResidual hpath presentations selection residual).1 coordinate)) =
      ∏ coordinate : M.Atom × Bool, factor coordinate := by
    apply Fintype.prod_of_injective (fun coordinate : U => coordinate.val)
      Subtype.val_injective
    · intro coordinate outside
      have member : coordinate ∈ actualConsumedMask hpath presentations selection := by
        by_contra unmarked
        exact outside ⟨⟨coordinate, unmarked⟩, rfl⟩
      have kind := (consumedBranches_spec hpath presentations selection
        ((mem_actualConsumedMask hpath presentations selection coordinate).mp member)).1
      exact maskedVectorCoordinateProfile_of_marked_overlap
        (actualConsumedMask hpath presentations selection) vectorProfiles
        coordinate.1 coordinate.2 kind member _
    · rintro ⟨⟨atom, branch⟩, unmarked⟩
      cases branch
      · exact (maskedVectorCoordinateProfile_of_unmarked
          (actualConsumedMask hpath presentations selection) vectorProfiles
          atom false unmarked (residual atom).1.1).symm
      · exact (maskedVectorCoordinateProfile_of_unmarked
          (actualConsumedMask hpath presentations selection) vectorProfiles
          atom true unmarked (residual atom).1.2).symm
  unfold maskedResidualProfiles
  rw [Finset.prod_mul_distrib, allCoordinates, ← unconsumedCoordinates]

/-- The original masked local dilations are exactly the existing native
tensor dilation. No consumed vector contributes a scaling power, while
every original radial coordinate contributes its one-dimensional power. -/
theorem scaled_maskedResidualProfiles_eq_productProfile
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (scale : ℝ) (positive : 0 < scale)
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) :
    (∏ atom : M.Atom, maskedResidualProfiles
      (actualConsumedMask hpath presentations selection)
      (fun atom branch point => ENNReal.ofReal
        (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
      (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius)))
      atom (residual atom)).toReal =
    scale ^ Module.finrank ℝ C *
      productProfile hpath presentations selection
        (fun coordinate : U => vectorProfiles coordinate.val.1 coordinate.val.2) radialProfiles
        (scale • projectResidual hpath presentations selection residual) := by
  have phaseDimension : Module.finrank ℝ (PhasePoint d) = 2 * d := by
    change Module.finrank ℝ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = 2 * d
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  rw [maskedResidualProfiles_product_eq hpath presentations selection]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_prod]
  have vectorFactors :
      (∏ coordinate : U, (ENNReal.ofReal
        (scale ^ Module.finrank ℝ (PhasePoint d) *
          vectorProfiles coordinate.val.1 coordinate.val.2
            (scale • (projectResidual hpath presentations selection residual).1 coordinate))).toReal) =
      ∏ coordinate : U, scale ^ (2 * d) *
        vectorProfiles coordinate.val.1 coordinate.val.2
          (scale • (projectResidual hpath presentations selection residual).1 coordinate) := by
    apply Finset.prod_congr rfl
    intro coordinate _
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (pow_nonneg positive.le _) (vectorNonnegative _ _ _)), phaseDimension]
  have radialFactors :
      (∏ atom : M.Atom, (ENNReal.ofReal
        (scale * radialProfiles atom (scale * (residual atom).2))).toReal) =
      ∏ atom : M.Atom, scale * radialProfiles atom (scale * (residual atom).2) := by
    apply Finset.prod_congr rfl
    intro atom _
    exact ENNReal.toReal_ofReal (mul_nonneg positive.le (radialNonnegative _ _))
  rw [vectorFactors, radialFactors]
  exact (productProfile_scaled_eq hpath presentations selection
    (fun coordinate : U => vectorProfiles coordinate.val.1 coordinate.val.2)
    radialProfiles scale (projectResidual hpath presentations selection residual)).symm

/-- The same pointwise identity with the literal original residual and
the original incoming printed flux. It applies before any source or
history restriction, so the same arbitrary joint test can be multiplied
on either side without adding a contact or diagonal premise. -/
theorem scaled_maskedProfileFlux_eq_productProfile
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (scale : ℝ) (positive : 0 < scale) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (maskedResidualProfiles (actualConsumedMask hpath presentations selection)
        (fun atom branch point => ENNReal.ofReal
          (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
        (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius))))
      state).toReal =
    (scale ^ Module.finrank ℝ C *
      productProfile hpath presentations selection
        (fun coordinate : U => vectorProfiles coordinate.val.1 coordinate.val.2) radialProfiles
        (scale • projectResidual hpath presentations selection
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state))) *
      (definition73AllEdgePrintedFluxProduct presentations epsilon state).toReal := by
  rw [definition73AllEdgeProfileFluxProduct_eq, ENNReal.toReal_mul,
    scaled_maskedResidualProfiles_eq_productProfile hpath presentations selection
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative scale positive]

end

end Boltzmann.Molecule.ActualMaskedComplementProfileProduct
