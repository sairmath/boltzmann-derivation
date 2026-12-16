module

public import Boltzmann.Molecule.ActualConsumedResidualSlice
public import Boltzmann.Molecule.Definition73ProductResidualProfile

/-!
# Constructed product profiles on the actual complementary residual space

Locked paper: Definition 7.3, Remarks 7.4--7.7, Proposition 8.14 and
Remark 8.15, printed pp. 64--67 and 72--74. The vector factors are indexed
by precisely the unconsumed original atom/Bool coordinates of the actual
cut mask. EVERY original atom retains its real radial residual factor.

The profile is a concrete finite product in the native complementary
product volume. Its sign, compact support and unit integral follow from
the corresponding local data, without a supplied global normalization or
global profile premise. No continuity or pointwise Borel hypothesis is
added to the local profiles. The exact real dimension is twice the spatial
dimension per retained phase block, plus one radial coordinate per atom.

The scaling identity holds for every real scale, including zero and negative
scales, and retains empty index sets and dimension zero. These profile facts
can feed the complementary inverse-slice limit directly. No vector/history
source identity, radial change of variables, or physical Delta is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComplementProductProfile

open Classical MeasureTheory Set
open ActualConsumedResidualSlice ActualMaskedBranchRemainder

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)

local notation "U" => {coordinate : M.Atom × Bool //
  coordinate ∉ actualConsumedMask hpath presentations selection}
local notation "C" => ComplementResidual hpath presentations selection d

/-- One profile for each actual unconsumed phase residual and one real
radial profile for EVERY original atom, on the literal product carrier. -/
def productProfile (vectorProfiles : U → PhasePoint d → ℝ)
    (radialProfiles : M.Atom → ℝ → ℝ) (residual : C) : ℝ :=
  (∏ coordinate : U, vectorProfiles coordinate (residual.1 coordinate)) *
    ∏ atom : M.Atom, radialProfiles atom (residual.2 atom)

/-- Nonnegativity is inherited factor by factor on the actual carriers. -/
theorem productProfile_nonneg
    (vectorProfiles : U → PhasePoint d → ℝ) (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ coordinate point, 0 ≤ vectorProfiles coordinate point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (residual : C) :
    0 ≤ productProfile hpath presentations selection vectorProfiles radialProfiles residual :=
  mul_nonneg
    (Finset.prod_nonneg fun coordinate _ => vectorNonnegative coordinate (residual.1 coordinate))
    (Finset.prod_nonneg fun atom _ => radialNonnegative atom (residual.2 atom))

/-- Compact local supports give compact support in the original
complementary product topology, also for either empty index set. -/
theorem hasCompactSupport_productProfile
    (vectorProfiles : U → PhasePoint d → ℝ) (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorCompact : ∀ coordinate, HasCompactSupport (vectorProfiles coordinate))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom)) :
    HasCompactSupport (productProfile hpath presentations selection vectorProfiles radialProfiles) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_univ_pi vectorCompact).prod (isCompact_univ_pi radialCompact))
  intro residual member
  have nonzero : (∏ coordinate : U, vectorProfiles coordinate (residual.1 coordinate)) *
      (∏ atom : M.Atom, radialProfiles atom (residual.2 atom)) ≠ 0 := member
  constructor
  · intro coordinate _
    apply subset_tsupport
    intro zero
    exact (mul_ne_zero_iff.mp nonzero).1
      (Finset.prod_eq_zero (Finset.mem_univ coordinate) zero)
  · intro atom _
    apply subset_tsupport
    intro zero
    exact (mul_ne_zero_iff.mp nonzero).2
      (Finset.prod_eq_zero (Finset.mem_univ atom) zero)

/-- Unit mass is computed in the SAME native phase/radial product volume;
there is no normalization factor or deletion of radial coordinates. -/
theorem integral_productProfile_eq_one
    (vectorProfiles : U → PhasePoint d → ℝ) (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorMass : ∀ coordinate, ∫ point : PhasePoint d, vectorProfiles coordinate point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    (∫ residual : C,
      productProfile hpath presentations selection vectorProfiles radialProfiles residual
        ∂volume) = 1 := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  change (∫ residual : (U → PhasePoint d) × (M.Atom → ℝ),
    (∏ coordinate : U, vectorProfiles coordinate (residual.1 coordinate)) *
      (∏ atom : M.Atom, radialProfiles atom (residual.2 atom))
      ∂(Measure.pi (fun _ : U => (volume : Measure (PhasePoint d)))).prod
        (Measure.pi (fun _ : M.Atom => (volume : Measure ℝ)))) = 1
  rw [integral_prod_mul
    (fun vectors : U → PhasePoint d => ∏ coordinate : U, vectorProfiles coordinate (vectors coordinate))
    (fun radii : M.Atom → ℝ => ∏ atom : M.Atom, radialProfiles atom (radii atom)),
    integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
  simp only [vectorMass, radialMass, Finset.prod_const_one, one_mul]

/-- Exact real dimension: two spatial d-blocks at every unconsumed
original phase coordinate, and one real radius at EVERY actual atom. -/
theorem finrank_complementResidual :
    Module.finrank ℝ C = (2 * d) * Fintype.card U + M.atomCount := by
  have phaseDimension : Module.finrank ℝ (PhasePoint d) = 2 * d := by
    change Module.finrank ℝ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = 2 * d
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  change Module.finrank ℝ ((U → PhasePoint d) × (M.Atom → ℝ)) = _
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi]
  simp [phaseDimension, Nat.mul_comm]

/-- The global normalized dilation is exactly the product of the
original local phase and radial dilations, at every real scale. -/
theorem productProfile_scaled_eq
    (vectorProfiles : U → PhasePoint d → ℝ) (radialProfiles : M.Atom → ℝ → ℝ)
    (scale : ℝ) (residual : C) :
    scale ^ Module.finrank ℝ C *
        productProfile hpath presentations selection vectorProfiles radialProfiles
          (scale • residual) =
      (∏ coordinate : U, scale ^ (2 * d) *
        vectorProfiles coordinate (scale • residual.1 coordinate)) *
      (∏ atom : M.Atom, scale * radialProfiles atom (scale * residual.2 atom)) := by
  have vectorFactors :
      (∏ coordinate : U, scale ^ (2 * d) *
        vectorProfiles coordinate (scale • residual.1 coordinate)) =
      scale ^ ((2 * d) * Fintype.card U) *
        (∏ coordinate : U, vectorProfiles coordinate (scale • residual.1 coordinate)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  have radialFactors :
      (∏ atom : M.Atom, scale * radialProfiles atom (scale * residual.2 atom)) =
      scale ^ M.atomCount *
        (∏ atom : M.Atom, radialProfiles atom (scale * residual.2 atom)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Identity.card]
  rw [finrank_complementResidual hpath presentations selection, vectorFactors, radialFactors,
    pow_add]
  change (scale ^ ((2 * d) * Fintype.card U) * scale ^ M.atomCount) *
      ((∏ coordinate : U, vectorProfiles coordinate (scale • residual.1 coordinate)) *
        (∏ atom : M.Atom, radialProfiles atom (scale * residual.2 atom))) = _
  ring

end

end Boltzmann.Molecule.ActualComplementProductProfile
