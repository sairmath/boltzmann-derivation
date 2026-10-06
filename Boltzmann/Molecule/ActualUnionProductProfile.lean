module

public import Boltzmann.Molecule.ActualMaskedComplementProfileProduct
public import Boltzmann.Molecule.ActualUnionResidualImage

/-!
# Literal local profiles on the original union-complement carrier


Proposition 8.14 and Remark 8.15, printed pp.72--74. This is the finite
product argument of ActualComplementProductProfile and the pointwise
masking argument of ActualMaskedComplementProfileProduct, on the existing
UNION residual carrier. The carrier omits mask(first) UNION mask(second),
not mask(first UNION second). Its original Atom/Bool labels do not change.

The local finite product supplies nonnegativity, compact support and unit
mass from the corresponding LOCAL data; no global profile normalization,
Borel or continuity premise is supplied. Every original atom contributes
its real radial profile, even when BOTH O phase coordinates are consumed.
Membership in either actual original mask proves the required O kind
internally. C branches are not removed by an arbitrary-mask inference.

The native dimension and real dilation are exact, including empty carriers
and spatial dimension zero. The pointwise local-factor identity requires
positive dilation only to undo ENNReal.ofReal on nonnegative factors; it
holds on arbitrary full residuals and arbitrary original signed-clock
states, before any source, contact or epsilon restriction. The original
printed flux appears exactly once per atom. This is the representation
step feeding the already proved original union common-profile limit,
not a new source law, conditional fixed-bottom law or nested disintegration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionProductProfile

open Classical MeasureTheory Set
open ActualMaskedBranchRemainder MaskedVectorRemainder
open UnionComplementVectorCoordinates UnionScheduleCoordinates ActualUnionResidualImage
open RawIncidence.OvSegment.OriginalChainBranchResidual
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}
variable (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom)

local notation "U" => ComplementVectorCoordinate hpath presentations first second
local notation "C" => UnionResidual hpath presentations first second d
local notation "mask" => actualConsumedMask hpath presentations first ∪
  actualConsumedMask hpath presentations second

/-- One local profile at each literal retained phase coordinate and one
real radial profile at EVERY original atom. -/
def productProfile (vectorProfiles : U → PhasePoint d → ℝ)
    (radialProfiles : M.Atom → ℝ → ℝ) (residual : C) : ℝ :=
  (∏ coordinate : U, vectorProfiles coordinate (residual.1 coordinate)) *
    ∏ atom : M.Atom, radialProfiles atom (residual.2 atom)

/-- Local signs give the sign of the constructed native union profile. -/
theorem productProfile_nonneg
    (vectorProfiles : U → PhasePoint d → ℝ) (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ coordinate point, 0 ≤ vectorProfiles coordinate point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (residual : C) :
    0 ≤ productProfile hpath presentations first second vectorProfiles radialProfiles residual :=
  mul_nonneg
    (Finset.prod_nonneg fun coordinate _ => vectorNonnegative coordinate (residual.1 coordinate))
    (Finset.prod_nonneg fun atom _ => radialNonnegative atom (residual.2 atom))

/-- Compact LOCAL supports suffice on the exact finite product, including
either empty index set; there is no continuity or Borel requirement. -/
theorem hasCompactSupport_productProfile
    (vectorProfiles : U → PhasePoint d → ℝ) (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorCompact : ∀ coordinate, HasCompactSupport (vectorProfiles coordinate))
    (radialCompact : ∀ atom, HasCompactSupport (radialProfiles atom)) :
    HasCompactSupport
      (productProfile hpath presentations first second vectorProfiles radialProfiles) := by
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

/-- Unit mass is computed in the SAME native union phase/radial volume
from LOCAL unit masses, with no additional global normalization. -/
theorem integral_productProfile_eq_one
    (vectorProfiles : U → PhasePoint d → ℝ) (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorMass : ∀ coordinate, ∫ point : PhasePoint d, vectorProfiles coordinate point = 1)
    (radialMass : ∀ atom, ∫ radius : ℝ, radialProfiles atom radius = 1) :
    (∫ residual : C,
      productProfile hpath presentations first second vectorProfiles radialProfiles residual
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

/-- Two spatial blocks at each retained original phase coordinate and
one real radial coordinate at EVERY original atom, without positivity. -/
theorem finrank_unionResidual :
    Module.finrank ℝ C = (2 * d) * Fintype.card U + M.atomCount := by
  have phaseDimension : Module.finrank ℝ (PhasePoint d) = 2 * d := by
    change Module.finrank ℝ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = 2 * d
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  change Module.finrank ℝ ((U → PhasePoint d) × (M.Atom → ℝ)) = _
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi]
  simp [phaseDimension, Nat.mul_comm]

/-- Exact global/local dilation at EVERY real scale, retaining the
unchanged atom count even when an atom has no remaining phase branch. -/
theorem productProfile_scaled_eq
    (vectorProfiles : U → PhasePoint d → ℝ) (radialProfiles : M.Atom → ℝ → ℝ)
    (scale : ℝ) (residual : C) :
    scale ^ Module.finrank ℝ C *
        productProfile hpath presentations first second vectorProfiles radialProfiles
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
  rw [finrank_unionResidual hpath presentations first second, vectorFactors, radialFactors,
    pow_add]
  change (scale ^ ((2 * d) * Fintype.card U) * scale ^ M.atomCount) *
      ((∏ coordinate : U, vectorProfiles coordinate (scale • residual.1 coordinate)) *
        (∏ atom : M.Atom, radialProfiles atom (scale * residual.2 atom))) = _
  ring

private theorem marked_overlap (coordinate : M.Atom × Bool)
    (member : coordinate ∈ mask) : M.atomKind coordinate.1 = .O := by
  rcases Finset.mem_union.mp member with firstMember | secondMember
  · exact (consumedBranches_spec hpath presentations first
      ((mem_actualConsumedMask hpath presentations first coordinate).mp firstMember)).1
  · exact (consumedBranches_spec hpath presentations second
      ((mem_actualConsumedMask hpath presentations second coordinate).mp secondMember)).1

private theorem maskedResidualProfiles_product_eq
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) :
    (∏ atom : M.Atom, maskedResidualProfiles mask vectorProfiles radialProfiles
      atom (residual atom)) =
      (∏ coordinate : U, vectorProfiles coordinate.val.1 coordinate.val.2
        ((projectResidual hpath presentations first second residual).1 coordinate)) *
      (∏ atom : M.Atom, radialProfiles atom (residual atom).2) := by
  let factor : M.Atom × Bool → ℝ≥0∞ := fun coordinate =>
    maskedVectorCoordinateProfile mask vectorProfiles coordinate.1 coordinate.2
      (if coordinate.2 then (residual coordinate.1).1.2 else (residual coordinate.1).1.1)
  have allCoordinates :
      (∏ atom : M.Atom,
        maskedVectorCoordinateProfile mask vectorProfiles atom false (residual atom).1.1 *
        maskedVectorCoordinateProfile mask vectorProfiles atom true (residual atom).1.2) =
      ∏ coordinate : M.Atom × Bool, factor coordinate := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro atom _
    rw [Fintype.prod_bool]
    change _ * _ =
      maskedVectorCoordinateProfile mask vectorProfiles atom true (residual atom).1.2 *
        maskedVectorCoordinateProfile mask vectorProfiles atom false (residual atom).1.1
    exact mul_comm _ _
  have unconsumedCoordinates :
      (∏ coordinate : U, vectorProfiles coordinate.val.1 coordinate.val.2
        ((projectResidual hpath presentations first second residual).1 coordinate)) =
      ∏ coordinate : M.Atom × Bool, factor coordinate := by
    apply Fintype.prod_of_injective (fun coordinate : U => coordinate.val)
      Subtype.val_injective
    · intro coordinate outside
      have member : coordinate ∈ mask := by
        by_contra unmarked
        exact outside ⟨⟨coordinate, unmarked⟩, rfl⟩
      exact maskedVectorCoordinateProfile_of_marked_overlap mask vectorProfiles
        coordinate.1 coordinate.2
        (marked_overlap hpath presentations first second coordinate member) member _
    · rintro ⟨⟨atom, branch⟩, unmarked⟩
      cases branch
      · exact (maskedVectorCoordinateProfile_of_unmarked mask vectorProfiles
          atom false unmarked (residual atom).1.1).symm
      · exact (maskedVectorCoordinateProfile_of_unmarked mask vectorProfiles
          atom true unmarked (residual atom).1.2).symm
  unfold maskedResidualProfiles
  rw [Finset.prod_mul_distrib, allCoordinates, ← unconsumedCoordinates]

/-- The literal local union-masked dilations equal the constructed native
tensor dilation. Every original radial factor remains exactly once. -/
theorem scaled_maskedResidualProfiles_eq_productProfile
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (scale : ℝ) (positive : 0 < scale)
    (residual : M.Atom → Definition73LocalPhaseTimeOutput d) :
    (∏ atom : M.Atom, maskedResidualProfiles mask
      (fun atom branch point => ENNReal.ofReal
        (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
      (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius)))
      atom (residual atom)).toReal =
    scale ^ Module.finrank ℝ C *
      productProfile hpath presentations first second
        (fun coordinate : U => vectorProfiles coordinate.val.1 coordinate.val.2) radialProfiles
        (scale • projectResidual hpath presentations first second residual) := by
  have phaseDimension : Module.finrank ℝ (PhasePoint d) = 2 * d := by
    change Module.finrank ℝ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = 2 * d
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  rw [maskedResidualProfiles_product_eq hpath presentations first second]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_prod]
  have vectorFactors :
      (∏ coordinate : U, (ENNReal.ofReal
        (scale ^ Module.finrank ℝ (PhasePoint d) *
          vectorProfiles coordinate.val.1 coordinate.val.2
            (scale • (projectResidual hpath presentations first second residual).1 coordinate))).toReal) =
      ∏ coordinate : U, scale ^ (2 * d) *
        vectorProfiles coordinate.val.1 coordinate.val.2
          (scale • (projectResidual hpath presentations first second residual).1 coordinate) := by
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
  exact (productProfile_scaled_eq hpath presentations first second
    (fun coordinate : U => vectorProfiles coordinate.val.1 coordinate.val.2)
    radialProfiles scale (projectResidual hpath presentations first second residual)).symm

/-- The pointwise product identity on the SAME original residual and
incoming printed flux, for every epsilon and every signed-clock state. -/
theorem scaled_maskedProfileFlux_eq_productProfile
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ)
    (radialProfiles : M.Atom → ℝ → ℝ)
    (vectorNonnegative : ∀ atom branch point, 0 ≤ vectorProfiles atom branch point)
    (radialNonnegative : ∀ atom radius, 0 ≤ radialProfiles atom radius)
    (scale : ℝ) (positive : 0 < scale) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (maskedResidualProfiles mask
        (fun atom branch point => ENNReal.ofReal
          (scale ^ Module.finrank ℝ (PhasePoint d) * vectorProfiles atom branch (scale • point)))
        (fun atom radius => ENNReal.ofReal (scale * radialProfiles atom (scale * radius))))
      state).toReal =
    (scale ^ Module.finrank ℝ C *
      productProfile hpath presentations first second
        (fun coordinate : U => vectorProfiles coordinate.val.1 coordinate.val.2) radialProfiles
        (scale • projectResidual hpath presentations first second
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state))) *
      (definition73AllEdgePrintedFluxProduct presentations epsilon state).toReal := by
  rw [definition73AllEdgeProfileFluxProduct_eq, ENNReal.toReal_mul,
    scaled_maskedResidualProfiles_eq_productProfile hpath presentations first second
      vectorProfiles radialProfiles vectorNonnegative radialNonnegative scale positive]

end

end Boltzmann.Molecule.ActualUnionProductProfile
