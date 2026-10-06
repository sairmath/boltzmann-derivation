module

public import Boltzmann.HardSphere.Section5ActualPossibleOverlapProduct
public import Boltzmann.HardSphere.Section5GeometricComponentFiniteFibers

/-!
# The existing Penrose expansion inside the actual geometric operator

Use the ORIGINAL possible-overlap graph and the already proved equation
(5.24). Every component indicator, selected-edge event, forest sign and
AL(F) factor is retained. Global null images transfer the actual E-product
identity to output fibers. Their proved finiteness justifies moving the
finite signed forest sum through the literal raw operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) (s_le_N : s ≤ N) (two : 2 ≤ Lambda)

/-- The ORIGINAL signed forest term: all component BODY indicators,
the forest sign, every selected actual interaction and every original
AL(F) complementary factor. No factor is replaced by a free multiplier. -/
def actualPenroseForestWeight (forest : Definition510SelectionForest base s_le_N Lambda)
    (initial : Definition51FullConfiguration d N) : ℝ :=
  actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau initial *
    (((-1 : ℝ) ^ forest.1.card * ∏ overlap ∈ forest.1,
      definition57PropositionIndicator
        (PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial)) *
      allowedNoninteractionMultiplier base hd positive Lambda Gamma tau.1 s_le_N two forest initial)

/-- Existing equation (5.24) on the SAME actual possible-overlap events,
with every original component indicator and AL(F) multiplier retained. -/
theorem actualPossibleOverlapWeight_eq_PenroseSum (initial : Definition51FullConfiguration d N) :
    actualPossibleOverlapWeight base hd positive Lambda Gamma tau initial =
      ∑ forest ∈ ((definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range (definition510PossibleOverlapSet base)),
        actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial := by
  unfold actualPossibleOverlapWeight possibleOverlapNoninteractionFactor
  rw [definition510Equation524 base s_le_N Lambda two, Finset.mul_sum]
  rfl

/-- The FULL actual (5.6) component-edge weight has the original signed
Penrose forest expansion on one original input conull set. -/
theorem ae_actualComponentEdgeWeight_eq_PenroseSum :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualComponentEdgeWeight hd positive Lambda Gamma tau
          (definition55CanonicalIndexedComponentFamily base) initial =
        ∑ forest ∈ ((definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range (definition510PossibleOverlapSet base)),
          actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial := by
  filter_upwards [ae_actualComponentEdgeWeight_eq_possibleOverlapWeight base hd positive Lambda Gamma tau]
    with initial weight
  exact weight.trans (actualPossibleOverlapWeight_eq_PenroseSum base hd positive Lambda Gamma tau s_le_N two initial)

/-- Each genuine signed forest term in the actual prescribed component
product operator, retaining its complete original raw preimage fiber. -/
def actualPenroseForestOperator (forest : Definition510SelectionForest base s_le_N Lambda)
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) : ℝ :=
  ∑' initial : {initial // componentGeometricProductFlow hd positive tau
      (definition55CanonicalIndexedComponentFamily base) tau.1 initial = output},
    actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial.1 * density initial.1

/-- On ONE output conull set before ALL real densities, the complete
actual geometric component-edge operator equals its ORIGINAL finite signed
Penrose forest sum. Every forest term is absolutely summable on its raw
fiber by proved finiteness, with no integrability or summability premise. -/
theorem ae_geometricEdgeOperator_eq_PenroseSum :
    let product := componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∀ forest : Definition510SelectionForest base s_le_N Lambda,
          Summable (fun initial : {initial // product initial = output} =>
            |actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial.1 * density initial.1|)) ∧
        (∑' initial : {initial // product initial = output},
          actualComponentEdgeWeight hd positive Lambda Gamma tau
            (definition55CanonicalIndexedComponentFamily base) initial.1 * density initial.1) =
          ∑ forest ∈ ((definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range (definition510PossibleOverlapSet base)),
            actualPenroseForestOperator base hd positive Lambda Gamma tau s_le_N two forest density output := by
  dsimp only
  let family := definition55CanonicalIndexedComponentFamily base
  let product := componentGeometricProductFlow hd positive tau family tau.1
  let forests := (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range (definition510PossibleOverlapSet base)
  let good (initial : Definition51FullConfiguration d N) :=
    actualComponentEdgeWeight hd positive Lambda Gamma tau family initial =
      ∑ forest ∈ forests, actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial
  have null : volume {initial | ¬ good initial} = 0 :=
    ae_iff.mp (ae_actualComponentEdgeWeight_eq_PenroseSum base hd positive Lambda Gamma tau s_le_N two)
  have imageNull : volume (product '' {initial | ¬ good initial}) = 0 :=
    volume_componentGeometricProduct_image_eq_zero hd positive tau family tau.1 _ null
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  letI : Finite {initial // product initial = output} :=
    (finite_componentGeometricProduct_fiber hd positive tau family tau.1 output).to_subtype
  intro density
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  calc
    _ = ∑' initial : {initial // product initial = output},
        ∑ forest ∈ forests,
          actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial.1 * density initial.1 := by
      apply tsum_congr
      intro initial
      have supported : good initial.1 := by
        by_contra absent
        exact outside ⟨initial.1, absent, initial.2⟩
      rw [supported, Finset.sum_mul]
    _ = _ := componentGeometricProduct_tsum_finset_sum hd positive tau family forests tau.1
      (fun forest initial => actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial *
        density initial) output

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
