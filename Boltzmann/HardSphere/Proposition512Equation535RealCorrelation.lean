module

public import Boltzmann.HardSphere.TruncatedCorrelation
public import Boltzmann.Molecule.CumulantFormula

/-!
# The real signed form of equation (5.35)

Equation (5.35) rewrites the nonnegative extended-real truncated correlation
from Definition 4.8 as a real series of signed truncated sector densities.
The bridge is not automatic: it uses the supplied pointwise compatibility
between the positive and signed sector realizations, integrability of every
fixed-root tail slice, and summability of the resulting real factorial
series.

This file introduces exactly those last two analytic hypotheses.  It neither
uses the Penrose expansion from equation (5.17) nor asserts the recurrence
formula in equation (5.33).
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

/-! ## Signed tail terms -/

/-- The signed tail integral displayed in equation (5.35), with the first
`s` coordinates fixed and the final `n` coordinates integrated out. -/
def definition48TruncatedSignedCorrelationTailIntegral
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  ∫ zTail : Boltzmann.Configuration d n,
    definition48TruncatedSignedSectorDensity (data.sector (s + n))
      (data.initial (s + n)) ell
      (Statistical.appendConfiguration z zTail) ∂volume

/-- The signed real `1 / n!` summand in equation (5.35). -/
def definition48TruncatedSignedCorrelationSummand
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) : ℝ :=
  definition48InverseFactorialReal n *
    definition48TruncatedSignedCorrelationTailIntegral data ell s z n

/-! ## Exact analytic boundary -/

/-- The additional analytic input needed to read equation (5.35) as a real
signed identity.

Global integrability of each sector density does not by itself imply
integrability after fixing the first `s` coordinates.  The first field makes
every displayed tail integral genuine.  The second field prevents the real
`tsum` from using its nonsummable fallback value. -/
structure Definition48Equation535RealCorrelationBoundary
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters) : Prop where
  signed_tail_integrable :
    ∀ (ell : Definition48LayerIndex parameters.L) (s : ℕ)
      (z : Boltzmann.Configuration d s) (n : ℕ),
      Integrable fun zTail : Boltzmann.Configuration d n ↦
        definition48TruncatedSignedSectorDensity (data.sector (s + n))
          (data.initial (s + n)) ell
          (Statistical.appendConfiguration z zTail)
  signed_series_summable :
    ∀ (ell : Definition48LayerIndex parameters.L) (s : ℕ)
      (z : Boltzmann.Configuration d s),
      Summable fun n : ℕ ↦
        definition48TruncatedSignedCorrelationSummand data ell s z n

/-- Every signed tail integral in (5.35) is evaluated on an integrable
slice. -/
theorem Definition48Equation535RealCorrelationBoundary.tailIntegrable
    {d : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) :
    Integrable fun zTail : Boltzmann.Configuration d n ↦
      definition48TruncatedSignedSectorDensity (data.sector (s + n))
        (data.initial (s + n)) ell
        (Statistical.appendConfiguration z zTail) :=
  realBoundary.signed_tail_integrable ell s z n

/-- The signed factorial series in (5.35) has its displayed real sum. -/
theorem Definition48Equation535RealCorrelationBoundary.seriesHasSum
    {d : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) :
    HasSum
        (fun n : ℕ ↦
          definition48TruncatedSignedCorrelationSummand data ell s z n)
        (∑' n : ℕ,
          definition48TruncatedSignedCorrelationSummand data ell s z n) :=
  (realBoundary.signed_series_summable ell s z).hasSum

/-! ## Positive-to-signed conversion of one tail term -/

/-- Compatibility makes the signed tail integrand pointwise nonnegative. -/
theorem definition48TruncatedSignedCorrelationTailIntegral_nonnegative
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) :
    0 ≤ definition48TruncatedSignedCorrelationTailIntegral
      data ell s z n := by
  unfold definition48TruncatedSignedCorrelationTailIntegral
  apply integral_nonneg
  intro zTail
  exact
    (compatibility.sectorCompatibility (s + n)).truncatedSigned_nonnegative
      ell (Statistical.appendConfiguration z zTail)

/-- On an integrable slice, the positive `lintegral` is exactly the
`ENNReal.ofReal` image of the corresponding signed tail integral. -/
theorem definition48TruncatedCorrelationTailIntegral_eq_ofReal_signed
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) :
    definition48TruncatedCorrelationTailIntegral data ell s z n =
      ENNReal.ofReal
        (definition48TruncatedSignedCorrelationTailIntegral
          data ell s z n) := by
  symm
  unfold definition48TruncatedSignedCorrelationTailIntegral
  unfold definition48TruncatedCorrelationTailIntegral
  rw [ofReal_integral_eq_lintegral_ofReal
    (realBoundary.tailIntegrable ell s z n)
    (Filter.Eventually.of_forall fun zTail ↦
      (compatibility.sectorCompatibility
        (s + n)).truncatedSigned_nonnegative ell
          (Statistical.appendConfiguration z zTail))]
  apply lintegral_congr
  intro zTail
  have pointwise :=
    (compatibility.sectorCompatibility (s + n)).truncated_pointwise ell
      (Statistical.appendConfiguration z zTail)
  rw [pointwise.2, ENNReal.ofReal_toReal pointwise.1]

/-- The ordinary real value of one positive tail integral is the signed
tail integral printed in (5.35). -/
theorem definition48TruncatedCorrelationTailIntegral_toReal
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) :
    (definition48TruncatedCorrelationTailIntegral data ell s z n).toReal =
      definition48TruncatedSignedCorrelationTailIntegral data ell s z n := by
  rw [definition48TruncatedCorrelationTailIntegral_eq_ofReal_signed
    data compatibility realBoundary ell s z n,
    ENNReal.toReal_ofReal
      (definition48TruncatedSignedCorrelationTailIntegral_nonnegative
        data compatibility ell s z n)]

/-- `ENNReal.ofReal` sends each signed factorial summand back to the exact
positive factorial summand from Definition 4.8. -/
theorem definition48TruncatedCorrelationSummand_eq_ofReal_signed
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) :
    definition48TruncatedCorrelationSummand data ell s z n =
      ENNReal.ofReal
        (definition48TruncatedSignedCorrelationSummand data ell s z n) := by
  unfold definition48TruncatedCorrelationSummand
  unfold definition48TruncatedSignedCorrelationSummand
  change Statistical.inverseFactorial n *
      definition48TruncatedCorrelationTailIntegral data ell s z n =
    ENNReal.ofReal
      ((Statistical.inverseFactorial n).toReal *
        definition48TruncatedSignedCorrelationTailIntegral data ell s z n)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  rw [ENNReal.ofReal_toReal]
  · rw [← definition48TruncatedCorrelationTailIntegral_eq_ofReal_signed
      data compatibility realBoundary ell s z n]
  · simp only [Statistical.inverseFactorial, ENNReal.inv_ne_top]
    exact_mod_cast Nat.factorial_ne_zero n

/-- Every real signed summand in (5.35) is nonnegative.  The name `signed`
records its codomain and compatibility role, not an assertion that negative
values occur for the truncated density. -/
theorem definition48TruncatedSignedCorrelationSummand_nonnegative
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) (n : ℕ) :
    0 ≤ definition48TruncatedSignedCorrelationSummand data ell s z n := by
  unfold definition48TruncatedSignedCorrelationSummand
  exact mul_nonneg ENNReal.toReal_nonneg
    (definition48TruncatedSignedCorrelationTailIntegral_nonnegative
      data compatibility ell s z n)

/-! ## The real-series identity underlying equation (5.35) -/

/-- The positive extended-real series in Definition 4.8 is the
`ENNReal.ofReal` image of the genuine signed real series from (5.35). -/
theorem definition48TruncatedCorrelationSeries_eq_ofReal_signedSeries
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) :
    (∑' n : ℕ, definition48TruncatedCorrelationSummand data ell s z n) =
      ENNReal.ofReal
        (∑' n : ℕ,
          definition48TruncatedSignedCorrelationSummand data ell s z n) := by
  calc
    (∑' n : ℕ,
        definition48TruncatedCorrelationSummand data ell s z n) =
        ∑' n : ℕ,
          ENNReal.ofReal
            (definition48TruncatedSignedCorrelationSummand
              data ell s z n) :=
      tsum_congr fun n ↦
        definition48TruncatedCorrelationSummand_eq_ofReal_signed
          data compatibility realBoundary ell s z n
    _ = ENNReal.ofReal
          (∑' n : ℕ,
            definition48TruncatedSignedCorrelationSummand
              data ell s z n) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (definition48TruncatedSignedCorrelationSummand_nonnegative
          data compatibility ell s z)
        (realBoundary.signed_series_summable ell s z)).symm

/-- The real identity underlying equation (5.35), first using the named
signed factorial summand.  This generic form is valid at every stored layer,
including layer zero; the exact positive-current-layer paper instance is the
`definition48_equation535_currentLayer` theorem below. -/
theorem definition48_equation535_realCorrelation
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) :
    definition48TruncatedCorrelation data boundary analytic ell s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ,
          definition48TruncatedSignedCorrelationSummand data ell s z n := by
  unfold definition48TruncatedCorrelation
  unfold definition48TruncatedCorrelationENNReal
  rw [definition48TruncatedCorrelationSeries_eq_ofReal_signedSeries
    data compatibility realBoundary ell s z]
  rw [ENNReal.toReal_mul,
    definition48_correlationRescaling_toReal parameters.epsilon_positive,
    ENNReal.toReal_ofReal]
  exact tsum_nonneg fun n ↦
    definition48TruncatedSignedCorrelationSummand_nonnegative
      data compatibility ell s z n

/-- The generic real-series identity with the signed tail integral and the
real reciprocal factorial displayed literally. -/
theorem definition48_equation535
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) :
    definition48TruncatedCorrelation data boundary analytic ell s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) *
          ∫ zTail : Boltzmann.Configuration d n,
            definition48TruncatedSignedSectorDensity (data.sector (s + n))
              (data.initial (s + n)) ell
              (Statistical.appendConfiguration z zTail) ∂volume := by
  simpa only [definition48TruncatedSignedCorrelationSummand,
    definition48TruncatedSignedCorrelationTailIntegral,
    definition48InverseFactorialReal_eq] using
      definition48_equation535_realCorrelation data boundary analytic
        compatibility realBoundary ell s z

/-- Equation (5.35) at the positive layer represented by `i`, with the
current truncated transport acting explicitly on the preceding-layer signed
density.  This is the operator spelling printed in the paper. -/
theorem definition48_equation535_currentLayer
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (s : ℕ)
    (z : Boltzmann.Configuration d s) :
    definition48TruncatedCorrelation data boundary analytic
        ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ s z =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) *
          ∫ zTail : Boltzmann.Configuration d n,
            (data.sector (s + n)).truncatedTransport
                (definition48PositiveLayerOfFin i)
                (definition48TruncatedSignedSectorDensity
                  (data.sector (s + n)) (data.initial (s + n))
                  (definition48PreviousLayerOfFin i))
                (Statistical.appendConfiguration z zTail) ∂volume := by
  simpa only [definition48TruncatedSignedSectorDensity_succ] using
    definition48_equation535 data boundary analytic compatibility
      realBoundary ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ s z

/-! ## Literal one-based root coordinates -/

/-- The generic real-series identity evaluated on the paper's one-based root
configuration `z_s`.  The canonical coordinate equivalence sends label `j`
to finite coordinate `j - 1`; the appended tail therefore occupies the final
`n` coordinates exactly as in the paper. -/
theorem definition48_equation535_paperCoordinates
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (ell : Definition48LayerIndex parameters.L) (s : ℕ)
    (z : PaperConfiguration d s) :
    definition48TruncatedCorrelation data boundary analytic ell s
        (paperConfigurationToConfiguration z) =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) *
          ∫ zTail : Boltzmann.Configuration d n,
            definition48TruncatedSignedSectorDensity (data.sector (s + n))
              (data.initial (s + n)) ell
              (Statistical.appendConfiguration
                (paperConfigurationToConfiguration z) zTail) ∂volume :=
  definition48_equation535 data boundary analytic compatibility
    realBoundary ell s (paperConfigurationToConfiguration z)

/-- The literal paper-coordinate form of (5.35), including the current
truncated transport applied to the preceding-layer signed density. -/
theorem definition48_equation535_currentLayer_paperCoordinates
    {d : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (boundary : Definition48GrandCanonicalDecompositionBoundary data)
    (analytic : Definition48CorrelationAnalyticBoundary data boundary)
    (compatibility : Definition48GrandCanonicalPositiveSignedCompatibility data)
    (realBoundary : Definition48Equation535RealCorrelationBoundary data)
    (i : Fin parameters.L) (s : ℕ) (z : PaperConfiguration d s) :
    definition48TruncatedCorrelation data boundary analytic
        ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩ s
        (paperConfigurationToConfiguration z) =
      parameters.epsilon ^ (s * (d - 1)) *
        ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) *
          ∫ zTail : Boltzmann.Configuration d n,
            (data.sector (s + n)).truncatedTransport
                (definition48PositiveLayerOfFin i)
                (definition48TruncatedSignedSectorDensity
                  (data.sector (s + n)) (data.initial (s + n))
                  (definition48PreviousLayerOfFin i))
                (Statistical.appendConfiguration
                  (paperConfigurationToConfiguration z) zTail) ∂volume :=
  definition48_equation535_currentLayer data boundary analytic compatibility
    realBoundary i s (paperConfigurationToConfiguration z)

end

end Boltzmann.HardSphere
