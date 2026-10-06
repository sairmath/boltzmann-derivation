module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPaperRootRealizedSourceTailReindexing
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum

/-!
# Support-only fixed-tail integration for equation (5.37)

This module isolates the fixed-tail `L1` premises needed to integrate the
paper-root realized regular source term by term.  Countability,
integrability, and integrated-norm summability are requested only on the
realized Definition-5.11/subset/placement/complement carrier.

The resulting integral equality is stated for the existing broad regular
source value through its proved equality with the realized series.  It does
not reuse the older broad integral boundary and imposes no analytic
obligation on unsupported retained classes.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## A support-only fixed-tail L1 boundary -/

/-- The exact fixed-tail analytic premises restricted to the realized
regular carrier.  No field ranges over an unsupported broad placement. -/
structure Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ) : Prop where
  /-- Countability only of the realized regular tail carrier. -/
  index_countable : Countable
    (Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
      n (by omega) (sources (s + n) (by omega)))
  /-- Integrability only of realized regular pair terms. -/
  term_integrable : ∀ indexed,
    Integrable
      (definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
        data i family sources z n indexed) volume
  /-- Integrated-norm summability only on the realized regular carrier. -/
  integral_norm_summable : Summable fun indexed ↦
    ∫ tail,
      ‖definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
        data i family sources z n indexed tail‖ ∂volume

namespace Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary

variable {d s : ℕ} {parameters : Definition48Parameters}
  {data : Definition48GrandCanonicalDynamics d parameters}
  {i : Fin parameters.L}
  {family : Definition512CurrentLayerGrandCanonicalPartialRealization data i}
  {sources : Definition536Equation517PhysicalAmbientSourceFamily
    (s := s) data i family}
  {z : Boltzmann.Configuration d s} {n : ℕ}

private theorem tailVolume_sigmaFinite :
    SigmaFinite
      (volume : Measure (Boltzmann.Configuration d n)) := by
  change SigmaFinite (Measure.pi
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
  exact Measure.pi.sigmaFinite
    (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))

/-- The integrated realized regular terms form a genuine summable series. -/
theorem integral_summable
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n) :
    Summable fun indexed :
        Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
          n (by omega) (sources (s + n) (by omega)) ↦
      ∫ tail,
        definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
          data i family sources z n indexed tail ∂volume := by
  letI := boundary.index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.term_integrable
      integral_norm_summable := boundary.integral_norm_summable }
  exact integralBoundary.summable_integral

/-- The broad-typed regular fixed-tail source has a genuine integral, proved
through its exact realized-support presentation. -/
theorem broadSourceTailValue_integrable
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n) :
    Integrable (fun tail ↦
      definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail) volume := by
  letI := boundary.index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.term_integrable
      integral_norm_summable := boundary.integral_norm_summable }
  apply integralBoundary.integrable_tsum.congr
  filter_upwards with tail
  exact
    (definition537PhysicalRegularEquation517SourceTailValue_eq_paperRootRealized
      data i family sources z n tail).symm

/-- The support-only L1 boundary gives the fixed-tail integral reindexing,
with no analytic premise on unsupported broad retained classes. -/
theorem integral_broadSourceTailValue_eq_tsum_integral
    (boundary :
      Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary
        data i family sources z n) :
    (∫ tail,
      definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail ∂volume) =
      ∑' indexed :
          Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
            n (by omega) (sources (s + n) (by omega)),
        ∫ tail,
          definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume := by
  letI := boundary.index_countable
  letI := tailVolume_sigmaFinite (d := d) (n := n)
  let integralBoundary : Definition538IntegralTsumBoundary volume
      (definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
        data i family sources z n) :=
    { term_integrable := boundary.term_integrable
      integral_norm_summable := boundary.integral_norm_summable }
  calc
    (∫ tail,
        definition537PhysicalRegularEquation517SourceTailValue
          data i family sources z n tail ∂volume) =
      ∫ tail,
        ∑' indexed,
          definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
            data i family sources z n indexed tail ∂volume := by
      apply integral_congr_ae
      filter_upwards with tail
      exact
        definition537PhysicalRegularEquation517SourceTailValue_eq_paperRootRealized
          data i family sources z n tail
    _ = _ := integralBoundary.integral_tsum_eq_tsum_integral

end Definition537PhysicalPaperRootRealizedRegularIntegralReindexingBoundary

end

end Boltzmann.HardSphere
