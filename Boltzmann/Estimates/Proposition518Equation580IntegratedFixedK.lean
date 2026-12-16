module

public import Boltzmann.Estimates.Proposition518Equation580FixedKIntegral

/-!
# Integrated fixed-subset factorization for equation (5.80)

Equation (5.80) on printed page 55 gives a finite candidate sum over subsets
of the literal tail-label interval. Its tracked integrated form is partitioned
exactly by the subset cardinality `m`. The fixed-subset theorem corresponding
to the first-to-second-line step of (5.81) on printed page 56 supplies a common
majorant at each such cardinality. This module combines those two statements.

The result retains the source's real-valued cutoff, the exact binomial factor
`n.choose m`, the closed-neighbor-union mass to the natural power `m`, and
the residual product-density integral on `D_(n-m)^epsilon`. It requires only
measurability of the supplied one-particle density and includes `n = 0`
without an auxiliary case. Whenever the unchanged cutoff admits `m = 0`, the
corresponding `K = empty` term is retained exactly. The bound inherits the
fixed-subset relaxation that discards selected-selected and
selected-complement nonoverlap constraints while retaining nonoverlap on the
residual coordinates.

This remains an honest candidate bound, not an identification or estimate of
the complete equation-(5.79) integrand. It does not estimate the close-union
mass or residual sector, prove or use the printed third-line local estimate in
(5.81), invoke `A0`, `B0`, or `LatticeBallsCover`, identify `f_A(0)`, split
the Boltzmann--Grad activity, cancel the partition function, or connect the
finite sum to the factorial tail in (5.82). It does not construct a Penrose or
cumulant factor, prove Proposition 5.18, or give a zero-time rate. The existing
closed-contact and spatial-position conventions of the candidate are unchanged.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- Summing the fixed-subset factorization by cardinality gives the exact
binomially weighted close-union and residual-sector majorant for the integrated
equation-(5.80) candidate. -/
theorem equation580PaperCandidateIntegral_le_closeUnionCardinalityMajorant
    {d s n : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : Boltzmann.PhasePoint d → ℝ≥0∞)
    (hf₀ : Measurable f₀) :
    equation580PaperCandidateIntegral (n := n) H1 z epsilon f₀ ≤
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * Boltzmann.Molecule.initialLinkUpsilon d *
              (H1.1.card : ℝ) ≤ (m : ℝ)),
        (n.choose m : ℝ≥0∞) *
          ((∫⁻ w : Boltzmann.PhasePoint d in
              ⋃ retainedLabel : Equation580RetainedLabel H1,
                {w : Boltzmann.PhasePoint d |
                  dist (Boltzmann.position w)
                    (Boltzmann.position
                      (restrictPaperConfiguration H1 z retainedLabel)) ≤
                    epsilon},
            f₀ w ∂volume) ^ m *
            ∫⁻ y : Boltzmann.Configuration d (n - m) in
              Boltzmann.nonoverlapSet d (n - m) epsilon,
              productDensity f₀ y ∂volume) := by
  apply equation580PaperCandidateIntegral_le_cardinalityMajorant
    H1 z epsilon f₀ hf₀
  intro m hm K hK
  have hKcard : K.card = m := (Finset.mem_powersetCard.mp hK).2
  rw [← hKcard]
  exact
    equation580PaperCandidateSubsetIntegral_le_closeUnion_pow_mul_residual
      H1 z epsilon f₀ hf₀ K

end

end Boltzmann.Estimates
