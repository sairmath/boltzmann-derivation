module

public import Boltzmann.Estimates.Proposition518Equation580IntegratedFixedK
public import Boltzmann.Estimates.Proposition518InitialCloseUnionSpatialDensity

/-!
# Corrected equation-(5.81) candidate from an all-dimensional spatial bound

Printed equation (5.80) on page 55 isolates, for one retained subset `H1`,
the tail configurations that cover every retained position.  The exact
cardinality-slice majorant already bounds its integrated candidate by powers
of the mass in the union of the corresponding closed epsilon-neighborhoods.
The local estimate used in the transition to equation (5.81) on page 56 is
not valid as printed.  This module instead consumes the corrected primitive
all-dimensional close-union estimate and substitutes

```text
epsilon ^ (d - 1/2)
```

for each selected local-mass factor in the cardinality sum.

The dimension `d`, layer count `L`, and finite spatial-density constant
`rho` are fixed before the common positive threshold.  After that threshold
the theorem quantifies the compatible `Proposition325Parameters`, its same
epsilon, tail cardinality, retained subset with `H1.card <= A 0`, full paper
configuration, probability density, and explicit
`AESpatialDensityBound (fun w => f0 w) rho`.  The finite range and unchanged
cutoff retain `n = 0`, `H1 = empty`, and the `m = 0` slice exactly when the
literal cutoff allows that slice.

This is an all-dimensional statement only because the finite primitive
spatial-density boundary is an explicit premise.  It does not derive that
premise from a `Bol`/`B0` bound, concrete Main initial-data assumptions, or a
lattice cover, and it does not remove the lattice-cover obstruction from
other consumers.  No `beta`, `B0`, gradient hypothesis, initial package, or
`LatticeBallsCover` is hidden in the statement.

The conclusion is a corrected auxiliary majorant, not the false inequality
printed as (5.81).  It does not identify the equation-(5.80) candidate with
the complete signed expression in (5.79), construct `H0`, `H1`, a Penrose or
molecule forest, the unsubscripted tensor carrier, an `f^A(0)` realization,
the grand-canonical normalization, or the remaining particle-number series.
It proves neither (5.82), an individual cumulant, Proposition 5.18, a
zero-time correlation bound, nor Theorem 1.  The caller must still choose the
paper hierarchy and provide every displayed compatibility, cap, and
spatial-density premise, together with a probability density carrying its
measurability proof.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- For fixed scales and a finite primitive spatial-density constant, one
positive threshold bounds every later equation-(5.80) paper candidate by the
corrected cardinality sum with one `epsilon^(d-1/2)` factor per selected tail
coordinate. -/
theorem exists_pos_equation580PaperCandidateIntegral_le_correctedLocalFactorCardinalitySum_of_aeSpatialDensityBound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s n : ℕ} (H1 : PaperLabelSubset s),
          H1.1.card ≤ parameters.A 0 →
          ∀ (z : PaperConfiguration d s)
            (f0 : OneParticleProbabilityDensity d),
            AESpatialDensityBound (fun w ↦ f0 w) rho →
            equation580PaperCandidateIntegral
                (n := n) H1 z parameters.epsilon (fun w ↦ f0 w) ≤
              ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
                  3 * initialLinkUpsilon d * (H1.1.card : ℝ) ≤ (m : ℝ)),
                (n.choose m : ℝ≥0∞) *
                  ((ENNReal.ofReal
                      (parameters.epsilon ^ ((d : ℝ) - (1 : ℝ) / 2))) ^ m *
                    ∫⁻ y : Boltzmann.Configuration d (n - m) in
                      Boltzmann.nonoverlapSet d (n - m) parameters.epsilon,
                      productDensity (fun w ↦ f0 w) y ∂volume) := by
  obtain ⟨epsilon0, hepsilon0, hclose⟩ :=
    exists_pos_initialCloseUnion_lintegral_le_rpow_of_A_zero_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon s n H1 hH1 z f0 hrho
  let anchor : ℕ → Boltzmann.Position d := fun label ↦
    if hlabel : label ∈ H1.1 then
      Boltzmann.position
        (restrictPaperConfiguration H1 z ⟨label, hlabel⟩)
    else 0
  have hlocalRaw := hclose parameters hdimension hL hepsilon
    (fun w ↦ f0 w) f0.measurable_toFun hrho H1.1 hH1 anchor
  have hunion :
      (⋃ retainedLabel : Equation580RetainedLabel H1,
          {w : Boltzmann.PhasePoint d |
            dist (Boltzmann.position w) (anchor retainedLabel.1) ≤
              parameters.epsilon}) =
        ⋃ retainedLabel : Equation580RetainedLabel H1,
          {w : Boltzmann.PhasePoint d |
            dist (Boltzmann.position w)
              (Boltzmann.position
                (restrictPaperConfiguration H1 z retainedLabel)) ≤
              parameters.epsilon} := by
    apply Set.iUnion_congr
    intro retainedLabel
    simp only [anchor, dite_eq_left retainedLabel.2]
  have hlocal :
      (∫⁻ w : Boltzmann.PhasePoint d in
          ⋃ retainedLabel : Equation580RetainedLabel H1,
            {w : Boltzmann.PhasePoint d |
              dist (Boltzmann.position w)
                (Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel)) ≤
                parameters.epsilon},
        f0 w ∂volume) ≤
        ENNReal.ofReal
          (parameters.epsilon ^ ((d : ℝ) - (1 : ℝ) / 2)) := by
    rw [← hunion]
    exact hlocalRaw
  calc
    equation580PaperCandidateIntegral
          (n := n) H1 z parameters.epsilon (fun w ↦ f0 w) ≤
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
            3 * initialLinkUpsilon d * (H1.1.card : ℝ) ≤ (m : ℝ)),
          (n.choose m : ℝ≥0∞) *
            ((∫⁻ w : Boltzmann.PhasePoint d in
                ⋃ retainedLabel : Equation580RetainedLabel H1,
                  {w : Boltzmann.PhasePoint d |
                    dist (Boltzmann.position w)
                      (Boltzmann.position
                        (restrictPaperConfiguration H1 z retainedLabel)) ≤
                      parameters.epsilon},
              f0 w ∂volume) ^ m *
              ∫⁻ y : Boltzmann.Configuration d (n - m) in
                Boltzmann.nonoverlapSet d (n - m) parameters.epsilon,
                productDensity (fun w ↦ f0 w) y ∂volume) :=
      equation580PaperCandidateIntegral_le_closeUnionCardinalityMajorant
        H1 z parameters.epsilon (fun w ↦ f0 w) f0.measurable_toFun
    _ ≤ ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * initialLinkUpsilon d * (H1.1.card : ℝ) ≤ (m : ℝ)),
        (n.choose m : ℝ≥0∞) *
          ((ENNReal.ofReal
              (parameters.epsilon ^ ((d : ℝ) - (1 : ℝ) / 2))) ^ m *
            ∫⁻ y : Boltzmann.Configuration d (n - m) in
              Boltzmann.nonoverlapSet d (n - m) parameters.epsilon,
              productDensity (fun w ↦ f0 w) y ∂volume) := by
      apply Finset.sum_le_sum
      intro m hm
      gcongr

end

end Boltzmann.Main
