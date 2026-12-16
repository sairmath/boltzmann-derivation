module

public import Boltzmann.Estimates.Proposition518Equation580IntegratedFixedK
public import Boltzmann.Main.Proposition518InitialCloseUnionFixedScales

/-!
# Corrected local-factor bound for the equation-(5.80) candidate

The first two lines of equation (5.81) on printed page 56 factor each
fixed-subset term from equation (5.80) into selected one-particle neighborhood
masses and a complementary nonoverlap-sector integral. The printed third line
then invokes a local initial-density estimate. This module supplies a
conservative corrected auxiliary at that point: the tracked fixed-scale
`A0` hierarchy bounds the retained cardinality, while the explicit `B0`
initial-data premise bounds every finite closed-neighborhood union by the
factor `epsilon^(d - 1/2)` below one common positive threshold.

The dependency order is explicit. The fixed scalars `d`, `L`, `beta`, and
`B0`, together with their side conditions, precede `epsilon0`. A compatible
parameter record, its epsilon comparison, the retained set and `A 0` cap,
the configuration, the initial-data model, `LatticeBallsCover d`, and the
one-particle probability density all follow the threshold. The current
Euclidean lattice-ball cover is available exactly through dimension four, so
this theorem is conditional and gives no unconditional all-dimensional
Proposition-5.18 conclusion.

The finite statement includes `n = 0` and does not exclude `H1 = empty`.
Whenever the unchanged cutoff admits `m = 0`, its `K = empty` contribution is
retained exactly. The generic natural-number anchor of the close-union theorem
is specialized to the retained configuration positions; on every retained
label the default-zero branch is unreachable. The conclusion deliberately
keeps the scalar as
`(ENNReal.ofReal (epsilon ^ (d - 1/2))) ^ m`; this is not definitionally the
paper's combined exponent. The existing public activity-split algebra bridge
supplies that later scalar composition.

This is not a proof or silent repair of the inequality printed as (5.81). It
bounds only the integrated equation-(5.80) candidate and inherits the
fixed-subset relaxation of selected-selected and selected-complement
nonoverlap constraints. It neither constructs the parameters, retained set,
cover, or initial-data premises nor identifies the candidate with the full
(5.79) integrand or `f_A(0)`. It does not estimate the residual sector, split
the Boltzmann--Grad activity, cancel the partition function, connect to the
factorial tail in (5.82), construct a Penrose or cumulant factor, prove
Proposition 5.18, or establish a zero-time correlation rate.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- The fixed-scale `A0`/`B0` close-union estimate supplies the
corrected local factor in every cardinality slice of the integrated
equation-(5.80) candidate. -/
theorem exists_pos_equation580PaperCandidateIntegral_le_correctedLocalFactorCardinalitySum_fixedScales
    (d L : ℕ) (beta B0 : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hB0 : 0 ≤ B0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s n : ℕ} (H1 : PaperLabelSubset s),
          H1.1.card ≤ parameters.A 0 →
          ∀ (z : PaperConfiguration d s)
            (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
            (_hcov : LatticeBallsCover d)
            (f0 : OneParticleProbabilityDensity d),
            (concreteMainStatementModel gradientBound)
                |>.initialDataAssumptions beta B0 (fun w ↦ f0 w) →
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
    exists_pos_initialCloseUnion_lintegral_le_rpow_of_A_zero_fixedScales
      d L beta B0 hd hbeta hB0
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon s n H1 hH1 z gradientBound hcov
    f0 hinitial
  let anchor : ℕ → Boltzmann.Position d := fun label ↦
    if hlabel : label ∈ H1.1 then
      Boltzmann.position
        (restrictPaperConfiguration H1 z ⟨label, hlabel⟩)
    else 0
  have hlocalRaw := hclose parameters hdimension hL hepsilon H1.1 hH1
    gradientBound hcov f0 hinitial anchor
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
