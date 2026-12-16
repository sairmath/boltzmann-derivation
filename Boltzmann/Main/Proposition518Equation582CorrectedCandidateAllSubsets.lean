module

public import Boltzmann.Estimates.Proposition518Equation580EmptyCandidate
public import Boltzmann.Main.Proposition518Equation582CorrectedCandidateThreshold

/-!
# Corrected candidate threshold for all retained subsets

The nonempty corrected candidate endpoint combines the equation-(5.80)
candidate on printed page 55, the conservative corrected auxiliary around
(5.81), and the nonempty factorial-tail estimate associated with (5.82) on
printed page 56.  Its only retained-set omission is the empty subset.  The
empty-candidate representation proves instead that the complete
grand-canonical weighted auxiliary candidate is exactly one.  Since its
right-hand power also becomes one when `H1.card = 0`, a case split closes the
candidate inequality for every retained subset satisfying the existing
`A 0` cap.

The positive `epsilon0` here is exactly the threshold supplied by the
nonempty endpoint.  No additional empty-branch threshold is taken: the empty
normalization holds for every positive parameter epsilon.  Thus `d`, `L`,
`beta`, and `B0` and their side conditions precede one threshold, while the
compatible parameter record and its same epsilon, retained subset,
configuration, gradient predicate, lattice cover, normalized density, and
initial-data premise all remain later quantifiers.

“All retained subsets” removes only the nonemptiness premise.  The natural
cardinality cap `H1.card ≤ parameters.A 0`, compatible fixed-scale parameter
record, `LatticeBallsCover d`, and concrete initial-data package remain
explicit.  The current lattice cover is available exactly through dimension
four, so this remains a conditional result rather than an all-dimensional
one.  In the empty proof branch the cover and initial-data premises are not
needed, but they are retained in the common theorem interface.

The empty case bypasses the printed `k = 0` factorial-tail route; it does not
repair or validate that printed tail estimate.  This theorem still concerns
only the library's corrected integrated candidate.  It does not identify it
with the full expression in (5.79) or with `f_A(0)`, construct any of the
parameter, cover, subset, configuration, or initial-data inputs, or prove the
missing external-factor, Penrose, forest, cumulant, sign, or
pointwise-to-correlation steps.  Consequently it proves neither Proposition
5.18 nor the zero-time correlation bound or the full Theorem 1 conclusion.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- One fixed-scale threshold controls the corrected grand-canonical weighted
equation-(5.80) candidate for every retained subset below the `A 0` cap. -/
theorem exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_fixedScales
    (d L : ℕ) (beta B0 : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (hB0 : 0 ≤ B0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ} (H1 : PaperLabelSubset s),
          H1.1.card ≤ parameters.A 0 →
          ∀ (z : PaperConfiguration d s)
            (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
            (_hcov : LatticeBallsCover d)
            (f0 : OneParticleProbabilityDensity d),
            (concreteMainStatementModel gradientBound)
                |>.initialDataAssumptions beta B0 (fun w ↦ f0 w) →
            (grandCanonicalPartitionFunction d parameters.epsilon f0)⁻¹ *
                (∑' n : ℕ,
                  inverseFactorial n *
                    (boltzmannGradActivity d parameters.epsilon ^ n *
                      equation580PaperCandidateIntegral
                        (n := n) H1 z parameters.epsilon
                          (fun w ↦ f0 w))) ≤
              ENNReal.ofReal
                (parameters.epsilon ^
                  (initialLinkUpsilon d * (H1.1.card : ℝ))) := by
  obtain ⟨epsilon0, hepsilon0, hnonempty⟩ :=
    exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_nonempty_fixedScales
      d L beta B0 hd hbeta hB0
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon s H1 hH1 z gradientBound hcov
    f0 hinitial
  by_cases hH1nonempty : H1.1.Nonempty
  · exact hnonempty parameters hdimension hL hepsilon H1 hH1
      (Finset.card_pos.mpr hH1nonempty) z gradientBound hcov f0 hinitial
  · have hH1empty : H1.1 = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hH1nonempty
    rw [grandCanonicalWeightedEquation580PaperCandidateSeries_eq_one_of_empty
      parameters.epsilon_positive f0 H1 hH1empty z]
    simp [hH1empty]

end

end Boltzmann.Main
