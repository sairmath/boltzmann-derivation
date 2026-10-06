module

public import Boltzmann.Estimates.Proposition518Equation580EmptyCandidate
public import Boltzmann.Main.Proposition518Equation582CorrectedCandidateSpatialDensityThreshold

/-!
# All-dimensional corrected candidate threshold for every retained subset

The nonempty endpoint combines the integrated equation-(5.80) candidate on
printed page 55 with the conservative corrected auxiliary route around
printed equation (5.81) and the factorial-tail estimate associated with
equation (5.82) on printed page 56.  It assumes directly a fixed finite
`AESpatialDensityBound`, so its local-mass input is available in every
dimension covered by the paper.  Its only retained-set omission is the empty
subset.

For an empty retained set, the exact candidate normalization instead proves
that the complete grand-canonical weighted equation-(5.80) series is one.
The target power is also one because `H1.card = 0`.  A case split therefore
extends the same nonempty threshold to every retained subset satisfying the
`A 0` cap.  No additional threshold is taken for the empty branch, and the
outer `n = 0` sector remains present in the exact normalization.

The empty case bypasses rather than repairs the literal `k = 0`
factorial-tail step printed near equation (5.82), and this endpoint does not
prove the full printed equation (5.82).  Existing `B0`- and lattice-cover-
conditional endpoints are unchanged.

The quantifier order keeps `d`, `L`, and the finite primitive density constant
`rho`, together with `2 <= d` and `rho != top`, before one positive threshold.
A later compatible parameter record supplies the same positive epsilon to the
candidate, activity, partition function, and final power.  The retained
subset and its `A 0` cap, configuration, normalized density, and explicit
`AESpatialDensityBound` all remain later quantifiers.

This endpoint is all-dimensional only conditional on the supplied finite
spatial-density boundary.  It neither derives that boundary from a `Bol`/`B0`
estimate nor constructs the density or any other input.  It avoids the
dimension-limited lattice-cover route rather than repairing it.

The result concerns only the library's corrected integrated equation-(5.80)
candidate.  It does not validate printed equation (5.81), identify the
candidate with the complete signed expression in (5.79), or select `H`, `H0`,
`H1`, `L1`, or `L2`.  It supplies no Penrose or molecule forest, external
factor, cumulant, sign, cancellation, tensor-representation, or
pointwise-to-correlation bridge.  Consequently it does not prove Proposition
5.18, the zero-time correlation bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Estimates Boltzmann.Kinetic Boltzmann.Molecule
  Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

/-- For fixed scales and a finite primitive spatial-density constant, one
positive threshold bounds the corrected grand-canonical weighted
equation-(5.80) candidate series for every retained subset below the `A 0`
cap. -/
theorem exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_aeSpatialDensityBound_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞)
    (hd : 2 ≤ d) (hrho_top : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ {s : ℕ} (H1 : PaperLabelSubset s),
          H1.1.card ≤ parameters.A 0 →
          ∀ (z : PaperConfiguration d s)
            (f0 : OneParticleProbabilityDensity d),
            AESpatialDensityBound (fun w ↦ f0 w) rho →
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
    exists_pos_grandCanonicalWeightedEquation580PaperCandidateSeries_le_rpow_of_nonempty_of_aeSpatialDensityBound_fixedScales
      d L rho hd hrho_top
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro parameters hdimension hL hepsilon s H1 hH1 z f0 hrho
  by_cases hH1nonempty : H1.1.Nonempty
  · exact hnonempty parameters hdimension hL hepsilon H1 hH1
      (Finset.card_pos.mpr hH1nonempty) z f0 hrho
  · have hH1empty : H1.1 = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hH1nonempty
    rw [grandCanonicalWeightedEquation580PaperCandidateSeries_eq_one_of_empty
      parameters.epsilon_positive f0 H1 hH1empty z]
    simp [hH1empty]

end

end Boltzmann.Main
