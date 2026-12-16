module

public import Boltzmann.Molecule.Cutting.ToyLayerChainSelectedScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The selected chain's two literal logarithmic size bounds

Definition 3.6(2), printed page 27, counts original atoms and particle
lines separately. Proposition 7.2, proof part 1 (printed page 63), and
Proposition 10.4(1) bound both by the same logarithmic power.

For the existing chain, a smaller epsilon threshold gives these two
bounds while preserving every earlier selected-layer conclusion. The
chain is chosen before the real exponent and all subsequent scales.
The existing real cap recurrences are reused unchanged. This finite
size statement does not assert a physical realization or good support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

/-- The auxiliary sum counts the original atom and particle-line carriers
using their existing Definition 3.6 cardinalities. -/
theorem atom_particle_count_sum (n : ℕ) :
    (raw n).atomNumber + (raw n).particleLineNumber = 3 * n + 4 := by
  rw [RawIncidence.atomNumber_eq_atomCount,
    RawIncidence.particleLineNumber_eq_lineCount]
  change 2 * n + 1 + (n + 3) = 3 * n + 4
  omega

private theorem le_abs_log_rpow_of_lt_exp
    {B c epsilon : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hepsilon : 0 < epsilon)
    (hsmall : epsilon < Real.exp (-(B ^ c⁻¹))) :
    B ≤ |Real.log epsilon| ^ c := by
  have hlog : Real.log epsilon < -(B ^ c⁻¹) :=
    (Real.log_lt_iff_lt_exp hepsilon).2 hsmall
  have hthreshold : B ^ c⁻¹ ≤ |Real.log epsilon| := by
    calc
      B ^ c⁻¹ ≤ -Real.log epsilon := by linarith
      _ ≤ |Real.log epsilon| := neg_le_abs _
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hB _) hthreshold hc.le
  simpa only [Real.rpow_inv_rpow hB hc.ne'] using hp

/-- The same chain, chosen before all later scales, satisfies both source
size bounds at arbitrarily small epsilon. All exact-F and successive
selected-layer conclusions are retained, with the same positive real
Cstar in both inequalities. No cap or count carrier is redefined. -/
theorem selected_fixedScales_arbitrarily_small_with_size (C : ℝ) (hC : 2 ≤ C) :
    ∃ n : ℕ, ∃ hn : 2 ≤ n, ∃ hlarge : C ^ 2 * 3 < (n : ℝ) + 6,
      ∀ (C' : ℝ) (_ : 1 ≤ C')
        (d L : ℕ) (tau : PositiveLayerWidth) (_ : 1 ≤ d) (_ : 2 ≤ L)
        (Gamma : ℕ) (_ : 1 ≤ Gamma) (Cstar : ℝ) (_ : 0 < Cstar)
        (delta : ℝ) (_ : 0 < delta),
      let previous := ToyLayerSelection.choose Finset.univ (layers n).toyCrossingCount C
        ((labeled n (by omega)).definition71Rho : ℝ)
        (upper_candidates_nonempty n (by omega) hC hlarge)
      let upper := ToyLayerSelection.upperSuccessor (layers n) C
        ((labeled n (by omega)).definition71Rho : ℝ)
        (upper_candidates_nonempty n (by omega) hC hlarge)
        (top_threshold n (by omega) hlarge)
      ∃ parameters : Proposition325Parameters, ∃ hLayers : 2 ≤ parameters.L,
        parameters.scaleDimension = d ∧ parameters.L = L ∧ parameters.tau = tau ∧
        parameters.Gamma = Gamma ∧ parameters.Cstar = Cstar ∧
        parameters.epsilon < delta ∧
        (parameters.A parameters.L : ℝ) = |Real.log parameters.epsilon| ∧
        (∀ k, k ≤ parameters.L → (parameters.Lambda k : ℝ) =
          (parameters.A k : ℝ) ^ (10 * d)) ∧
        (∀ k, 1 ≤ k → k ≤ parameters.L → (parameters.A (k - 1) : ℝ) =
          (parameters.Lambda k : ℝ) ^ (10 * d)) ∧
        MoleculeData.ExactIsFRepresentative
          (parameters.fParameters ⟨2, Finset.mem_Icc.mpr ⟨by omega, hLayers⟩⟩)
          (labeled n (by omega)) ∧
        (raw n).IsFull ∧ (raw n).IsCMolecule ∧ (raw n).NoTwoOvSegments ∧
        initialLinkLabelSet (labeled n (by omega)) = ∅ ∧
        (∀ layer, ((raw n).inducedBondMultigraph (orientation n)
          ((layers n).atomsAt layer)).IsForest) ∧
        ToyLayerSelection.candidates Finset.univ (layers n).toyCrossingCount C
          ((labeled n (by omega)).definition71Rho : ℝ) = {bounds.bottom} ∧
        previous = bounds.bottom ∧ upper = bounds.top ∧
        ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
          ((layers n).toyConnectionCount (orientation n) previous upper)
          C' ((layers n).toyCrossingCount previous) = {bounds.bottom} ∧
        (∃ hLower : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
            ((layers n).toyConnectionCount (orientation n) previous upper)
            C' ((layers n).toyCrossingCount previous)).Nonempty,
          let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
            ((layers n).toyConnectionCount (orientation n) previous upper)
            C' ((layers n).toyCrossingCount previous) hLower
          lower = bounds.bottom ∧
          (layers n).toyExceptionalComponents (orientation n)
            ((layers n).toyMiddleAtoms lower upper)
            ((layers n).linesCrossingAt previous) = ∅ ∧
          ((layers n).toyPairedCrossBonds (orientation n) lower upper).card <
            (layers n).toyConnectionCount (orientation n) previous upper lower) ∧
        ((raw n).atomNumber : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        ((raw n).particleLineNumber : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.Cstar := by
  obtain ⟨n, hn, hlarge, hfamily⟩ := selected_fixedScales_arbitrarily_small C hC
  refine ⟨n, hn, hlarge, ?_⟩
  intro C' hC' d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  dsimp only
  let B : ℝ := ((raw n).atomNumber : ℝ) + ((raw n).particleLineNumber : ℝ)
  have hB : 0 ≤ B := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsmall : 0 < min delta (Real.exp (-(B ^ Cstar⁻¹))) :=
    lt_min hdelta (Real.exp_pos _)
  obtain ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
      hepsilon, hterminal, hlambda, hprevious, hF, hfull, hCmol, hnoTwo,
      hH0, hforests, hupperCandidates, hpreviousChoice, hupperChoice,
      hlowerCandidates, hlower⟩ :=
    hfamily C' hC' d L tau hd hL Gamma hGamma Cstar hCstar
      (min delta (Real.exp (-(B ^ Cstar⁻¹)))) hsmall
  have hsum : B ≤ |Real.log parameters.epsilon| ^ parameters.Cstar := by
    rw [hstar]
    exact le_abs_log_rpow_of_lt_exp hB hCstar parameters.epsilon_positive
      (hepsilon.trans_le (min_le_right _ _))
  refine ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon.trans_le (min_le_left _ _), hterminal, hlambda, hprevious, hF,
    hfull, hCmol, hnoTwo, hH0, hforests, hupperCandidates, hpreviousChoice,
    hupperChoice, hlowerCandidates, hlower, ?_, ?_⟩
  · exact (le_add_of_nonneg_right (Nat.cast_nonneg _) :
      ((raw n).atomNumber : ℝ) ≤ B).trans hsum
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _) :
      ((raw n).particleLineNumber : ℝ) ≤ B).trans hsum

end
end Boltzmann.Molecule.ToyLayerChainFixture
