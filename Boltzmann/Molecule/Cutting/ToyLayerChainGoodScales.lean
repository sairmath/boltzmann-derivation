module

public import Boltzmann.Molecule.Cutting.ToyLayerChainSize
public import Boltzmann.Molecule.Cutting.ToyLayerChainGoodness

/-!
# Fixed scales with size bounds and nonempty reader goodness

The chain is chosen from C before all subsequent scales, including Cstar.
A further positive epsilon threshold makes the original initial-link factor
smaller than the fixed chain time gap. The same parameter record then has
all previous exact-F, size, and selected-layer conclusions, together with
all-33 goodness on the existing explicit nonempty chain reader support.

The reader support uses the original chain times and is independent of
epsilon. This statement does not identify it with physical kernel support,
assert collision-compatible phases or a physical trajectory, or prove a
counterexample to the full physical paper statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

private theorem farFactor_le_gap (d : ℕ) {gap epsilon : ℝ}
    (hgap : 0 < gap) (hepsilon : 0 ≤ epsilon)
    (hsmall : epsilon ≤ gap ^ (initialLinkUpsilon d)⁻¹) :
    initialLinkFarFactor d epsilon ≤ gap := by
  have hpower := Real.rpow_le_rpow hepsilon hsmall (initialLinkUpsilon_pos d).le
  rw [Real.rpow_inv_rpow hgap.le (initialLinkUpsilon_pos d).ne'] at hpower
  exact hpower

/-- The original quantified selected-scale package, with its two literal
size bounds unchanged, admits the same epsilon on the fixed nonempty chain
reader support. The supplied d and tau are exactly those stored in the
parameter record; neither the reader nor the chain depends on epsilon. -/
theorem selected_fixedScales_arbitrarily_small_with_size_and_goodness (C : ℝ) (hC : 2 ≤ C) :
    ∃ n : ℕ, ∃ hn : 2 ≤ n, ∃ hlarge : C ^ 2 * 3 < (n : ℝ) + 6,
      ∀ (C' : ℝ) (_ : 1 ≤ C')
        (d L : ℕ) (tau : PositiveLayerWidth) (hd : 1 ≤ d) (_ : 2 ≤ L)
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
        ((raw n).particleLineNumber : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        (chainGoodnessSupport n tau d hd).Nonempty ∧
        (raw n).ToyAllThirtyThreeGood (layers n) d parameters.epsilon
          (chainGoodnessSupport n tau d hd) := by
  obtain ⟨n, hn, hlarge, hfamily⟩ := selected_fixedScales_arbitrarily_small_with_size C hC
  refine ⟨n, hn, hlarge, ?_⟩
  intro C' hC' d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  dsimp only
  let gap : ℝ := (tau.1 : ℝ) / (2 * ((n : ℝ) + 1))
  have htau : (0 : ℝ) < tau.1 := tau.2
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hthreshold : 0 < gap ^ (initialLinkUpsilon d)⁻¹ :=
    Real.rpow_pos_of_pos hgap _
  have hsmall : 0 < min delta (gap ^ (initialLinkUpsilon d)⁻¹) :=
    lt_min hdelta hthreshold
  obtain ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
      hepsilon, hterminal, hlambda, hprevious, hF, hfull, hCmol, hnoTwo,
      hH0, hforests, hupperCandidates, hpreviousChoice, hupperChoice,
      hlowerCandidates, hlower, hatomSize, hlineSize⟩ :=
    hfamily C' hC' d L tau hd hL Gamma hGamma Cstar hCstar
      (min delta (gap ^ (initialLinkUpsilon d)⁻¹)) hsmall
  have hfactor : initialLinkFarFactor d parameters.epsilon ≤ gap :=
    farFactor_le_gap d hgap parameters.epsilon_positive.le
      (hepsilon.le.trans (min_le_right _ _))
  obtain ⟨hsupport, hgood⟩ := chainGoodnessSupport_good n (by omega) tau d hd
    parameters.epsilon hfactor
  exact ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon.trans_le (min_le_left _ _), hterminal, hlambda, hprevious, hF,
    hfull, hCmol, hnoTwo, hH0, hforests, hupperCandidates, hpreviousChoice,
    hupperChoice, hlowerCandidates, hlower, hatomSize, hlineSize, hsupport, hgood⟩

end
end Boltzmann.Molecule.ToyLayerChainFixture
