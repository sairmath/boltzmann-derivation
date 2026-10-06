module

public import Boltzmann.Molecule.Cutting.ToyLayerChainFixedScales

/-!
# Simultaneous fixed scales and actual selected layers for the chain

The chain size is chosen from the upper selection constant alone, before
the lower selection constant and all physical scale parameters. The
existing parameter construction then supplies arbitrarily small epsilon
with the exact real terminal value and recurrences. Both layer choices
are computed from the original candidate sets, in their actual order.

This theorem concerns the existing finite `ExactIsFRepresentative`
predicate and literal incidence counts. It does not assert a physical
trajectory, nonempty physical support, or a counterexample to the full
physical paper statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

attribute [local instance] Classical.propDecidable

local instance : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

/-- One fixed chain works for every subsequent lower selection constant
and every fixed dimension, layer count, time width, Gamma and Cstar. Below
each positive epsilon bound there is an actual existing parameter record
satisfying finite Exact-F, the literal real recurrence, and the deficit
at the successive actual Definition 11.23 choices. In particular, Cstar
is independent of the selection constants C and C'. -/
theorem selected_fixedScales_arbitrarily_small (C : ℝ) (hC : 2 ≤ C) :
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
        ∃ hLower : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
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
            (layers n).toyConnectionCount (orientation n) previous upper lower := by
  obtain ⟨n, hnreal⟩ := exists_nat_gt (max (2 : ℝ) (C ^ 2 * 3))
  have hn : 2 ≤ n := by
    have htwo : (2 : ℝ) < n := (le_max_left _ _).trans_lt hnreal
    exact_mod_cast htwo.le
  have hlarge : C ^ 2 * 3 < (n : ℝ) + 6 := by
    have hbase := (le_max_right (2 : ℝ) (C ^ 2 * 3)).trans_lt hnreal
    linarith
  refine ⟨n, hn, hlarge, ?_⟩
  intro C' hC' d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  dsimp only
  rw [choose_previous n (by omega) hC hlarge, choose_upper n (by omega) hC hlarge]
  obtain ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon, hterminal, hlambda, hprevious, hF, hdeficit⟩ :=
    exactF_fixedScales_arbitrarily_small n (by omega) d L tau hd hL
      Gamma hGamma Cstar hCstar delta hdelta
  refine ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon, hterminal, hlambda, hprevious, hF, full n, cmolecule n, noTwo n hn,
    initial_link_label_set n (by omega), layer_forest n,
    upper_candidates n (by omega) hC hlarge, rfl, rfl,
    lower_candidates n (by omega) hC', lower_candidates_nonempty n (by omega) hC', ?_⟩
  let lower : AtomLayer bounds := ToyLayerSelection.choose
    (ToyLayerSelection.belowUpper bounds.top)
    ((layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top)
    C' ((layers n).toyCrossingCount bounds.bottom)
    (lower_candidates_nonempty n (by omega) hC')
  have hlower : lower = bounds.bottom := choose_lower n (by omega) hC'
  change lower = bounds.bottom ∧
    (layers n).toyExceptionalComponents (orientation n)
      ((layers n).toyMiddleAtoms lower bounds.top)
      ((layers n).linesCrossingAt bounds.bottom) = ∅ ∧
    ((layers n).toyPairedCrossBonds (orientation n) lower bounds.top).card <
      (layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top lower
  rw [hlower]
  exact ⟨rfl, no_exceptional n, hdeficit⟩

end
end Boltzmann.Molecule.ToyLayerChainFixture
