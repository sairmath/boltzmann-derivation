module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateScales
public import Boltzmann.Molecule.InitialLinkFactor

/-!
# The original selected path scales with a strict goodness gap

The path size is fixed before every later scale. Shrinking only the requested
epsilon bound preserves all original parameter identities, source caps,
actual choices and literal counts on the same candidate. The additional gap
is the actual scheduled atom gap because its atom count is 4m+3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

attribute [local instance] Classical.propDecidable

local instance {bounds : LayerBounds} : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

/-- All previously selected finite conclusions hold at one epsilon below
both the given bound and the fixed positive scheduled-reader threshold.
No density or physical collision assumption is used in choosing epsilon. -/
theorem candidate_selected_fixedScales_with_size_and_gap (C : ℝ) (hC : 2 ≤ C) :
    ∃ m : ℕ, ∃ _ : 2 ≤ m, ∃ hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7,
      ∀ (C' : ℝ) (_ : 1 ≤ C')
        (d L : ℕ) (tau : PositiveLayerWidth) (_ : 1 ≤ d) (_ : 2 ≤ L)
        (Gamma : ℕ) (_ : 1 ≤ Gamma) (Cstar : ℝ) (_ : 0 < Cstar)
        (delta : ℝ) (_ : 0 < delta),
      ∃ parameters : Proposition325Parameters, ∃ hLayers : 2 ≤ parameters.L,
        ∃ hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1,
        ∃ hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2,
        parameters.scaleDimension = d ∧ parameters.L = L ∧ parameters.tau = tau ∧
        parameters.Gamma = Gamma ∧ parameters.Cstar = Cstar ∧
        parameters.epsilon < delta ∧
        initialLinkFarFactor d parameters.epsilon < (tau.1 : ℝ) / (4 * (m : ℝ) + 4) ∧
        (parameters.A parameters.L : ℝ) = |Real.log parameters.epsilon| ∧
        (∀ k, k ≤ parameters.L → (parameters.Lambda k : ℝ) =
          (parameters.A k : ℝ) ^ (10 * d)) ∧
        (∀ k, 1 ≤ k → k ≤ parameters.L → (parameters.A (k - 1) : ℝ) =
          (parameters.Lambda k : ℝ) ^ (10 * d)) ∧
        2 * m + 4 ≤ parameters.A 2 ∧
        terminalRoots m ⊆ paperParticleLabelSet (parameters.A 2) ∧
        let M := candidate parameters hLayers m hcap₁ hcap₂
        let previous := ToyLayerSelection.choose Finset.univ M.data.layers.toyCrossingCount C
          (M.definition71Rho : ℝ)
          (candidate_upper_candidates_nonempty parameters hLayers m hcap₁ hcap₂ hC hlarge)
        let upper := ToyLayerSelection.upperSuccessor M.data.layers C (M.definition71Rho : ℝ)
          (candidate_upper_candidates_nonempty parameters hLayers m hcap₁ hcap₂ hC hlarge)
          (candidate_top_threshold parameters hLayers m hcap₁ hcap₂ hlarge)
        MoleculeData.ExactIsFRepresentative
          (parameters.fParameters (terminalLayer parameters hLayers)) M ∧
        M.data.incidence.IsFull ∧ M.data.incidence.IsCMolecule ∧ M.data.incidence.NoTwoOvSegments ∧
        initialLinkLabelSet M = ∅ ∧
        (∀ layer, (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
          (M.data.layers.atomsAt layer)).IsForest) ∧
        M.definition71Rho = 2 * m + 7 ∧
        (M.data.incidence.atomNumber : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        (M.data.incidence.particleLineNumber : ℝ) ≤
          |Real.log parameters.epsilon| ^ parameters.Cstar ∧
        ToyLayerSelection.candidates Finset.univ M.data.layers.toyCrossingCount C
          (M.definition71Rho : ℝ) = {M.data.layers.bounds.bottom} ∧
        previous = M.data.layers.bounds.bottom ∧ upper = M.data.layers.bounds.top ∧
        ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
          (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper)
          C' (M.data.layers.toyCrossingCount previous) = {M.data.layers.bounds.bottom} ∧
        ∃ hLower : (ToyLayerSelection.candidates (ToyLayerSelection.belowUpper upper)
            (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper)
            C' (M.data.layers.toyCrossingCount previous)).Nonempty,
          let lower := ToyLayerSelection.choose (ToyLayerSelection.belowUpper upper)
            (M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper)
            C' (M.data.layers.toyCrossingCount previous) hLower
          lower = M.data.layers.bounds.bottom ∧
          M.data.layers.toyExceptionalComponents M.wellFormed.bondOrientation
            (M.data.layers.toyMiddleAtoms lower upper)
            (M.data.layers.linesCrossingAt previous) = ∅ ∧
          M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower =
            2 * m + 4 ∧
          (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card + 2 ≤
            M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower ∧
          (M.data.layers.toyPairedCrossBonds M.wellFormed.bondOrientation lower upper).card <
            M.data.layers.toyConnectionCount M.wellFormed.bondOrientation previous upper lower := by
  obtain ⟨m, hm, hlarge, hfamily⟩ :=
    candidate_selected_fixedScales_arbitrarily_small_with_size C hC
  refine ⟨m, hm, hlarge, ?_⟩
  intro C' hC' d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  let gap : ℝ := (tau.1 : ℝ) / (4 * (m : ℝ) + 4)
  have htau : (0 : ℝ) < tau.1 := tau.2
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hthreshold : 0 < gap ^ (initialLinkUpsilon d)⁻¹ := Real.rpow_pos_of_pos hgap _
  obtain ⟨parameters, hLayers, hcap₁, hcap₂, hdimension, hheight, hwidth,
      hgamma, hstar, hepsilon, hrest⟩ :=
    hfamily C' hC' d L tau hd hL Gamma hGamma Cstar hCstar
      (min delta (gap ^ (initialLinkUpsilon d)⁻¹)) (lt_min hdelta hthreshold)
  have hfactor : initialLinkFarFactor d parameters.epsilon < gap := by
    have hpower := Real.rpow_lt_rpow parameters.epsilon_positive.le
      (hepsilon.trans_le (min_le_right _ _)) (initialLinkUpsilon_pos d)
    rw [Real.rpow_inv_rpow hgap.le (initialLinkUpsilon_pos d).ne'] at hpower
    exact hpower
  exact ⟨parameters, hLayers, hcap₁, hcap₂, hdimension, hheight, hwidth,
    hgamma, hstar, hepsilon.trans_le (min_le_left _ _), hfactor, hrest⟩

end
end Boltzmann.Molecule.ToyPathSequence
