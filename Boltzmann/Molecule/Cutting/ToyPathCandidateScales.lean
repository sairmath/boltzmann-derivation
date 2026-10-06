module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateSelection
public import Boltzmann.Molecule.Cutting.ToyPathCandidateFixedScales
public import Boltzmann.Molecule.Cutting.ToyPathCandidatePairCount
public import Boltzmann.Molecule.Cutting.ToyPathCandidateNoTwo

/-!
# One actual path candidate with fixed scales and successive layer choices

The path size is chosen from C before every later scale. Only after the
original parameter record and its actual source caps are constructed are
the candidate and both successive Definition 11.23 maxima instantiated.
The paired-bond deficit uses the proved original incidence maps of this
candidate. No claim about physical support or a general Proposition 10.4
closure is made.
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

/-- The actual open middle between physical layers one and two is empty. -/
theorem candidate_middle_empty
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) :
    (candidate parameters hL m hcap₁ hcap₂).data.layers.toyMiddleAtoms
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom
      (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.top = ∅ := by
  ext atom
  simp only [LayerData.mem_toyMiddleAtoms, Finset.notMem_empty, iff_false]
  change ¬ (1 < _ ∧ _ < 2)
  omega

/-- No exceptional component can inhabit the actual empty middle carrier. -/
theorem candidate_no_exceptional
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)
    (orientation : (candidate parameters hL m hcap₁ hcap₂).data.incidence.BondOrientationWellFormed) :
    (candidate parameters hL m hcap₁ hcap₂).data.layers.toyExceptionalComponents orientation
      ((candidate parameters hL m hcap₁ hcap₂).data.layers.toyMiddleAtoms
        (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom
        (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.top)
      ((candidate parameters hL m hcap₁ hcap₂).data.layers.linesCrossingAt
        (candidate parameters hL m hcap₁ hcap₂).data.layers.bounds.bottom) = ∅ := by
  rw [candidate_middle_empty]
  apply Finset.eq_empty_of_forall_notMem
  intro component _
  exact Finset.notMem_empty _ (Quotient.out component).2

/-- The size is fixed from C alone. Every later C', dimension, layer bound,
time width, Gamma, positive real Cstar and epsilon bound then admits the
same-parameter actual candidate with both literal size bounds and the two
original successive choices. The original paired count loses at least two
against its original v-star count at those choices. The outer-label cap is
explicit and is not inferred from the terminal root cardinality three. -/
theorem candidate_selected_fixedScales_arbitrarily_small_with_size (C : ℝ) (hC : 2 ≤ C) :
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
  obtain ⟨m, hmreal⟩ := exists_nat_gt (max (2 : ℝ) (C ^ 2 * 3))
  have hm : 2 ≤ m := by
    have htwo : (2 : ℝ) < m := (le_max_left _ _).trans_lt hmreal
    exact_mod_cast htwo.le
  have hlarge : C ^ 2 * 3 < 2 * (m : ℝ) + 7 := by
    have hbase := (le_max_right (2 : ℝ) (C ^ 2 * 3)).trans_lt hmreal
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨m, hm, hlarge, ?_⟩
  intro C' hC' d L tau hd hL Gamma hGamma Cstar hCstar delta hdelta
  obtain ⟨parameters, hLayers, hcap₁, hcap₂, hdimension, hheight, hwidth, hgamma, hstar,
      hepsilon, hterminal, hlambda, hprevious, hA, hlabels, hF, hsizeA, hsizeL⟩ :=
    candidate_fixedScales_arbitrarily_small_with_size m d L tau hd hL
      Gamma hGamma Cstar hCstar delta hdelta
  refine ⟨parameters, hLayers, hcap₁, hcap₂, hdimension, hheight, hwidth, hgamma, hstar,
    hepsilon, hterminal, hlambda, hprevious, hA, hlabels, ?_⟩
  dsimp only
  rw [candidate_choose_previous parameters hLayers m hcap₁ hcap₂ hC hlarge,
    candidate_choose_upper parameters hLayers m hcap₁ hcap₂ hC hlarge]
  let M := candidate parameters hLayers m hcap₁ hcap₂
  refine ⟨hF, candidate_full parameters hLayers m hcap₁ hcap₂,
    candidate_C parameters hLayers m hcap₁ hcap₂,
    candidate_noTwoOvSegments parameters hLayers m hcap₁ hcap₂ (by omega),
    candidate_initialLinkLabelSet_empty parameters hLayers m hcap₁ hcap₂,
    candidate_layer_forest parameters hLayers m hcap₁ hcap₂ M.wellFormed.bondOrientation,
    candidate_rho_eq parameters hLayers m hcap₁ hcap₂, hsizeA, hsizeL,
    candidate_upper_candidates parameters hLayers m hcap₁ hcap₂ hC hlarge, rfl, rfl,
    candidate_lower_candidates parameters hLayers m hcap₁ hcap₂ M.wellFormed.bondOrientation hC',
    candidate_lower_candidates_nonempty parameters hLayers m hcap₁ hcap₂ M.wellFormed.bondOrientation hC', ?_⟩
  rw [candidate_choose_lower parameters hLayers m hcap₁ hcap₂ M.wellFormed.bondOrientation hC']
  have hcount := candidate_connectionCount_bottom parameters hLayers m hcap₁ hcap₂
    M.wellFormed.bondOrientation
  have hbound := candidate_pairedCrossBonds_add_two_le parameters hLayers m hcap₁ hcap₂
    M.wellFormed.bondOrientation
  refine ⟨rfl, candidate_no_exceptional parameters hLayers m hcap₁ hcap₂ M.wellFormed.bondOrientation,
    hcount, ?_, ?_⟩
  · rw [hcount]
    exact hbound
  · rw [hcount]
    omega

end
end Boltzmann.Molecule.ToyPathSequence
