module

public import Boltzmann.Molecule.Cutting.ToyPathCandidateFacts
public import Boltzmann.Molecule.Cutting.ToyLayerIntegerScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed original scales and both literal sizes for the path candidate

The path size is fixed before dimension, time width, Gamma, Cstar and the
epsilon bound. The existing integer-log parameter constructor supplies the
same original real recurrences, both source-piece Lambda caps and a literal
outer-label cap. The latter is deliberately stronger than the three-root
cardinality cap needed for exact-F membership. No physical support is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Proposition325Parameters

noncomputable section

/-- The original positive-dimensional recurrences put the terminal cap
below both original caps at each earlier physical index. -/
theorem toy_terminal_le_layer_caps (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension) {k : ℕ} (hk : k ≤ parameters.L) :
    parameters.A parameters.L ≤ parameters.A k ∧
      parameters.A parameters.L ≤ parameters.Lambda k := by
  have hexponent : 10 * parameters.scaleDimension ≠ 0 := by omega
  have hA : parameters.A parameters.L ≤ parameters.A k := by
    induction hk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      have hfirst : parameters.A (k + 1) ≤ parameters.Lambda (k + 1) := by
        rw [parameters.Lambda_eq (k + 1) hk]
        exact Nat.le_self_pow hexponent _
      have hsecond : parameters.Lambda (k + 1) ≤ parameters.A k := by
        have heq := parameters.A_previous_eq (k + 1) (by omega) hk
        simp only [Nat.add_sub_cancel] at heq
        rw [heq]
        exact Nat.le_self_pow hexponent _
      exact ih.trans (hfirst.trans hsecond)
  refine ⟨hA, hA.trans ?_⟩
  rw [parameters.Lambda_eq k hk]
  exact Nat.le_self_pow hexponent _

end
end Boltzmann.Molecule.Proposition325Parameters

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

/-- The two existing Definition 3.6 cardinalities have this auxiliary sum.
Neither source notion of size is replaced by the sum. -/
theorem candidate_atom_particle_count_sum
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2) :
    (candidate parameters hL m hcap₁ hcap₂).data.incidence.atomNumber +
      (candidate parameters hL m hcap₁ hcap₂).data.incidence.particleLineNumber =
        6 * m + 7 := by
  rw [RawIncidence.atomNumber_eq_atomCount, RawIncidence.particleLineNumber_eq_lineCount,
    candidate_atomCount, candidate_lineCount]
  omega

/-- For any fixed path size and subsequent fixed scales, arbitrarily small
epsilon supplies one actual original parameter record and its actual path
candidate. Both original sizes and the unchanged outer labels meet their
source bounds. Exact-F uses the smaller three-root cap as a consequence. -/
theorem candidate_fixedScales_arbitrarily_small_with_size
    (m : ℕ) (d L : ℕ) (tau : PositiveLayerWidth) (hd : 1 ≤ d) (hL : 2 ≤ L)
    (Gamma : ℕ) (hGamma : 1 ≤ Gamma) (Cstar : ℝ) (hCstar : 0 < Cstar)
    (delta : ℝ) (hdelta : 0 < delta) :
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
      MoleculeData.ExactIsFRepresentative
        (parameters.fParameters (terminalLayer parameters hLayers)) M ∧
      (M.data.incidence.atomNumber : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.Cstar ∧
      (M.data.incidence.particleLineNumber : ℝ) ≤
        |Real.log parameters.epsilon| ^ parameters.Cstar := by
  let B : ℝ := (6 * m + 7 : ℕ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  obtain ⟨J, hJ⟩ := exists_nat_gt
    (max (max ((2 * m + 4 : ℕ) : ℝ) (-Real.log delta)) (B ^ Cstar⁻¹))
  have hcapReal : ((2 * m + 4 : ℕ) : ℝ) < J :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hJ
  have hcapNat : 2 * m + 4 ≤ J := by exact_mod_cast hcapReal.le
  have hJpos : 1 ≤ J := by omega
  have hlog : -(J : ℝ) < Real.log delta := by
    have h := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hJ
    linarith
  have hpower : B ≤ (J : ℝ) ^ Cstar := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg hB _)
      (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hJ)) hCstar.le
    simpa only [Real.rpow_inv_rpow hB hCstar.ne'] using hp
  obtain ⟨parameters, hdimension, hheight, hwidth, hgamma, hstar, hepsilon, hterminal⟩ :=
    Proposition325Parameters.toy_exists_ofFixedScales_exp_neg d L tau (by omega)
      Gamma hGamma Cstar hCstar J hJpos
  have hLayers : 2 ≤ parameters.L := by rw [hheight]; exact hL
  have hdim : 1 ≤ parameters.scaleDimension := by rw [hdimension]; exact hd
  have hA : 2 * m + 4 ≤ parameters.A 2 := by
    have h := (parameters.toy_terminal_le_layer_caps hdim hLayers).1
    rw [hterminal] at h
    exact hcapNat.trans h
  have hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1 := by
    have h := (parameters.toy_terminal_le_layer_caps hdim (show 1 ≤ parameters.L by omega)).2
    rw [hterminal] at h
    exact hcapNat.trans h
  have hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2 := by
    have h := (parameters.toy_terminal_le_layer_caps hdim hLayers).2
    rw [hterminal] at h
    exact hcapNat.trans h
  have hlabels : terminalRoots m ⊆ paperParticleLabelSet (parameters.A 2) := by
    intro label hlabel
    simp only [terminalRoots, Finset.mem_insert, Finset.mem_singleton] at hlabel
    simp only [paperParticleLabelSet, Finset.mem_Icc]
    rcases hlabel with rfl | rfl | rfl <;> omega
  have hterminalReal := parameters.toy_A_terminal_cast_eq_log_of_epsilon_exp_neg hepsilon
  have hsum : B ≤ |Real.log parameters.epsilon| ^ parameters.Cstar := by
    rw [← hterminalReal, hterminal, hstar]
    exact hpower
  refine ⟨parameters, hLayers, hcap₁, hcap₂,
    hdimension, hheight, hwidth, hgamma, hstar, ?_, hterminalReal, ?_, ?_,
    hA, hlabels, candidate_exactF parameters hLayers m hcap₁ hcap₂ (by omega), ?_, ?_⟩
  · rw [hepsilon]
    exact (Real.lt_log_iff_exp_lt hdelta).mp hlog
  · intro k hk
    simpa only [hdimension] using parameters.toy_Lambda_cast_eq k hk
  · intro k hone hk
    simpa only [hdimension] using parameters.toy_A_previous_cast_eq k hone hk
  · apply le_trans _ hsum
    have hc := candidate_atom_particle_count_sum parameters hLayers m hcap₁ hcap₂
    dsimp only [B]
    exact_mod_cast (show (candidate parameters hLayers m hcap₁ hcap₂).data.incidence.atomNumber ≤
      6 * m + 7 by omega)
  · apply le_trans _ hsum
    have hc := candidate_atom_particle_count_sum parameters hLayers m hcap₁ hcap₂
    dsimp only [B]
    exact_mod_cast (show (candidate parameters hLayers m hcap₁ hcap₂).data.incidence.particleLineNumber ≤
      6 * m + 7 by omega)

end
end Boltzmann.Molecule.ToyPathSequence
