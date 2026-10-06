module

public import Boltzmann.Molecule.Cutting.ToyLayerChainRecollision
public import Boltzmann.Molecule.Cutting.ToyLayerChainCoverage
public import Boltzmann.Molecule.Cutting.ToyLayerIntegerScales

/-!
# Fixed-scale numerical caps for the literal chain diagnostic

The recollision cap can be fixed before the chain size. The other actual
finite bounds can be met by a sufficiently large terminal cap in the
existing equation-(1.32) recurrence. This is a numerical source-interface
result, not a physical trajectory or support realization.

The existing natural-cap constructor is reused. Any identification with
the paper's real recurrence must retain its terminal floor convention;
the integer-log specialization below avoids rounding a real value before
taking powers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Proposition325Parameters

noncomputable section

private theorem toy_terminal_le_A (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension) {k : ℕ} (hk : k ≤ parameters.L) :
    parameters.A parameters.L ≤ parameters.A k := by
  have hexponent : 10 * parameters.scaleDimension ≠ 0 := by omega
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

private theorem toy_terminal_le_Lambda (parameters : Proposition325Parameters)
    (hd : 1 ≤ parameters.scaleDimension) {k : ℕ} (hk : k ≤ parameters.L) :
    parameters.A parameters.L ≤ parameters.Lambda k := by
  apply (toy_terminal_le_A parameters hd hk).trans
  rw [parameters.Lambda_eq k hk]
  exact Nat.le_self_pow (by omega) _

end
end Boltzmann.Molecule.Proposition325Parameters

namespace Boltzmann.Molecule.ToyLayerChainFixture

noncomputable section

/-- For a fixed chain and any preassigned recollision cap, a large enough
terminal cap suffices in every existing fixed-scale parameter record. The
threshold precedes the parameter record, dimension and layer bound. -/
theorem exactF_of_large_terminal_cap (n : ℕ) (hn : 0 < n) :
    ∃ B : ℕ, ∀ (parameters : Proposition325Parameters)
      (_ : 1 ≤ parameters.scaleDimension) (hL : 2 ≤ parameters.L),
      B ≤ parameters.A parameters.L →
      MoleculeData.ExactIsFRepresentative
        (parameters.fParameters ⟨2, Finset.mem_Icc.mpr ⟨by omega, hL⟩⟩)
        (labeled n hn) := by
  classical
  obtain ⟨old, hF⟩ := exactF_parameters_exist n hn
  let f : AtomLayer bounds → ℕ := fun layer => max (old.particleCap layer.1) (old.clusterCap layer.1)
  refine ⟨Finset.univ.sup f, ?_⟩
  intro parameters hd hL hB
  refine ⟨rfl, rfl, hF.2.2.1, ?_, hF.2.2.2.2.1,
    hF.2.2.2.2.2.1, hF.2.2.2.2.2.2⟩
  intro layer
  have hindex : layer.1 ≤ parameters.L := by
    have hbound := (Finset.mem_Icc.mp layer.2).2
    change layer.1 ≤ 2 at hbound
    omega
  have hbound : f layer ≤ parameters.A parameters.L :=
    (Finset.le_sup (Finset.mem_univ layer)).trans hB
  have hparticle : old.particleCap layer.1 ≤ parameters.A layer.1 :=
    (le_max_left _ _).trans (hbound.trans
      (Proposition325Parameters.toy_terminal_le_A parameters hd hindex))
  have hcluster : old.clusterCap layer.1 ≤ parameters.Lambda layer.1 :=
    (le_max_right _ _).trans (hbound.trans
      (Proposition325Parameters.toy_terminal_le_Lambda parameters hd hindex))
  have hA := hF.2.2.2.1 layer
  refine ⟨hA.1.trans hparticle, ?_, ?_⟩
  · intro component
    exact (hA.2.1 component).trans_le hcluster
  · intro cluster
    refine ⟨(hA.2.2 cluster).1.trans hcluster, ?_⟩
    change (moleculeData n).exactLayerClusterRecollisionNumber (wellFormed n hn) layer cluster ≤
      (parameters.Gamma : ℤ)
    rw [exact_cluster_recollision_zero n hn layer cluster]
    exact Nat.cast_nonneg _

/-- Fix dimension, layer count, time width, Gamma and Cstar before choosing
epsilon. Below every positive epsilon bound there is an actual existing
parameter record for this fixed chain, whose real terminal value and both
real cap recurrences are exact. The original paired-bond deficit persists.
This closes only the numerical-parameter issue; no physical support or
trajectory is asserted. -/
theorem exactF_fixedScales_arbitrarily_small
    (n : ℕ) (hn : 0 < n) (d L : ℕ) (tau : PositiveLayerWidth)
    (hd : 1 ≤ d) (hL : 2 ≤ L) (Gamma : ℕ) (hGamma : 1 ≤ Gamma)
    (Cstar : ℝ) (hCstar : 0 < Cstar) (delta : ℝ) (hdelta : 0 < delta) :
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
        (labeled n hn) ∧
      ((layers n).toyPairedCrossBonds (orientation n) bounds.bottom bounds.top).card <
        (layers n).toyConnectionCount (orientation n) bounds.bottom bounds.top bounds.bottom := by
  obtain ⟨B, hB⟩ := exactF_of_large_terminal_cap n hn
  obtain ⟨N, hN⟩ := exists_nat_gt (max (B : ℝ) (-Real.log delta))
  have hBNreal : (B : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hBN : B ≤ N := by exact_mod_cast hBNreal.le
  have hNpos : 1 ≤ N := by
    have hpositive : (0 : ℝ) < N := lt_of_le_of_lt (Nat.cast_nonneg B) hBNreal
    have : 0 < N := by exact_mod_cast hpositive
    omega
  have hnegative : -(N : ℝ) < Real.log delta := by
    have hlog := lt_of_le_of_lt (le_max_right _ _) hN
    linarith
  obtain ⟨parameters, hdimension, hheight, hwidth, hgamma, hstar, hepsilon, hterminal⟩ :=
    Proposition325Parameters.toy_exists_ofFixedScales_exp_neg d L tau (by omega)
      Gamma hGamma Cstar hCstar N hNpos
  have hLayers : 2 ≤ parameters.L := by rw [hheight]; exact hL
  have hF := hB parameters (by rw [hdimension]; exact hd) hLayers
    (by rw [hterminal]; exact hBN)
  refine ⟨parameters, hLayers, hdimension, hheight, hwidth, hgamma, hstar, ?_,
    parameters.toy_A_terminal_cast_eq_log_of_epsilon_exp_neg hepsilon, ?_, ?_, hF,
    paired_count_lt_v n hn⟩
  · rw [hepsilon]
    exact (Real.lt_log_iff_exp_lt hdelta).mp hnegative
  · intro k hk
    simpa only [hdimension] using parameters.toy_Lambda_cast_eq k hk
  · intro k hone hk
    simpa only [hdimension] using parameters.toy_A_previous_cast_eq k hone hk

end
end Boltzmann.Molecule.ToyLayerChainFixture
