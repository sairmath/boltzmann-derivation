module

public import Boltzmann.Estimates.Proposition72NaturalCapLogarithmicBounds
public import Boltzmann.Molecule.InitialGainErrorRepresentative

/-!
# Actual carrier bounds for corrected regular and bounded error sources

The author-corrected bottom support does not change the layer carrier
estimates. This module reads A, B and C directly from the corrected predicates,
including the retained top caps of the error source. The original natural
caps then supply the existing logarithmic size exponent. These are the
actual line and atom inputs of the Section 6 complete physical-code reader;
no old clause D or identification with real recurrences is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainSourceSize

open Classical Boltzmann.Molecule Boltzmann.HardSphere
noncomputable section

private theorem raw_bounds
    (parameters : MoleculeData.Definition320Parameters) (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (highest : M.data.layers.bounds.ellHi = parameters.ell)
    (lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (bounded : ∀ layer : AtomLayer M.data.layers.bounds,
      ExactLayerCarrierBounded M.data M.wellFormed layer
        (parameters.particleCap layer.1) (parameters.clusterCap layer.1)
        parameters.recollisionCap)
    (roots : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed layer) :
    M.data.incidence.lineCount ≤ parameters.exactFLineBound ∧
      M.data.incidence.atomCount ≤ parameters.exactFAtomBound := by
  constructor
  · calc
      M.data.incidence.lineCount ≤
          ∑ layer : AtomLayer M.data.layers.bounds,
            (M.data.layers.linesOccurringAt layer).card :=
        M.data.layers.lineCount_le_sum_card_linesOccurringAt_of_allParticleLines lifespans
      _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 :=
        Finset.sum_le_sum fun layer _ =>
          card_linesOccurringAt_le_of_bounded M.data M.wellFormed layer
            (bounded layer) (roots layer)
      _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          parameters.particleCap k * parameters.clusterCap k ^ 2 :=
        LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
          (fun k => parameters.particleCap k * parameters.clusterCap k ^ 2)
      _ = parameters.exactFLineBound := by
        unfold MoleculeData.Definition320Parameters.exactFLineBound
        rw [lowest, highest]
  · calc
      M.data.incidence.atomCount =
          ∑ layer : AtomLayer M.data.layers.bounds, (M.data.layers.atomsAt layer).card :=
        M.data.atomCount_eq_sum_card_atomsAt
      _ ≤ ∑ layer : AtomLayer M.data.layers.bounds,
          (parameters.particleCap layer.1 * parameters.clusterCap layer.1 ^ 2 *
            (1 + parameters.recollisionCap) +
            parameters.particleCap layer.1 * parameters.clusterCap layer.1) :=
        Finset.sum_le_sum fun layer _ =>
          card_atomsAt_le_of_bounded M layer (bounded layer) (roots layer) (forests layer)
      _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
          (parameters.particleCap k * parameters.clusterCap k ^ 2 *
            (1 + parameters.recollisionCap) +
            parameters.particleCap k * parameters.clusterCap k) :=
        LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds
          (fun k => parameters.particleCap k * parameters.clusterCap k ^ 2 *
            (1 + parameters.recollisionCap) +
            parameters.particleCap k * parameters.clusterCap k)
      _ = parameters.exactFAtomBound := by
        unfold MoleculeData.Definition320Parameters.exactFAtomBound
        rw [lowest, highest]

/-- Actual regular sources have the same complete raw carrier caps. -/
theorem regular_rawBounds (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (decorated : InitialGainMolecule)
    (member : decorated.ExactIsFRepresentative (parameters.fParameters ell)) :
    decorated.molecule.data.incidence.lineCount ≤ (parameters.fParameters ell).exactFLineBound ∧
      decorated.molecule.data.incidence.atomCount ≤ (parameters.fParameters ell).exactFAtomBound :=
  raw_bounds (parameters.fParameters ell) decorated.molecule
    member.1 member.2.1 member.2.2.1
    (fun layer => exactLayerCarrierBounded_of_clauseA (parameters.fParameters ell)
      decorated.molecule.data decorated.molecule.wellFormed layer (member.2.2.2.1 layer))
    member.2.2.2.2.1 member.2.2.2.2.2.1.1

private theorem error_layer_bounded
    (parameters : MoleculeData.Definition320Parameters) (decorated : InitialGainMolecule)
    (member : decorated.ExactIsFErrorRepresentativeBounded parameters)
    (layer : AtomLayer decorated.molecule.data.layers.bounds) :
    ExactLayerCarrierBounded decorated.molecule.data decorated.molecule.wellFormed layer
      (parameters.particleCap layer.1) (parameters.clusterCap layer.1)
      parameters.recollisionCap := by
  by_cases below : layer.1 < parameters.ell
  · exact exactLayerCarrierBounded_of_clauseA parameters decorated.molecule.data
      decorated.molecule.wellFormed layer (member.1.2.2.2.1 layer below)
  · have upper := (Finset.mem_Icc.mp layer.2).2
    have highest : decorated.molecule.data.layers.bounds.ellHi = parameters.ell := member.1.2.1
    have value : layer.1 = parameters.ell := by omega
    have top : layer = decorated.molecule.data.layers.bounds.top :=
      Subtype.ext (show layer.1 = decorated.molecule.data.layers.bounds.ellHi by omega)
    rw [value, top]
    exact ⟨member.2.1, member.1.2.2.2.2.1.1, member.2.2⟩

/-- Actual bounded error sources retain the complete raw caps at their
exceptional top as well as every lower layer. -/
theorem boundedError_rawBounds (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (decorated : InitialGainMolecule)
    (member : decorated.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) :
    decorated.molecule.data.incidence.lineCount ≤ (parameters.fParameters ell).exactFLineBound ∧
      decorated.molecule.data.incidence.atomCount ≤ (parameters.fParameters ell).exactFAtomBound :=
  raw_bounds (parameters.fParameters ell) decorated.molecule
    member.1.1 member.1.2.1 member.1.2.2.1
    (error_layer_bounded (parameters.fParameters ell) decorated member)
    member.1.2.2.2.2.2.1 member.1.2.2.2.2.2.2.1.1

private theorem lineCap_le_atomCap (parameters : MoleculeData.Definition320Parameters) :
    parameters.exactFLineBound ≤ parameters.exactFAtomBound := by
  unfold MoleculeData.Definition320Parameters.exactFLineBound
    MoleculeData.Definition320Parameters.exactFAtomBound
  apply Finset.sum_le_sum
  intro k _
  exact (Nat.le_mul_of_pos_right
    (parameters.particleCap k * parameters.clusterCap k ^ 2)
    (show 0 < 1 + parameters.recollisionCap by omega)).trans (Nat.le_add_right _ _)

/-- The two original uniform caps have the same previously fixed logarithmic
exponent. This supplies the common code line cap and all actual atom profiles. -/
theorem naturalCaps_logBounds (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    (((parameters.fParameters ell).exactFLineBound : ℕ) : ℝ) ≤
        |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent ∧
      (((parameters.fParameters ell).exactFAtomBound : ℕ) : ℝ) ≤
        |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent := by
  have large : 2 ≤ |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have one : 1 ≤ |Real.log parameters.epsilon| := by linarith
  have gamma : ((parameters.Gamma + 2 : ℕ) : ℝ) ≤ |Real.log parameters.epsilon| := by
    push_cast
    exact small
  have atoms : (((parameters.fParameters ell).exactFAtomBound : ℕ) : ℝ) ≤
      |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent := by
    calc
      _ ≤ ((ell.1 * (parameters.A parameters.L ^ parameters.layerSizeExponent *
          (parameters.Gamma + 2)) : ℕ) : ℝ) := by
        exact_mod_cast parameters.exactFAtomBound_le dimension ell
      _ = (ell.1 : ℝ) *
          (((parameters.A parameters.L ^ parameters.layerSizeExponent : ℕ) : ℝ) *
          ((parameters.Gamma + 2 : ℕ) : ℝ)) := by
        push_cast
        ring
      _ ≤ |Real.log parameters.epsilon| ^ parameters.L *
          (|Real.log parameters.epsilon| ^ parameters.layerSizeExponent *
          |Real.log parameters.epsilon|) := by
        apply mul_le_mul (parameters.layerIndex_cast_le_log_pow large ell)
        · exact mul_le_mul (parameters.A_terminal_pow_cast_le_log_pow _) gamma
            (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg _) _)
        · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact pow_nonneg (abs_nonneg _) _
      _ = |Real.log parameters.epsilon| ^
          (parameters.L + parameters.layerSizeExponent + 1) := by
        rw [pow_add, pow_add, pow_one, mul_assoc]
      _ ≤ _ := by
        apply pow_le_pow_right₀ one
        unfold Proposition325Parameters.proposition104SizeExponent
        omega
  exact ⟨(Nat.cast_le.mpr (lineCap_le_atomCap (parameters.fParameters ell))).trans atoms, atoms⟩

end
end Boltzmann.Estimates.Section6InitialGainSourceSize
