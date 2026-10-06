module

public import Boltzmann.Estimates.Section6InitialGainSourceSize
public import Boltzmann.Estimates.ActualOriginalClockHorizon

/-!
# Logarithmic radius of the original PLUS line tube

The complete original-line traversal is nodup, including atom count zero
on an empty line. Its length is bounded by the ORIGINAL atom carrier.
Actual regular or bounded-error membership supplies the natural carrier
cap and the original upper layer. The original final-time bound then
controls the unchanged horizon and tube radius.

The real velocity exponent is retained, including negative exponents.
The position exponent depends only on fixed d, L and Cv. One epsilon
threshold is selected before all original parameters, layers, sources and
physical time widths. No unfloored recurrence is identified with a natural
cap, and no target radius, carrier cap or horizon bound is assumed by the
actual endpoint.

Consumer: HUB's SAME sector/cap copied primitive box and its existing
primitive log-gain estimates, which allow fixed real Cx and Cv. The actual
Four loss retains its dependence on Cx; CPS integration and finite rates
are not proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalPlusLogTubeRadius

open Classical Boltzmann.Molecule Boltzmann.Kinetic Boltzmann.HardSphere
open ActualOriginalClockHorizon Section6InitialGainSourceSize

noncomputable section

/-- The fixed real position exponent from the EXISTING natural size cap.
It is chosen before epsilon and every physical time width. -/
def originalPlusLogTubeExponent (d L : ℕ) (Cv : ℝ) : ℝ :=
  max 0 (Cv + ((L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2 : ℕ) : ℝ)) + 1

/-- The same original certified traversal has at most all original atoms.
Its empty-line branch remains exactly zero. -/
theorem originalLineAtomCount_le_atomCount {M : RawIncidence}
    (hpath : M.LinePathWellFormed) (line : M.Line) :
    originalLineAtomCount hpath line ≤ M.atomCount := by
  by_cases empty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 = .emptyEnd
  · simp only [originalLineAtomCount, dite_eq_left empty]
    exact Nat.zero_le _
  · simpa only [originalLineAtomCount, dite_eq_right empty, Identity.card] using
      (hpath.definition73CertifiedLineTraversal line empty).2.2.2.1.length_le_card

private theorem radius_le_log_power (d : ℕ) (data : MoleculeData)
    (hpath : data.incidence.LinePathWellFormed) (tau : PositiveLayerWidth)
    (line : data.incidence.Line) (q T Cv : ℝ) (K : ℕ)
    (one : 1 ≤ q) (coefficient : Real.sqrt (d : ℝ) + 3 * T ≤ q)
    (atoms : (data.incidence.atomCount : ℝ) ≤ q ^ (K : ℝ))
    (horizon : originalClockHorizon data tau ≤ T) :
    originalLineTubeRadius d data hpath tau (q ^ Cv) line ≤
      q ^ (max 0 (Cv + (K : ℝ)) + 1) := by
  let p : ℝ := max 0 (Cv + (K : ℝ))
  let count := originalLineAtomCount hpath line
  let H := originalClockHorizon data tau
  have positive : 0 < q := lt_of_lt_of_le (by norm_num) one
  have speedNonneg : 0 ≤ q ^ Cv := Real.rpow_nonneg positive.le _
  have horizonNonneg : 0 ≤ H := by
    dsimp only [H, originalClockHorizon]
    positivity
  have timeNonneg : 0 ≤ T := horizonNonneg.trans horizon
  have countBound : (count : ℝ) ≤ q ^ (K : ℝ) :=
    (Nat.cast_le.mpr (originalLineAtomCount_le_atomCount hpath line)).trans atoms
  have speedBound : q ^ Cv ≤ q ^ p :=
    Real.rpow_le_rpow_of_exponent_le one
      ((le_add_of_nonneg_right (Nat.cast_nonneg K)).trans (le_max_right _ _))
  have weighted : q ^ Cv * ((count : ℝ) * H) ≤ T * q ^ p := by
    calc
      _ ≤ q ^ Cv * (q ^ (K : ℝ) * T) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul countBound horizon horizonNonneg
            (Real.rpow_nonneg positive.le _)) speedNonneg
      _ = T * q ^ (Cv + (K : ℝ)) := by
        rw [Real.rpow_add positive]
        ring
      _ ≤ T * q ^ p := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one (le_max_right _ _)) timeNonneg
  have drift : H * q ^ Cv ≤ T * q ^ p :=
    mul_le_mul horizon speedBound speedNonneg timeNonneg
  have base : Real.sqrt (d : ℝ) ≤ Real.sqrt (d : ℝ) * q ^ p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_rpow one (le_max_left _ _)) (Real.sqrt_nonneg _)
  have serial : 2 * q ^ Cv * ((count : ℝ) * H) ≤ 2 * (T * q ^ p) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left weighted (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ Real.sqrt (d : ℝ) * q ^ p + T * q ^ p + 2 * (T * q ^ p) :=
      add_le_add (add_le_add base drift) serial
    _ = (Real.sqrt (d : ℝ) + 3 * T) * q ^ p := by ring
    _ ≤ q * q ^ p :=
      mul_le_mul_of_nonneg_right coefficient (Real.rpow_nonneg positive.le _)
    _ = q ^ (p + 1) := by
      rw [Real.rpow_add positive, Real.rpow_one]
      exact mul_comm _ _

/-- A single original-parameter threshold supplies both actual source
families' log radius, uniformly over every physical tau and every line.
Only the original global final-time bound is supplied by the consumer. -/
theorem exists_uniform_original_plus_log_tube_radius
    (d L Gamma : ℕ) (T Cv : ℝ) (dimension : 1 ≤ d) :
    ∃ threshold : ℝ, 0 < threshold ∧ threshold ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.scaleDimension = d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ threshold → (parameters.finalTime : ℝ) ≤ T →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (decorated : InitialGainMolecule),
          (decorated.ExactIsFRepresentative (parameters.fParameters ell) ∨
            decorated.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
          ∀ (hpath : decorated.molecule.data.incidence.LinePathWellFormed)
            (line : decorated.molecule.data.incidence.Line),
            originalLineTubeRadius d decorated.molecule.data hpath parameters.tau
              (|Real.log parameters.epsilon| ^ Cv) line ≤
                |Real.log parameters.epsilon| ^ originalPlusLogTubeExponent d L Cv := by
  let bound : ℝ := max ((Gamma : ℝ) + 2) (Real.sqrt (d : ℝ) + 3 * T)
  have boundNonneg : 0 ≤ bound :=
    (by positivity : (0 : ℝ) ≤ (Gamma : ℝ) + 2).trans (le_max_left _ _)
  refine ⟨Real.exp (-bound), Real.exp_pos _,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr boundNonneg), ?_⟩
  intro parameters dimensionEq layersEq gammaEq epsilonSmall finalTime ell decorated member hpath line
  let q := |Real.log parameters.epsilon|
  let data := decorated.molecule.data
  have logarithm : bound ≤ q := by
    have upper : Real.log parameters.epsilon ≤ -bound :=
      (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr epsilonSmall
    exact (by linarith : bound ≤ -Real.log parameters.epsilon).trans (neg_le_abs _)
  have gammaLarge : (Gamma : ℝ) + 2 ≤ q := (le_max_left _ _).trans logarithm
  have one : 1 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| := by
    simpa only [gammaEq, q] using gammaLarge
  have raw : data.incidence.atomCount ≤ (parameters.fParameters ell).exactFAtomBound ∧
      data.layers.bounds.ellHi = ell.1 := by
    rcases member with regular | error
    · exact ⟨(regular_rawBounds parameters ell decorated regular).2, regular.2.1⟩
    · exact ⟨(boundedError_rawBounds parameters ell decorated error).2, error.1.2.1⟩
  have caps := naturalCaps_logBounds parameters
    (by simpa only [dimensionEq] using dimension) small ell
  have atomBound : (data.incidence.atomCount : ℝ) ≤
      q ^ parameters.proposition104SizeExponent := (Nat.cast_le.mpr raw.1).trans caps.2
  have horizon : originalClockHorizon data parameters.tau ≤ T := by
    unfold originalClockHorizon
    rw [raw.2]
    exact (mul_le_mul_of_nonneg_right
      (show (ell.1 : ℝ) ≤ (parameters.L : ℝ) by
        exact_mod_cast (Finset.mem_Icc.mp ell.2).2)
      (NNReal.coe_nonneg parameters.tau.1)).trans (by
        simpa only [Proposition325Parameters.finalTime, Proposition325Parameters.layerTime,
          NNReal.coe_mul, NNReal.coe_natCast] using finalTime)
  have sizeEq : parameters.proposition104SizeExponent =
      L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2 := by
    simp only [Proposition325Parameters.proposition104SizeExponent,
      Proposition325Parameters.layerSizeExponent, Proposition325Parameters.maximalLayerExponent,
      dimensionEq, layersEq]
  have radius := radius_le_log_power d data hpath parameters.tau line q T Cv
    parameters.proposition104SizeExponent one ((le_max_right _ _).trans logarithm)
    (by simpa only [Real.rpow_natCast] using atomBound) horizon
  simpa only [q, sizeEq, originalPlusLogTubeExponent] using radius

end
end Boltzmann.Estimates.Section92ActualOriginalPlusLogTubeRadius
