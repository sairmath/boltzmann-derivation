module

public import Boltzmann.Estimates.Proposition72NaturalCapLogarithmicBounds
public import Boltzmann.Molecule.Section10.InitialLinkRho

/-!
# Proposition 10.4(1) and the actual rho on the existing natural-cap family

Locked source: Proposition 7.2 proof part 1, printed page 63, and
Proposition 10.4(1), page 96. The latter needs the two logarithmic size
bounds only; it does not require the separate enumeration in (7.2).
The source readers below count the original Definition 3.6 atoms and lines.

The final specializations here concern the existing natural-cap parameters:
the terminal logarithm is floored before that model iterates powers. No
equality with the unrestricted paper real-scale family is claimed. The
displayed Gamma/epsilon condition makes the exponent depend only on d,L.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

/-- The literal two Definition 3.6 size readers in Proposition 10.4(1),
for the existing natural-cap regular-F family. -/
theorem proposition104_naturalCap_size
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    (M.data.incidence.atomNumber : ℝ) ≤
        |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent ∧
      (M.data.incidence.particleLineNumber : ℝ) ≤
        |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent := by
  rw [RawIncidence.atomNumber_eq_atomCount, RawIncidence.particleLineNumber_eq_lineCount]
  exact ⟨exactF_atomCount_cast_le_log_pow parameters dimension small ell M member,
    exactF_lineCount_cast_le_log_pow parameters dimension small ell M member⟩

/-- A size estimate for each original carrier also bounds their sum after
one further logarithmic power; no interpretation of 'total' is needed. -/
theorem proposition104_naturalCap_total_size
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    ((M.data.incidence.atomNumber + M.data.incidence.particleLineNumber : ℕ) : ℝ) ≤
      |Real.log parameters.epsilon| ^ (parameters.proposition104SizeExponent + 1) := by
  obtain ⟨atoms, lines⟩ := proposition104_naturalCap_size parameters dimension small ell M member
  have two : 2 ≤ |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  push_cast
  rw [pow_succ]
  nlinarith [pow_nonneg (abs_nonneg (Real.log parameters.epsilon))
    parameters.proposition104SizeExponent]

/-- Actual rho is polynomially bounded whenever the two original carriers
and the layer count are. These hypotheses are discharged below from the
existing regular-F theorems; no molecule enumeration occurs. -/
theorem definition71Rho_cast_le_pow_of_original_counts
    (M : LabeledMolecule) {scale : ℝ} (large : 2 ≤ scale) (sizePower layerPower : ℕ)
    (atoms : (M.data.incidence.atomCount : ℝ) ≤ scale ^ sizePower)
    (lines : (M.data.incidence.lineCount : ℝ) ≤ scale ^ sizePower)
    (layers : (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ) ≤ scale ^ layerPower) :
    (M.definition71Rho : ℝ) ≤ scale ^ (sizePower + layerPower + 3) := by
  have nonnegative : 0 ≤ scale := by linarith
  have one : 1 ≤ scale := by linarith
  have bound : (M.definition71Rho : ℝ) ≤ (M.data.incidence.lineCount : ℝ) +
      (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ) *
        (4 * (M.data.incidence.atomCount : ℝ) + 2 * (M.data.incidence.lineCount : ℝ)) := by
    exact_mod_cast definition71Rho_le_original_counts M
  have seven : (7 : ℝ) ≤ scale ^ 3 :=
    (by norm_num : (7 : ℝ) ≤ (2 : ℝ) ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) large 3)
  have enlarge : scale ^ sizePower ≤ scale ^ (sizePower + layerPower) :=
    pow_le_pow_right₀ one (Nat.le_add_right _ _)
  calc
    (M.definition71Rho : ℝ) ≤ (M.data.incidence.lineCount : ℝ) +
        (Fintype.card (AtomLayer M.data.layers.bounds) : ℝ) *
          (4 * (M.data.incidence.atomCount : ℝ) + 2 * (M.data.incidence.lineCount : ℝ)) := bound
    _ ≤ scale ^ sizePower + scale ^ layerPower *
        (4 * scale ^ sizePower + 2 * scale ^ sizePower) := by gcongr
    _ = scale ^ sizePower + 6 * scale ^ (sizePower + layerPower) := by
      rw [pow_add scale sizePower layerPower]
      ring
    _ ≤ 7 * scale ^ (sizePower + layerPower) := by linarith
    _ ≤ scale ^ (sizePower + layerPower + 3) := by
      rw [pow_add scale (sizePower + layerPower) 3]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right seven (pow_nonneg nonnegative (sizePower + layerPower))

/-- An exponent for the actual rho depending only on dimension and L. -/
def naturalCapRhoExponent (parameters : Proposition325Parameters) : ℕ :=
  parameters.proposition104SizeExponent + parameters.L + 3

/-- Remark 10.2's required rho upper bound, derived from exact membership
in the existing natural-cap regular-F family. -/
theorem definition71Rho_cast_le_log_pow_of_naturalCap
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    (M.definition71Rho : ℝ) ≤
      |Real.log parameters.epsilon| ^ naturalCapRhoExponent parameters := by
  have two : 2 ≤ |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  apply definition71Rho_cast_le_pow_of_original_counts M two
    parameters.proposition104SizeExponent parameters.L
  · exact exactF_atomCount_cast_le_log_pow parameters dimension small ell M member
  · exact exactF_lineCount_cast_le_log_pow parameters dimension small ell M member
  · have layerCard : Fintype.card (AtomLayer M.data.layers.bounds) = ell.1 := by
      rw [LayerBounds.card_atomLayer, member.1, member.2.1]
      simp [Proposition325Parameters.fParameters]
    rw [layerCard]
    exact parameters.layerIndex_cast_le_log_pow two ell

/-- The actual H0 support inherits the original line bound. -/
theorem initialLinkLabelSet_cast_le_log_pow_of_naturalCap
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    ((initialLinkLabelSet M).card : ℝ) ≤
      |Real.log parameters.epsilon| ^ parameters.proposition104SizeExponent := by
  have support : (initialLinkLabelSet M).card ≤ M.data.incidence.lineCount := by
    rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
    exact M.initialLinkParticleNumber_le_lineCount
  have supportCast : ((initialLinkLabelSet M).card : ℝ) ≤ M.data.incidence.lineCount := by
    exact_mod_cast support
  exact supportCast.trans
    (exactF_lineCount_cast_le_log_pow parameters dimension small ell M member)

end Boltzmann.Molecule.Section10
