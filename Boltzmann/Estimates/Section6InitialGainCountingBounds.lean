module

public import Boltzmann.Estimates.Section6InitialGainProfile
public import Boltzmann.Estimates.Section6InitialGainSourceSize
public import Boltzmann.Estimates.Proposition72ProfileUnionPowerBound
public import Boltzmann.Estimates.Proposition72LayeredCodeGeometry

/-!
# Original numerical bounds for the corrected actual source profile

This is the numerical input to the Chapter 6 gain-preserving class count.
The original atom constant and complete-profile exponent are unchanged.
The physical rho is bounded through the SAME atom, line and layer counts;
in particular, gain is not paid for by increasing an auxiliary rho.
Only positive root sets, as required by the remaining positive-particle
Chapter 6 estimates, are used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainCountingBounds
open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
noncomputable section

/-- Exactly the existing complete-profile exponent, with the original
dimension/layer size and rho exponents; h controls only the fixed root set. -/
def countingExponent (parameters : Proposition325Parameters) (h : ℕ) : ℕ :=
  let e := parameters.proposition104SizeExponent
  let b := e + parameters.L + 3
  (e + 1) * parameters.L + (b + 1) * (2 * parameters.L + 1) + (8 * e + h + 6)

private theorem rho_cast_bound (source : InitialGainMolecule)
    {q : ℝ} (large : 2 ≤ q) (e l : ℕ)
    (atoms : (source.molecule.data.incidence.atomCount : ℝ) ≤ q ^ e)
    (lines : (source.molecule.data.incidence.lineCount : ℝ) ≤ q ^ e)
    (layers : (Fintype.card (AtomLayer source.molecule.data.layers.bounds) : ℝ) ≤ q ^ l) :
    (source.definition71Rho : ℝ) ≤ q ^ (e + l + 3) := by
  have nonnegative : 0 ≤ q := by linarith
  have one : 1 ≤ q := by linarith
  have raw : (source.definition71Rho : ℝ) ≤ (source.molecule.data.incidence.lineCount : ℝ) +
      (Fintype.card (AtomLayer source.molecule.data.layers.bounds) : ℝ) *
        (4 * (source.molecule.data.incidence.atomCount : ℝ) +
          2 * (source.molecule.data.incidence.lineCount : ℝ)) := by
    exact_mod_cast source.definition71Rho_le_original_counts
  have seven : (7 : ℝ) ≤ q ^ 3 :=
    (by norm_num : (7 : ℝ) ≤ (2 : ℝ) ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) large 3)
  have enlarge : q ^ e ≤ q ^ (e + l) :=
    pow_le_pow_right₀ one (Nat.le_add_right _ _)
  calc
    (source.definition71Rho : ℝ) ≤ (source.molecule.data.incidence.lineCount : ℝ) +
        (Fintype.card (AtomLayer source.molecule.data.layers.bounds) : ℝ) *
          (4 * (source.molecule.data.incidence.atomCount : ℝ) +
            2 * (source.molecule.data.incidence.lineCount : ℝ)) := raw
    _ ≤ q ^ e + q ^ l * (4 * q ^ e + 2 * q ^ e) := by gcongr
    _ = q ^ e + 6 * q ^ (e + l) := by rw [pow_add]; ring
    _ ≤ 7 * q ^ (e + l) := by linarith
    _ ≤ q ^ (e + l + 3) := by
      rw [pow_add q (e + l) 3]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_right seven (pow_nonneg nonnegative (e + l))

private theorem rho_positive (source : InitialGainMolecule) (H : Finset ℕ)
    (nonempty : H.Nonempty)
    (roots : source.molecule.labels.rootLabelSet source.molecule.data.layers = H) :
    1 ≤ source.definition71Rho := by
  have terminal : source.molecule.layerCrossingNumber source.molecule.data.layers.bounds.top =
      H.card := by
    unfold LabeledMolecule.layerCrossingNumber
    rw [source.molecule.data.layers.linesCrossingAt_top_eq_rootLines]
    change source.molecule.data.layers.rootLineNumber = H.card
    rw [← source.molecule.labels.card_rootLabelSet, roots]
  have crossing := Finset.single_le_sum
    (fun layer (_ : layer ∈ (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds))) =>
      Nat.zero_le (source.molecule.layerCrossingNumber layer))
    (Finset.mem_univ source.molecule.data.layers.bounds.top)
  have positive := nonempty.card_pos
  rw [terminal] at crossing
  unfold InitialGainMolecule.definition71Rho
  omega

/-- Any actual corrected source with the already proved raw bounds supplies
the original WHOLE profile-carrier bound. Its physical support, atom count,
root labels and rho are read from that source, not substituted estimates. -/
theorem actual_profiledCode_card_le
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) (nonempty : H.Nonempty)
    (h : ℕ) (labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h)
    (source : InitialGainMolecule) (geometry : Proposition72LayeredCodeGeometry ell source.molecule)
    (roots : source.molecule.labels.rootLabelSet source.molecule.data.layers = H)
    (raw : source.molecule.data.incidence.lineCount ≤ (parameters.fParameters ell).exactFLineBound ∧
      source.molecule.data.incidence.atomCount ≤ (parameters.fParameters ell).exactFAtomBound) :
    (Nat.card (Proposition72ProfiledCodeChoices (PositiveCumulantLayerIndex ell.1)
      (Proposition72CodeInterface ell) source.molecule.data.incidence.atomCount source.definition71Rho
      (parameters.fParameters ell).exactFLineBound
      (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
      (proposition72FirstLayer ell) (proposition72LastLayer ell) H) : ℝ) ≤
      (3125 * 2 ^ 33 : ℝ) ^ source.molecule.data.incidence.atomCount *
        |Real.log parameters.epsilon| ^ (countingExponent parameters h * source.definition71Rho) := by
  have large : 2 ≤ |Real.log parameters.epsilon| := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  obtain ⟨lineCap, atomCap⟩ :=
    Section6InitialGainSourceSize.naturalCaps_logBounds parameters dimension small ell
  have atoms := (Nat.cast_le (α := ℝ).mpr raw.2).trans atomCap
  have lines := (Nat.cast_le (α := ℝ).mpr raw.1).trans lineCap
  have layerCard : Fintype.card (AtomLayer source.molecule.data.layers.bounds) = ell.1 := by
    rw [LayerBounds.card_atomLayer, geometry.lowest, geometry.highest]
    omega
  have layerBound : (Fintype.card (AtomLayer source.molecule.data.layers.bounds) : ℝ) ≤
      |Real.log parameters.epsilon| ^ parameters.L := by
    rw [layerCard]
    exact parameters.layerIndex_cast_le_log_pow large ell
  have budget := rho_cast_bound source large parameters.proposition104SizeExponent
    parameters.L atoms lines layerBound
  have bound := proposition72ProfiledCodeChoices_card_le_power
    (PositiveCumulantLayerIndex ell.1) (Proposition72CodeInterface ell)
    source.molecule.data.incidence.atomCount source.definition71Rho
    (parameters.fParameters ell).exactFLineBound
    (proposition72InterfaceLower ell) (proposition72InterfaceUpper ell)
    (proposition72FirstLayer ell) (proposition72LastLayer ell) H
    (proposition72InterfaceLower_injective ell) |Real.log parameters.epsilon| large
    parameters.proposition104SizeExponent h (parameters.proposition104SizeExponent + parameters.L + 3)
    atoms lineCap labels budget (rho_positive source H nonempty roots)
  refine bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply pow_le_pow_right₀ (by linarith : 1 ≤ |Real.log parameters.epsilon|)
  apply Nat.mul_le_mul_right
  unfold countingExponent
  have indices : Fintype.card (PositiveCumulantLayerIndex ell.1) = ell.1 := by
    change Fintype.card (Finset.Icc 1 ell.1) = ell.1
    rw [Fintype.card_coe, Nat.card_Icc]
    omega
  rw [indices]
  have upper := (Finset.mem_Icc.mp ell.2).2
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ upper)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 upper) 1))) _

end
end Boltzmann.Estimates.Section6InitialGainCountingBounds
