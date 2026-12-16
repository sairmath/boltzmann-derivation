module

public import Boltzmann.Estimates.Section6InitialGainClassCounting
public import Boltzmann.HardSphere.Section5InitialGainFullSourceWholeSum
public import Boltzmann.HardSphere.Section5InitialGainErrorWholeSum

/-!
# Count the attained physical profiles in the actual whole-Q integral sums

Each summand remains the whole integral of its selected actual source.
Its atom count and corrected physical rho place it in a finite attained
profile. Projection into the original gain-preserving quotient fiber is
injective, so the proved class count bounds the multiplicity. The other
factor is the supremum of the actual integral values in that finite fiber.
No per-molecule integral rate, quotient invariance of Q, measurability of Q,
or value of Q outside the attained image is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6InitialGainImageIntegralGrouping
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5InitialGainFullSourceTarget Section5InitialGainFullSourceWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorWholeSum
open Section6InitialGainClassEncoding Section6InitialGainClassCounting
open Section6InitialGainCountingBounds
open scoped ENNReal BigOperators
noncomputable section

private theorem sum_le_count_mul_fiberSup {ι : Type*} [Fintype ι]
    (index : ι → ℕ × ℕ) (weight : ι → ℝ≥0∞) (bound : ℕ × ℕ → ℝ≥0∞)
    (count : ∀ profile ∈ Finset.univ.image index,
      ((Finset.univ.filter (fun target => index target = profile)).card : ℝ≥0∞) ≤
        bound profile) :
    (∑ target, weight target) ≤
      ∑ profile ∈ Finset.univ.image index,
        bound profile * (Finset.univ.filter (fun target => index target = profile)).sup weight := by
  calc
    (∑ target, weight target) =
        ∑ profile ∈ Finset.univ.image index,
          ∑ target ∈ Finset.univ.filter (fun target => index target = profile), weight target := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ.image index) (g := index)
        (fun target member => Finset.mem_image.mpr ⟨target, member, rfl⟩) weight
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro profile member
      calc
        _ ≤ ∑ _target ∈ Finset.univ.filter (fun target => index target = profile),
            (Finset.univ.filter (fun target => index target = profile)).sup weight :=
          Finset.sum_le_sum (fun _target belongs => Finset.le_sup belongs)
        _ = ((Finset.univ.filter (fun target => index target = profile)).card : ℝ≥0∞) *
            (Finset.univ.filter (fun target => index target = profile)).sup weight := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_left (count profile member) _

private theorem rootCard_le_rho (source : InitialGainMolecule) (H : Finset ℕ)
    (roots : source.molecule.labels.rootLabelSet source.molecule.data.layers = H) :
    H.card ≤ source.definition71Rho := by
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
  rw [terminal] at crossing
  unfold InitialGainMolecule.definition71Rho
  omega

section Regular
variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
  (terminalCap : H.card ≤ parameters.A ell.1)

/-- The original atom count and corrected physical rho of the selected
actual regular source representative, on the genuine finite image. -/
def regularImageProfile (target : ↥(fullSourceTargetImage terminalCap)) : ℕ × ℕ :=
  let representative := fullSourceImageRepresentative terminalCap target
  (representative.1.molecule.data.incidence.atomCount, representative.1.definition71Rho)

/-- Every attained regular profile retains at least the terminal root
cardinality in its corrected physical rho. -/
theorem regularImageProfile_rootCard_le (target : ↥(fullSourceTargetImage terminalCap)) :
    H.card ≤ (regularImageProfile terminalCap target).2 :=
  rootCard_le_rho (fullSourceImageRepresentative terminalCap target).1 H
    (fullSourceImageRepresentative_spec terminalCap target).2.2.2

private def regularFiberClass (profile : ℕ × ℕ)
    (target : ↥(Finset.univ.filter (fun target => regularImageProfile terminalCap target = profile))) :
    RegularFixedSizeRhoFiber parameters ell H profile.1 profile.2 := by
  have same := (Finset.mem_filter.mp target.2).2
  refine ⟨target.1.1, fullSourceImageRepresentative terminalCap target.1,
    (fullSourceImageRepresentative_spec terminalCap target.1).1, ?_, ?_⟩
  · exact congrArg Prod.fst same
  · exact congrArg Prod.snd same

private theorem regularFiberClass_injective (profile : ℕ × ℕ) :
    Function.Injective (regularFiberClass terminalCap profile) := by
  intro first second same
  have classes := congrArg
    (fun fiber : RegularFixedSizeRhoFiber parameters ell H profile.1 profile.2 => fiber.1) same
  exact Subtype.ext (Subtype.ext classes)

private theorem regularFiber_card_le
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (nonempty : H.Nonempty) (h : ℕ)
    (labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h) (profile : ℕ × ℕ) :
    ((Finset.univ.filter (fun target => regularImageProfile terminalCap target = profile)).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
        |Real.log parameters.epsilon| ^ (countingExponent parameters h * profile.2)) := by
  obtain ⟨finite, quantitative⟩ := regular_counting parameters dimension small ell H nonempty h labels
    profile.1 profile.2
  letI := finite
  have count := Nat.card_le_card_of_injective (regularFiberClass terminalCap profile)
    (regularFiberClass_injective terminalCap profile)
  rw [Nat.card_eq_finsetCard] at count
  have realCount :
      ((Finset.univ.filter (fun target => regularImageProfile terminalCap target = profile)).card : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ profile.1 *
          |Real.log parameters.epsilon| ^ (countingExponent parameters h * profile.2) :=
    (Nat.cast_le.mpr count).trans quantitative
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal realCount

variable {d : ℕ} (hd : 2 ≤ d) (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialGainForest H0),
    forest.Edge → InitialLinkBoundaryConvention)

/-- A finite supremum of the genuine regular whole-Q integral values in
one attained physical profile; no integral on an unattained class is used. -/
def regularFiberIntegralSup (profile : ℕ × ℕ) : ℝ≥0∞ :=
  (Finset.univ.filter (fun target => regularImageProfile terminalCap target = profile)).sup
    (fun target => ∫⁻ root : LabelConfiguration d H,
      fullSourceImageWholeGeometricMajorant terminalCap hd parameters.epsilon_positive
        parameters.tau fA boundaries target root)

/-- Count the actual regular integral sum by its attained physical profiles.
All analytic content remains the supremum of the same actual integrals;
the multiplicity is supplied by the proved corrected class count. -/
theorem regular_integralSum_le_counted_fiberSup
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (nonempty : H.Nonempty) (h : ℕ)
    (labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h) :
    (∑ target : ↥(fullSourceTargetImage terminalCap),
      ∫⁻ root : LabelConfiguration d H,
        fullSourceImageWholeGeometricMajorant terminalCap hd parameters.epsilon_positive
          parameters.tau fA boundaries target root) ≤
      ∑ profile ∈ Finset.univ.image (regularImageProfile terminalCap),
        ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
          |Real.log parameters.epsilon| ^ (countingExponent parameters h * profile.2)) *
            regularFiberIntegralSup terminalCap hd fA boundaries profile := by
  exact sum_le_count_mul_fiberSup (regularImageProfile terminalCap)
    (fun target => ∫⁻ root : LabelConfiguration d H,
      fullSourceImageWholeGeometricMajorant terminalCap hd parameters.epsilon_positive
        parameters.tau fA boundaries target root)
    (fun profile => ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
      |Real.log parameters.epsilon| ^ (countingExponent parameters h * profile.2)))
    (fun profile _ => regularFiber_card_le terminalCap dimension small nonempty h labels profile)

end Regular

section Error
variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s d : ℕ}
  (two : 2 ≤ ell.1) (hd : 2 ≤ d) (compatible : parameters.DimensionCompatible d)
  (terminalCap : s ≤ parameters.A ell.1)

/-- The original atom count and corrected physical rho of the unique
actual exceptional source representative in the genuine finite image. -/
def errorImageProfile
    (target : ↥(identitySourceTargetImage two hd compatible terminalCap)) : ℕ × ℕ :=
  let representative := errorSourceImageRepresentative two hd compatible terminalCap target
  (representative.1.molecule.data.incidence.atomCount, representative.1.definition71Rho)

/-- The exceptional profile keeps the complete original terminal roots
in its corrected physical rho, with no regular-source replacement. -/
theorem errorImageProfile_rootCard_le
    (target : ↥(identitySourceTargetImage two hd compatible terminalCap)) :
    (Finset.Icc 1 s).card ≤ (errorImageProfile two hd compatible terminalCap target).2 :=
  rootCard_le_rho (errorSourceImageRepresentative two hd compatible terminalCap target).1
    (Finset.Icc 1 s) (errorSourceImageRepresentative_spec two hd compatible terminalCap target).2.2.2

private def errorFiberClass (profile : ℕ × ℕ)
    (target : ↥(Finset.univ.filter
      (fun target => errorImageProfile two hd compatible terminalCap target = profile))) :
    ErrorFixedSizeRhoFiber parameters ell (Finset.Icc 1 s) profile.1 profile.2 := by
  have same := (Finset.mem_filter.mp target.2).2
  refine ⟨target.1.1, errorSourceImageRepresentative two hd compatible terminalCap target.1,
    (errorSourceImageRepresentative_spec two hd compatible terminalCap target.1).1, ?_, ?_⟩
  · exact congrArg Prod.fst same
  · exact congrArg Prod.snd same

private theorem errorFiberClass_injective (profile : ℕ × ℕ) :
    Function.Injective (errorFiberClass two hd compatible terminalCap profile) := by
  intro first second same
  have classes := congrArg
    (fun fiber : ErrorFixedSizeRhoFiber parameters ell (Finset.Icc 1 s) profile.1 profile.2 => fiber.1) same
  exact Subtype.ext (Subtype.ext classes)

private theorem errorFiber_card_le
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (nonempty : (Finset.Icc 1 s).Nonempty) (h : ℕ)
    (labels : ((Finset.Icc 1 s).card : ℝ) ≤ |Real.log parameters.epsilon| ^ h)
    (profile : ℕ × ℕ) :
    ((Finset.univ.filter
      (fun target => errorImageProfile two hd compatible terminalCap target = profile)).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
        |Real.log parameters.epsilon| ^ (countingExponent parameters h * profile.2)) := by
  obtain ⟨finite, quantitative⟩ := boundedError_counting parameters dimension small ell
    (Finset.Icc 1 s) nonempty h labels profile.1 profile.2
  letI := finite
  have count := Nat.card_le_card_of_injective (errorFiberClass two hd compatible terminalCap profile)
    (errorFiberClass_injective two hd compatible terminalCap profile)
  rw [Nat.card_eq_finsetCard] at count
  have realCount :
      ((Finset.univ.filter
        (fun target => errorImageProfile two hd compatible terminalCap target = profile)).card : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ profile.1 *
          |Real.log parameters.epsilon| ^ (countingExponent parameters h * profile.2) :=
    (Nat.cast_le.mpr count).trans quantitative
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal realCount

variable (fA : ApproximateOneParticleDensity d)
  (boundaries : ∀ H0 (forest : Equation571InitialGainForest H0),
    forest.Edge → InitialLinkBoundaryConvention)

/-- The finite supremum retains the actual appended exceptional whole,
original root coordinates, initial gains and boundary conventions. -/
def errorFiberIntegralSup (profile : ℕ × ℕ) : ℝ≥0∞ :=
  (Finset.univ.filter
    (fun target => errorImageProfile two hd compatible terminalCap target = profile)).sup
    (fun target => ∫⁻ head : Configuration d s,
      errorSourceImageWholeGeometricMajorant two hd compatible terminalCap
        parameters.epsilon_positive parameters.tau fA boundaries target head)

/-- The later-error actual integral sum is bounded using the corrected
bounded-error class count, without replacing its exceptional representative
by a regular one or supplying a per-whole integral estimate. -/
theorem error_integralSum_le_counted_fiberSup
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (nonempty : (Finset.Icc 1 s).Nonempty) (h : ℕ)
    (labels : ((Finset.Icc 1 s).card : ℝ) ≤ |Real.log parameters.epsilon| ^ h) :
    (∑ target : ↥(identitySourceTargetImage two hd compatible terminalCap),
      ∫⁻ head : Configuration d s,
        errorSourceImageWholeGeometricMajorant two hd compatible terminalCap
          parameters.epsilon_positive parameters.tau fA boundaries target head) ≤
      ∑ profile ∈ Finset.univ.image (errorImageProfile two hd compatible terminalCap),
        ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
          |Real.log parameters.epsilon| ^ (countingExponent parameters h * profile.2)) *
            errorFiberIntegralSup two hd compatible terminalCap fA boundaries profile := by
  exact sum_le_count_mul_fiberSup (errorImageProfile two hd compatible terminalCap)
    (fun target => ∫⁻ head : Configuration d s,
      errorSourceImageWholeGeometricMajorant two hd compatible terminalCap
        parameters.epsilon_positive parameters.tau fA boundaries target head)
    (fun profile => ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ profile.1 *
      |Real.log parameters.epsilon| ^ (countingExponent parameters h * profile.2)))
    (fun profile _ => errorFiber_card_le two hd compatible terminalCap
      dimension small nonempty h labels profile)

end Error
end
end Boltzmann.Estimates.Section6InitialGainImageIntegralGrouping
