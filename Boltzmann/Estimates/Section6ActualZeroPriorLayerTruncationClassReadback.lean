module

public import Boltzmann.Estimates.Section6ActualFirstLayerTruncationClassSum
public import Boltzmann.Estimates.Section6ActualPositiveLayerTruncationClassReadback
public import Boltzmann.Molecule.Section10.Proposition72AuxiliaryStructuralCaps

/-!
The original zero-prior first-bad source enters the SAME qualified
gain-FTrc whole quotient, at the literal root-one index for arbitrary L.
The old actual initial-sector source is embedded by `ofMolecule`, whose
additional gain is empty by construction. Its genuine full PLUS identity
below proves that this is the original source input; noLinks is used only
to read its literal H0 support and in the existing physical-input theorem.
Forgetting a genuine gain-preserving iso gives the original class equality,
so the map is injective without a new source-fiber hypothesis. No original
initial law, physical tau, root epsilon or factorial is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualZeroPriorLayerTruncationClassReadback
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation
open Section6ActualFirstLayerTruncationClassSum
open Section6ActualPositiveLayerTruncationClassReadback
open scoped NNReal ENNReal BigOperators
noncomputable section

private abbrev zeroPriorRepresentative {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) : LabeledMolecule :=
  (Quotient.out fiber.1.1).1

/-- The actual old source has no extra isolated gains. The corrected
qualification follows from the published empty-gain compatibility theorem. -/
private def zeroPriorWholeRepresentative {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) :
    ActualPositiveTruncationWholeRepresentative (parameters.fParameters (firstLayerIndex parameters)) s :=
  ⟨InitialGainMolecule.ofMolecule (zeroPriorRepresentative fiber),
    (InitialGainMolecule.ofMolecule_exactIsFTruncationErrorRepresentative _ _).mpr
      (section15ExactTruncationRootFiber_out fiber.1).1,
    fiber.2.1, (section15ExactTruncationRootFiber_out fiber.1).2⟩

private theorem zeroPrior_gain_and_initialSupport_empty
    {parameters : Proposition325Parameters} {s : ℕ} (fiber : FirstLayerFullFiber parameters s) :
    (zeroPriorWholeRepresentative fiber).1.gain = InitialGainSet.empty (zeroPriorRepresentative fiber).data ∧
      (zeroPriorWholeRepresentative fiber).1.gain.supportLabelSet (zeroPriorRepresentative fiber) = ∅ := by
  refine ⟨rfl, ?_⟩
  change (InitialGainSet.empty (zeroPriorRepresentative fiber).data).supportLabelSet
    (zeroPriorRepresentative fiber) = ∅
  rw [InitialGainSet.empty_supportLabelSet]
  apply Finset.eq_empty_of_forall_notMem
  intro label present
  obtain ⟨line, ⟨link, _incident⟩, _named⟩ :=
    (mem_initialLinkLabelSet (zeroPriorRepresentative fiber) label).mp present
  have bounded := link.val.isLt
  have noLinks := fiber.2.2
  change (zeroPriorRepresentative fiber).data.incidence.linkCount = 0 at noLinks
  omega

private def zeroPriorSourceToWholeClass {parameters : Proposition325Parameters} {s : ℕ}
    (fiber : FirstLayerFullFiber parameters s) :
    ActualPositiveTruncationWholeClass (parameters.fParameters (firstLayerIndex parameters)) s :=
  Quotient.mk _ (zeroPriorWholeRepresentative fiber)

/-- The gain quotient cannot merge two of these original root-fixed
classes: its molecule component is exactly the original complete iso. -/
private theorem zeroPriorSourceToWholeClass_injective
    {parameters : Proposition325Parameters} {s : ℕ} :
    Function.Injective (zeroPriorSourceToWholeClass (parameters := parameters) (s := s)) := by
  intro first second equal
  obtain ⟨iso⟩ : InitialGainMoleculeEquivalent
      (zeroPriorWholeRepresentative first).1 (zeroPriorWholeRepresentative second).1 :=
    Quotient.exact equal
  apply Subtype.ext
  apply Subtype.ext
  calc
    first.1.1 = Quotient.mk _ (Quotient.out first.1.1) := (Quotient.out_eq first.1.1).symm
    _ = Quotient.mk _ (Quotient.out second.1.1) := Quotient.sound ⟨iso.moleculeIso⟩
    _ = second.1.1 := Quotient.out_eq second.1.1

/-- The source's published physical initial-input identity reads exactly
the empty-gain whole PLUS value, with its original external root factor. -/
private theorem zeroPrior_sourceWeight_eq_rootScale_wholeClassPLUS
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (fiber : FirstLayerFullFiber parameters s) :
    firstLayerAssociatedPLUSSourceWeight parameters f0 fiber =
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
          parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
          (zeroPriorSourceToWholeClass fiber) := by
  have original := firstLayerAssociatedPLUSSourceWeight_eq_fullRegularAssociatedLIntegral
    parameters hd two f0 finite fiber
  dsimp only at original
  rw [original]
  congr 1
  symm
  change ENNReal.ofReal ((zeroPriorWholeRepresentative fiber).1.gain.factor d parameters.epsilon) * _ = _
  have factor_one : (zeroPriorWholeRepresentative fiber).1.gain.factor d parameters.epsilon = 1 := by
    change (InitialGainSet.empty (zeroPriorRepresentative fiber).data).factor d parameters.epsilon = 1
    exact InitialGainSet.empty_factor _ _ _
  rw [factor_one, ENNReal.ofReal_one, one_mul]
  rfl

private theorem zeroPrior_root_le_firstLambda
    {d : ℕ} (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (s : ℕ) (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|) :
    s ≤ parameters.Lambda 1 := by
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    rw [compatible]
    omega
  exact ((parameters.A_terminal_spec s).mpr logRange).trans
    ((parameters.terminal_le_A dimension parameters.L_positive).trans
      (parameters.A_le_Lambda dimension parameters.L_positive))

/-- The actual i=0 summand of the original bad mass reaches the qualified
whole-class PLUS sum. The root-one index is valid for every original L;
the initial-sector normalization, ambient volume and all factorials are
the published physical ones. No class injection, L1, coverage, invariant
weight or desired rate is a caller premise. -/
theorem actualZeroPrior_weightedPhysicalBadMass_le_wholeClassPLUSSum
    {d : ℕ} (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|) :
    let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
    let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
    rootScale * (∑' n : ℕ, inverseFactorial n *
      ∫⁻ current : Configuration d (s + n) in
        section15PhysicalBadWordSource parameters.epsilon_positive
          (section15PhysicalSectorLabels (s + n)) (parameters.Lambda 1) parameters.Gamma
          (parameters.tau.1 : ℝ),
        ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
          parameters.Gamma parameters.tau.1 0 f0 (s + n) current|) ≤
      rootScale * (∑' target : ActualPositiveTruncationWholeClass
        (parameters.fParameters (firstLayerIndex parameters)) s, W target) := by
  dsimp only
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let W : ActualPositiveTruncationWholeClass (parameters.fParameters (firstLayerIndex parameters)) s → ℝ≥0∞ :=
    actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near
  have initialRead (N : ℕ) (current : Configuration d N) :
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive parameters.Lambda
        parameters.Gamma parameters.tau.1 0 f0 N current| =
      initialSectorDensity parameters.epsilon f0 current := by
    change ENNReal.ofReal |(initialSectorDensity parameters.epsilon f0 current).toReal| = _
    rw [abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (section4_initialSectorDensity_ne_top
        parameters.epsilon_positive f0 finite current)]
  have original := firstLayer_weightedPhysicalBadMass_le_associatedPLUSSourceClassSum
    parameters hd two f0 finite s (zeroPrior_root_le_firstLambda parameters compatible hd s logRange)
  have classBound : (∑' fiber : FirstLayerFullFiber parameters s, W (zeroPriorSourceToWholeClass fiber)) ≤
      ∑' target : ActualPositiveTruncationWholeClass
        (parameters.fParameters (firstLayerIndex parameters)) s, W target :=
    ENNReal.tsum_comp_le_tsum_of_injective zeroPriorSourceToWholeClass_injective W
  calc
    _ ≤ ∑' fiber : FirstLayerFullFiber parameters s,
        firstLayerAssociatedPLUSSourceWeight parameters f0 fiber := by
      simpa only [initialRead] using original
    _ = ∑' fiber : FirstLayerFullFiber parameters s, rootScale * W (zeroPriorSourceToWholeClass fiber) := by
      apply tsum_congr
      intro fiber
      exact zeroPrior_sourceWeight_eq_rootScale_wholeClassPLUS parameters hd two f0 finite fiber
    _ = rootScale * (∑' fiber : FirstLayerFullFiber parameters s, W (zeroPriorSourceToWholeClass fiber)) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl classBound

end
end Boltzmann.Estimates.Section6ActualZeroPriorLayerTruncationClassReadback
