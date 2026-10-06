module

public import Boltzmann.Estimates.Section15ClassCoverageSupply

/-!
# Section 15 class coverage: the positive-prior readback over supplied classes

Source: arXiv:2408.07818v3, equation (3.20) (printed page 34) with its proof
(printed pages 59--61), and the proof of Proposition 6.3 assuming
Proposition 15.1 (printed pages 178--179: only classes realized by the bad
dynamics are summed).

FRONT's positive-prior readback
(`exists_pos_positiveLayer_physicalBadMass_le_wholeClassPLUSSum_fixedScales`)
bounds the bad mass at the layer `i + 1` by an average over the actual
sources (E-provenanced top class, retained set, full lower source), and then
by the whole-class PLUS summed over ALL whole classes.  In the last step the
fibers over unattained classes are empty.  This module keeps the source
average and restricts the class sum to the classes that carry the Chapter 15
provenance clause (`WholeClassTopSupplied`):

* `exists_pos_positiveLayer_physicalBadMass_le_sourceAveragedPLUS_fixedScales`:
  the bad mass is bounded by the source-averaged whole-class PLUS plus the
  original residual term (the proof of FRONT's theorem, stopped one step
  earlier);
* `actualPositiveTruncationSource_averaged_le_wholeClassSum`: the fiberwise
  averaging for ANY weight on the whole classes;
* `exists_pos_positiveLayer_physicalBadMass_le_suppliedClassPLUSSum_fixedScales`:
  FRONT's statement with the class sum restricted to the supplied classes
  (written with `Set.indicator`, so the index type is unchanged).

The threshold, the root epsilon scale, the inverse tail factorials, the
original residual term and the physical width are those of FRONT's theorem.

Nonclaims: no bound of a whole-class PLUS or of a residual is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15ClassCoverage

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation Section5ActualResidualFamilyIteration
open Section6ActualPositiveLayerTruncationSplice
open Section6ActualPositiveLayerTruncationPhysicalCover
open Section6ActualPositiveLayerTruncationPaperSum
open Section6ActualPositiveLayerTruncationClassReadback
open Section6ActualTruncationPreviousCorrelationSource
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainFullSourcePaperSum
open Section6ActualPositiveLayerTruncationAmbientTail
open scoped NNReal ENNReal BigOperators

noncomputable section

/-! ## The fiberwise averaging for any class weight -/

/-- **The fiberwise averaging of the actual sources, for any weight on the
whole classes.**  The sources attaining one class number at most the order of
the top line automorphism group of their common top; the fibers over
unattained classes are empty. -/
theorem actualPositiveTruncationSource_averaged_le_wholeClassSum
    {d s : ℕ} {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L} (nextBound : i.1 + 1 ≤ parameters.L)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (weight : ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s →
      ℝ≥0∞) :
    (∑' source : ActualPositiveTruncationSource parameters i nextBound d s,
      (Nat.card (topLineAutomorphismGroup (Quotient.out source.1.1).1.molecule) : ℝ≥0∞)⁻¹ *
        weight (actualPositiveTruncationSourceToWholeClass nextBound two source)) ≤
      ∑' target : ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s,
        weight target := by
  let Source := ActualPositiveTruncationSource parameters i nextBound d s
  let Target := ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s
  let project : Source → Target := actualPositiveTruncationSourceToWholeClass nextBound two
  let inverseCard (source : Source) :=
    (Nat.card (topLineAutomorphismGroup (Quotient.out source.1.1).1.molecule) : ℝ≥0∞)⁻¹
  let term (source : Source) := inverseCard source * weight (project source)
  have fiberBound (target : Target) :
      (∑' source : project ⁻¹' {target}, term source.1) ≤ weight target := by
    by_cases attained : Nonempty (project ⁻¹' {target})
    · let base := Classical.choice attained
      let G := topLineAutomorphismGroup (Quotient.out base.1.1.1).1.molecule
      have sameTerm (source : project ⁻¹' {target}) :
          term source.1 = (Nat.card G : ℝ≥0∞)⁻¹ * weight target := by
        have sameClass : project source.1 = project base.1 := source.2.trans base.2.symm
        obtain ⟨iso⟩ : InitialGainMoleculeEquivalent
            (actualPositiveTruncationSourceRepresentative nextBound two source.1).1
            (actualPositiveTruncationSourceRepresentative nextBound two base.1).1 :=
          Quotient.exact sameClass
        have topEqual := actualPositiveTruncationSource_topClass_eq_of_wholeIso
          nextBound two source.1 base.1 iso
        change inverseCard source.1 * weight (project source.1) = _
        rw [source.2]
        unfold inverseCard
        rw [topEqual]
      have upper := actualPositiveTruncationSource_wholeFiber_card_le_topLineAutomorphismGroup
        nextBound two base.1
      have fiberUpper : Nat.card (project ⁻¹' {target}) ≤ Nat.card G := by
        change Nat.card {source : Source // project source = project base.1} ≤ Nat.card G at upper
        rw [base.2] at upper
        exact upper
      have castUpper : (Nat.card (project ⁻¹' {target}) : ℝ≥0∞) ≤ (Nat.card G : ℝ≥0∞) := by
        exact_mod_cast fiberUpper
      have ratio : (Nat.card (project ⁻¹' {target}) : ℝ≥0∞) * (Nat.card G : ℝ≥0∞)⁻¹ ≤ 1 :=
        (mul_le_mul' castUpper le_rfl).trans (ENNReal.mul_inv_le_one _)
      letI := Fintype.ofFinite (project ⁻¹' {target})
      calc
        _ = (Nat.card (project ⁻¹' {target}) : ℝ≥0∞) *
            ((Nat.card G : ℝ≥0∞)⁻¹ * weight target) := by
          simp_rw [sameTerm]
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Nat.card_eq_fintype_card]
        _ = ((Nat.card (project ⁻¹' {target}) : ℝ≥0∞) * (Nat.card G : ℝ≥0∞)⁻¹) * weight target :=
          (mul_assoc _ _ _).symm
        _ ≤ 1 * weight target := mul_le_mul' ratio le_rfl
        _ = weight target := one_mul _
    · letI : IsEmpty (project ⁻¹' {target}) := ⟨fun source => attained ⟨source⟩⟩
      simp
  change (∑' source : Source, term source) ≤ ∑' target : Target, weight target
  rw [← ENNReal.tsum_fiberwise term project]
  exact ENNReal.tsum_le_tsum fiberBound

/-- **The averaged actual sources reach only supplied classes.**  Every class
attained by an actual source has the provenance clause, so the source average
of the whole-class PLUS is at most the PLUS summed over the supplied
classes. -/
theorem actualPositiveTruncationSource_averagedPLUS_le_suppliedClassSum
    {d s : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L) :
    let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
    (∑' source : ActualPositiveTruncationSource parameters i nextBound d s,
      (Nat.card (topLineAutomorphismGroup (Quotient.out source.1.1).1.molecule) : ℝ≥0∞)⁻¹ *
        W (actualPositiveTruncationSourceToWholeClass nextBound two source)) ≤
      ∑' target : ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s,
        {target | WholeClassTopSupplied d parameters.epsilon parameters.Gamma target}.indicator
          W target := by
  intro W
  let supplied : Set (ActualPositiveTruncationWholeClass
      (parameters.fParameters (nextIndex i nextBound)) s) :=
    {target | WholeClassTopSupplied d parameters.epsilon parameters.Gamma target}
  have same (source : ActualPositiveTruncationSource parameters i nextBound d s) :
      W (actualPositiveTruncationSourceToWholeClass nextBound two source) =
        supplied.indicator W (actualPositiveTruncationSourceToWholeClass nextBound two source) :=
    (Set.indicator_of_mem
      (actualSourceToWholeClass_topSupplied nextBound two parameters.Gamma source) W).symm
  calc
    _ = ∑' source : ActualPositiveTruncationSource parameters i nextBound d s,
        (Nat.card (topLineAutomorphismGroup (Quotient.out source.1.1).1.molecule) : ℝ≥0∞)⁻¹ *
          supplied.indicator W (actualPositiveTruncationSourceToWholeClass nextBound two source) :=
      tsum_congr (fun source => by rw [same source])
    _ ≤ _ := actualPositiveTruncationSource_averaged_le_wholeClassSum nextBound two
      (supplied.indicator W)

/-! ## The positive-prior bad mass -/

private theorem root_le_nextLambda
    {d : ℕ} (parameters : Proposition325Parameters)
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (i : PositiveCumulantLayerIndex parameters.L)
    (nextBound : i.1 + 1 ≤ parameters.L) (s : ℕ)
    (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|) :
    s ≤ parameters.Lambda (i.1 + 1) := by
  have dimension : 1 ≤ parameters.scaleDimension := by
    change parameters.scaleDimension = d at compatible
    rw [compatible]
    omega
  exact ((parameters.A_terminal_spec s).mpr logRange).trans
    ((parameters.terminal_le_A dimension nextBound).trans
      (parameters.A_le_Lambda dimension nextBound))

/-- FRONT's finite `H`/source sum of one top class is its row sum of the
whole-class PLUS. -/
private theorem fullPLUSSum_readback
    {d s : ℕ} {parameters : Proposition325Parameters}
    {i : PositiveCumulantLayerIndex parameters.L}
    (nextBound : i.1 + 1 ≤ parameters.L) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextIndex i nextBound)) s) :
    let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
      parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
    actualPositiveLayerTruncationFullPLUSSum nextBound (Quotient.out fiber.1).1
      (Quotient.out fiber.1).2.2.2.2 hd two f0 finite convention
      (Quotient.out fiber.1).2.1 (Quotient.out fiber.1).2.2.2.1 =
      ∑' row : Σ H : RetainedSets (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
          FullSource parameters i H.1,
        W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, row⟩) := by
  dsimp only
  let M : Definition57OneLayerMolecule (i.1 + 1) := (Quotient.out fiber.1).1
  let roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s :=
    (Quotient.out fiber.1).2.2.2.2
  let W : ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s → ℝ≥0∞ :=
    actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
    parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
  change actualPositiveLayerTruncationFullPLUSSum nextBound M roots hd two f0 finite convention
    (Quotient.out fiber.1).2.1 (Quotient.out fiber.1).2.2.2.1 =
    ∑' row : Σ H : RetainedSets M.molecule.data.incidence.lineCount, FullSource parameters i H.1,
      W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, row⟩)
  rw [ENNReal.tsum_sigma
    (fun (H : RetainedSets M.molecule.data.incidence.lineCount) (source : FullSource parameters i H.1) =>
      W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, ⟨H, source⟩⟩))]
  simp_rw [tsum_fintype]
  unfold actualPositiveLayerTruncationFullPLUSSum
  apply Finset.sum_congr rfl
  intro H _
  apply Finset.sum_congr rfl
  intro source _
  rfl

/-- **The positive-prior bad mass at the source-averaged level.**  The
original bad-sector mass, with the original factorial and root epsilon, is
bounded by the root-scaled average over the actual sources of the whole-class
PLUS of the class each source attains, plus the actual strictly earlier
residual weighted by the original orbit average.  This is the proof of
`exists_pos_positiveLayer_physicalBadMass_le_wholeClassPLUSSum_fixedScales`
before its last step. -/
theorem exists_pos_positiveLayer_physicalBadMass_le_sourceAveragedPLUS_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        (compatible : parameters.DimensionCompatible d) → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
            (s : ℕ), (s : ℝ) ≤ |Real.log parameters.epsilon| →
            let C := actualSourceTopClass d parameters.epsilon parameters.tau
              (parameters.fParameters (nextIndex i nextBound)) s
            let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
            let prior := actualTruncatedInitialSector hd parameters.epsilon_positive
              parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0
            let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
              parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
            rootScale * (∑' n : ℕ, inverseFactorial n *
              ∫⁻ current : Configuration d (s + n) in
                section15PhysicalBadWordSource parameters.epsilon_positive
                  (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1))
                  parameters.Gamma (parameters.tau.1 : ℝ),
                ENNReal.ofReal |prior (s + n) current|) ≤
              rootScale * (∑' source : ActualPositiveTruncationSource parameters i nextBound d s,
                (Nat.card (topLineAutomorphismGroup (Quotient.out source.1.1).1.molecule) : ℝ≥0∞)⁻¹ *
                  W (actualPositiveTruncationSourceToWholeClass nextBound two source)) +
              ∑' fiber : C,
                (Nat.card (topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule) : ℝ≥0∞)⁻¹ *
                  (ENNReal.ofReal (associatedIntegralEpsilonFactor d
                    (Quotient.out fiber.1).1.molecule.data parameters.epsilon) *
                    ENNReal.ofReal (∫ current : Configuration d
                      (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
                      |actualLayerResidualFamily parameters hd two f0 i.1
                        (Quotient.out fiber.1).1.molecule.data.incidence.lineCount current|)) := by
  obtain ⟨epsilon0, positive0, paper⟩ :=
    exists_pos_actualPositiveTruncationCorrelationSource_le_fullPLUSSum_fixedScales
      d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial convention i nextBound s logRange
  dsimp only
  let C := actualSourceTopClass d parameters.epsilon parameters.tau
    (parameters.fParameters (nextIndex i nextBound)) s
  let Source := ActualPositiveTruncationSource parameters i nextBound d s
  let representative (fiber : C) := Quotient.out fiber.1
  let M (fiber : C) := (representative fiber).1
  let roots (fiber : C) := (representative fiber).2.2.2.2
  let inverseCard (fiber : C) := (Nat.card (topLineAutomorphismGroup (M fiber).molecule) : ℝ≥0∞)⁻¹
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let W : ActualPositiveTruncationWholeClass (parameters.fParameters (nextIndex i nextBound)) s →
      ℝ≥0∞ := actualPositiveTruncationWholeClassPLUS
    parameters.epsilon parameters.epsilon_positive parameters.tau
    (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
  let prior := actualTruncatedInitialSector hd parameters.epsilon_positive
    parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0
  let badMass (n : ℕ) := ∫⁻ current : Configuration d (s + n) in
    section15PhysicalBadWordSource parameters.epsilon_positive
      (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1))
      parameters.Gamma (parameters.tau.1 : ℝ), ENNReal.ofReal |prior (s + n) current|
  let orbitMass (fiber : C) (n : ℕ) :=
    ∑' orbit : topPlacementOrbit (s + n) (M fiber).molecule,
      ∫⁻ current : Configuration d (s + n) in
        topPlacementPhysicalEvent parameters.epsilon parameters.tau (M fiber) s (roots fiber)
          (Quotient.out orbit), ENNReal.ofReal |prior (s + n) current|
  let tail (fiber : C) := ∑' n : ℕ, inverseFactorial n * rootScale * orbitMass fiber n
  let plus (fiber : C) := actualPositiveLayerTruncationFullPLUSSum nextBound (M fiber)
    (roots fiber) hd two f0 finite convention
    (representative fiber).2.1 (representative fiber).2.2.2.1
  let residual (fiber : C) :=
    ENNReal.ofReal (associatedIntegralEpsilonFactor d (M fiber).molecule.data parameters.epsilon) *
      ENNReal.ofReal (∫ current : Configuration d (M fiber).molecule.data.incidence.lineCount,
        |actualLayerResidualFamily parameters hd two f0 i.1
          (M fiber).molecule.data.incidence.lineCount current|)
  have rootBound := root_le_nextLambda parameters compatible hd i nextBound s logRange
  have cover (n : ℕ) : badMass n ≤ ∑' fiber : C, orbitMass fiber n :=
    positiveLayer_badMass_le_orbitSum parameters hd two i nextBound rootBound f0
  have sourceBound (fiber : C) :
      tail fiber ≤ rootScale * (inverseCard fiber * plus fiber) + inverseCard fiber * residual fiber := by
    have orbit := positiveLayer_physicalSource_orbitSeries_eq_correlationMass
      parameters hd two f0 finite i nextBound fiber
    have current := paper parameters compatible sameL small two f0 finite spatial convention
      i nextBound s (M fiber) (roots fiber)
      (representative fiber).2.1 (representative fiber).2.2.2.1
    dsimp only at orbit current
    calc
      tail fiber = inverseCard fiber *
          (ENNReal.ofReal (associatedIntegralEpsilonFactor d (M fiber).molecule.data parameters.epsilon) *
            ENNReal.ofReal (∫ current : Configuration d (M fiber).molecule.data.incidence.lineCount in
              definition73PhysicalLabeledReductionTimeSet (M fiber).molecule.data
                parameters.epsilon parameters.tau
                (remark513CanonicalPhysicalNormalizedLineLabeling (M fiber) s (roots fiber))
                (definition73RealAssociatedTimeDomain (M fiber).molecule.data.layers parameters.tau),
              |actualSignedCorrelation parameters.epsilon prior
                (M fiber).molecule.data.incidence.lineCount current|)) := by
        exact orbit
      _ ≤ inverseCard fiber * (rootScale * plus fiber + residual fiber) :=
        mul_le_mul' le_rfl current.2
      _ = rootScale * (inverseCard fiber * plus fiber) + inverseCard fiber * residual fiber := by
        rw [mul_add]
        congr 1
        ac_rfl
  have averagedRead : (∑' fiber : C, inverseCard fiber * plus fiber) =
      ∑' source : Source,
        inverseCard source.1 * W (actualPositiveTruncationSourceToWholeClass nextBound two source) := by
    calc
      _ = ∑' fiber : C, ∑' row : Σ H : RetainedSets (M fiber).molecule.data.incidence.lineCount,
          FullSource parameters i H.1,
          inverseCard fiber * W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, row⟩) := by
        apply tsum_congr
        intro fiber
        have read := fullPLUSSum_readback nextBound hd two f0 finite convention fiber
        change plus fiber = _ at read
        rw [read]
        exact ENNReal.tsum_mul_left.symm
      _ = _ := (ENNReal.tsum_sigma
        (fun (fiber : C) (row : Σ H : RetainedSets (M fiber).molecule.data.incidence.lineCount,
          FullSource parameters i H.1) =>
          inverseCard fiber * W (actualPositiveTruncationSourceToWholeClass nextBound two ⟨fiber, row⟩))).symm
  change rootScale * (∑' n, inverseFactorial n * badMass n) ≤
    rootScale * (∑' source : Source,
      inverseCard source.1 * W (actualPositiveTruncationSourceToWholeClass nextBound two source)) +
      ∑' fiber : C, inverseCard fiber * residual fiber
  calc
    _ = ∑' n : ℕ, inverseFactorial n * rootScale * badMass n := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr (fun _ => by ac_rfl)
    _ ≤ ∑' n : ℕ, ∑' fiber : C,
        inverseFactorial n * rootScale * orbitMass fiber n := by
      apply ENNReal.tsum_le_tsum
      intro n
      calc
        _ ≤ (inverseFactorial n * rootScale) * (∑' fiber : C, orbitMass fiber n) :=
          mul_le_mul' le_rfl (cover n)
        _ = _ := by rw [ENNReal.tsum_mul_left]
    _ = ∑' fiber : C, tail fiber := ENNReal.tsum_comm
    _ ≤ ∑' fiber : C,
        (rootScale * (inverseCard fiber * plus fiber) + inverseCard fiber * residual fiber) :=
      ENNReal.tsum_le_tsum sourceBound
    _ = rootScale * (∑' fiber : C, inverseCard fiber * plus fiber) +
        ∑' fiber : C, inverseCard fiber * residual fiber := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ = _ := by rw [averagedRead]

/-- **The positive-prior bad mass over the supplied classes.**  FRONT's
`exists_pos_positiveLayer_physicalBadMass_le_wholeClassPLUSSum_fixedScales`
with the class sum restricted to the classes that carry the Chapter 15
provenance clause.  Same threshold, root scale, factorials, residual term and
physical width. -/
theorem exists_pos_positiveLayer_physicalBadMass_le_suppliedClassPLUSSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        (compatible : parameters.DimensionCompatible d) → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (i : PositiveCumulantLayerIndex parameters.L) (nextBound : i.1 + 1 ≤ parameters.L)
            (s : ℕ), (s : ℝ) ≤ |Real.log parameters.epsilon| →
            let C := actualSourceTopClass d parameters.epsilon parameters.tau
              (parameters.fParameters (nextIndex i nextBound)) s
            let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
            let prior := actualTruncatedInitialSector hd parameters.epsilon_positive
              parameters.Lambda parameters.Gamma parameters.tau.1 i.1 f0
            let W := actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
              parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) convention
            rootScale * (∑' n : ℕ, inverseFactorial n *
              ∫⁻ current : Configuration d (s + n) in
                section15PhysicalBadWordSource parameters.epsilon_positive
                  (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (i.1 + 1))
                  parameters.Gamma (parameters.tau.1 : ℝ),
                ENNReal.ofReal |prior (s + n) current|) ≤
              rootScale * (∑' target : ActualPositiveTruncationWholeClass
                  (parameters.fParameters (nextIndex i nextBound)) s,
                {target | WholeClassTopSupplied d parameters.epsilon parameters.Gamma target}.indicator
                  W target) +
              ∑' fiber : C,
                (Nat.card (topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule) : ℝ≥0∞)⁻¹ *
                  (ENNReal.ofReal (associatedIntegralEpsilonFactor d
                    (Quotient.out fiber.1).1.molecule.data parameters.epsilon) *
                    ENNReal.ofReal (∫ current : Configuration d
                      (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
                      |actualLayerResidualFamily parameters hd two f0 i.1
                        (Quotient.out fiber.1).1.molecule.data.incidence.lineCount current|)) := by
  obtain ⟨epsilon0, positive0, averaged⟩ :=
    exists_pos_positiveLayer_physicalBadMass_le_sourceAveragedPLUS_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial convention i nextBound s logRange
  have bound := averaged parameters compatible sameL small two f0 finite spatial convention
    i nextBound s logRange
  have supplied := actualPositiveTruncationSource_averagedPLUS_le_suppliedClassSum (s := s)
    parameters hd two f0 finite convention i nextBound
  dsimp only at bound supplied ⊢
  exact bound.trans (add_le_add (mul_le_mul' le_rfl supplied) le_rfl)

end
end Boltzmann.Estimates.Section15ClassCoverage
