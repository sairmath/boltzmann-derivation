module

public import Boltzmann.Main.Proposition518Equation579H0FAZeroCumulantMaxwellianExcludedOverlapLogRate

/-!
# Finite integral of the canonical-`H0` `f^A(0)` cumulant majorant

## Source map

Proposition 3.25, equation (3.16) on printed page 34 identifies `f^A(0)`
with the normalized initial one-particle density.  Proposition 5.18 and
equation (5.71) on printed page 54, followed by equations (5.79)--(5.82) on
printed pages 55--56, motivate the finite sum over nonempty target carriers
`H0`, retained carriers `H1`, certified Penrose outputs `F`, and complete
molecule initial-link factors.

Every deterministic factor selected from equation (3.9) is either `1` or
`epsilon ^ upsilon`.  Since the parameter record has `0 < epsilon < 1` and
`upsilon > 0`, every complete finite initial-link product is at most one.
The exact branch count below retains the literal nonempty-`H0` filter, every
`H1`, the certified output subtype, and the equality
`h0Candidate F = H0`; it replaces no carrier by a cardinality surrogate.

For each target, the tensor on `H0` multiplied by the complementary tensor is
the full `f^A(0)` tensor.  Equation (3.16), the exact paper-label coordinate
equivalence, and probability normalization give that full tensor integral
mass one.  Consequently the complete all-target majorant integral is bounded
by the finite real branch count.  This domination uses `lintegral_mono` and
does not require measurability of the supplied source configuration maps.

The terminal theorem composes this finite majorant estimate with the committed
Maxwellian excluded-overlap rate from Step 5 on printed page 62.  It bounds the
genuine generated zero-time correlation error by the finite branch count plus
`epsilon ^ targetRate`, without changing the threshold dependencies or any
representation or source premise.

## Scope boundary

The branch count is finite but is not proved epsilon-small.  Thus the terminal
right-hand side is finite, but it is not a decaying zero-time rate even when
the caller chooses `0 < targetRate`.  A positive rate for the molecule term
would require a forest/local-mass integral estimate not present here.

The source bridge permits an arbitrary `configurationMap` and records no
measurability field for it.  This module therefore proves an extended-integral
bound, but asserts neither `AEMeasurable` nor `Integrable` for the real
majorant.  It constructs neither cumulant representations nor bottom-forest
sources, and it infers no termwise fact from an aggregate identity.  It does
not prove equation (5.71), complete equation (5.82), Proposition 5.18, a
zero-time epsilon rate, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem equation579InitialLinkDistanceFactor_le_one
    (convention : InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon separation : ℝ}
    (hepsilon : 0 ≤ epsilon) (hepsilonOne : epsilon ≤ 1) :
    initialLinkDistanceFactor convention d epsilon separation ≤ 1 := by
  rcases
      initialLinkDistanceFactor_satisfies_printed_relation convention d epsilon
        separation with hnear | hfar
  · rw [hnear.2]
  · rw [hfar.2]
    exact Real.rpow_le_one hepsilon hepsilonOne
      (initialLinkUpsilon_pos d).le

private theorem equation579InitialLinkFactor_le_one
    {d : ℕ} {molecule : MoleculeData}
    (wellFormed : molecule.WellFormed)
    (labels : NormalizedLineLabeling molecule.incidence)
    (boundary : molecule.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (z : Boltzmann.Configuration d molecule.incidence.lineCount) :
    initialLinkFactor wellFormed labels boundary epsilon z ≤ 1 := by
  unfold initialLinkFactor
  apply Finset.prod_le_one₀
  · intro link _
    exact (initialLinkDistanceFactor_pos (boundary link) hepsilon).le
  · intro link _
    exact equation579InitialLinkDistanceFactor_le_one (boundary link)
      hepsilon.le hepsilonOne

/-- The exact finite real count of certified branches retained across all
nonempty canonical targets. -/
noncomputable def equation579AllNonemptyH0RetainedBranchCount
    (s : ℕ) : ℝ := by
  classical
  exact ∑ H0 ∈ (Finset.univ : Finset (PaperLabelSubset s)).filter
      (fun H0 ↦ H0.1.Nonempty),
    ∑ H1 : PaperLabelSubset s,
      ∑ F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)},
        if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
            (equation579UnorderedPenroseSpecification H1) F = H0 then
          1
        else 0

private theorem
    oneParticleTensorComplement_mul_equation579H0Tensor_eq_full
    {d s : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (hf : ∀ w, 0 ≤ f w) (H0 : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    |oneParticleTensorComplement f H0.1 z| *
        (∏ label : {label : ℕ // label ∈ H0.1},
          f (restrictPaperConfiguration H0 z label)) =
      oneParticleTensorComplement f ∅ z := by
  classical
  rw [abs_of_nonneg]
  · rw [oneParticleTensorComplement_eq_prod]
    change
      (∏ k : {label : PaperParticleLabel s // label.1 ∉ H0.1},
          f (z k.1)) *
          (∏ label : {label : ℕ // label ∈ H0.1},
            f (restrictPaperConfiguration H0 z label)) =
        ∏ label : PaperParticleLabel s, f (z label)
    have hinside :
        (∏ label : {label : ℕ // label ∈ H0.1},
            f (restrictPaperConfiguration H0 z label)) =
          ∏ label : {label : PaperParticleLabel s // label.1 ∈ H0.1},
            f (z label.1) := by
      rw [← Equiv.prod_comp (paperLabelSubtypeEquiv H0)
        (fun label : {label : ℕ // label ∈ H0.1} ↦
          f (restrictPaperConfiguration H0 z label))]
      rfl
    rw [hinside, mul_comm]
    simpa using
      (Fintype.prod_subtype_mul_prod_subtype
        (fun label : PaperParticleLabel s ↦ label.1 ∈ H0.1)
        (fun label ↦ f (z label)))
  · unfold oneParticleTensorComplement
    apply Finset.prod_nonneg
    intro label _
    split
    · norm_num
    · exact hf _

private theorem
    equation579H0RetainedMoleculeInitialLinkFactorSum_le_branchCountAt
    {d s : ℕ} {parameters : Proposition325Parameters}
    (H0 : PaperLabelSubset s)
    (family : (H1 : PaperLabelSubset s) →
      (F : {output : Equation579UnorderedPenroseForest H1 //
        output ∈ (equation579UnorderedPenroseSpecification H1).range
          (equation579UnorderedPenrosePossibleEdges H1)}) →
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
          (equation579UnorderedPenroseSpecification H1) F = H0 →
        Equation579RetainedMoleculeTerm (d := d) H1 F)
    (z : PaperConfiguration d s) :
    equation579H0RetainedMoleculeInitialLinkFactorSum
        (parameters := parameters) H0 family z ≤
      ∑ H1 : PaperLabelSubset s,
        ∑ F : {output : Equation579UnorderedPenroseForest H1 //
          output ∈ (equation579UnorderedPenroseSpecification H1).range
            (equation579UnorderedPenrosePossibleEdges H1)},
          if (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
              (equation579UnorderedPenroseSpecification H1) F = H0 then
            1
          else 0 := by
  classical
  unfold equation579H0RetainedMoleculeInitialLinkFactorSum
  apply Finset.sum_le_sum
  intro H1 _
  apply Finset.sum_le_sum
  intro F _
  by_cases hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0
  · simp only [hH0, ite_true]
    exact equation579InitialLinkFactor_le_one
      (family H1 F hH0).moleculeWellFormed
      (family H1 F hH0).labels (family H1 F hH0).boundary
      parameters.epsilon_positive parameters.epsilon_lt_one.le _
  · simp [hH0]

/-- The exact all-target molecule majorant is pointwise dominated by the full
`f^A(0)` tensor times the retained certified-branch count. -/
theorem
    proposition518LayerZeroAllH0FAZeroCumulantMajorant_le_fullTensor_mul_retainedBranchCount
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes)
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s)
    (z : PaperConfiguration d s) :
    proposition518LayerZeroNonemptyCumulantMajorant data
        (equation579AllH0FAZeroCumulantMoleculeMajorant data sources) z ≤
      oneParticleTensorComplement (data.fA 0) ∅ z *
        equation579AllNonemptyH0RetainedBranchCount s := by
  classical
  have hfA : ∀ w, 0 ≤ data.fA 0 w := by
    intro w
    rw [h316.1 w]
    exact data.initialOneParticleDensityReal_nonnegative w
  unfold proposition518LayerZeroNonemptyCumulantMajorant
    equation579AllNonemptyH0RetainedBranchCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro H0 hH0
  have hnonempty : H0.1.Nonempty := (Finset.mem_filter.mp hH0).2
  rw [equation579AllH0FAZeroCumulantMoleculeMajorant, dite_eq_left hnonempty]
  unfold equation579H0FAZeroCumulantMoleculeMajorant
    equation579H0FAZeroRealTensor
  rw [← mul_assoc,
    oneParticleTensorComplement_mul_equation579H0Tensor_eq_full
      (data.fA 0) hfA H0 z]
  apply mul_le_mul_of_nonneg_left
  · exact equation579H0RetainedMoleculeInitialLinkFactorSum_le_branchCountAt
      H0
      (fun H1 F hH0 ↦
        equation579RetainedMoleculeTerm_of_bottomForestSource
          (sources H0 hnonempty H1 F hH0)) z
  · unfold oneParticleTensorComplement
    apply Finset.prod_nonneg
    intro label _
    simpa using hfA (z label)

private theorem equation579AllNonemptyH0RetainedBranchCount_nonnegative
    (s : ℕ) :
    0 ≤ equation579AllNonemptyH0RetainedBranchCount s := by
  classical
  unfold equation579AllNonemptyH0RetainedBranchCount
  apply Finset.sum_nonneg
  intro H0 _
  apply Finset.sum_nonneg
  intro H1 _
  apply Finset.sum_nonneg
  intro F _
  split <;> norm_num

private theorem
    ofReal_oneParticleTensorComplement_fAZero_empty_eq_productDensity
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes)
    (h316 : Proposition325Equation316 data classes integrals)
    (z : PaperConfiguration d s) :
    ENNReal.ofReal (oneParticleTensorComplement (data.fA 0) ∅ z) =
      productDensity data.initialOneParticleDensity
        (paperConfigurationToConfiguration z) := by
  have hfull :
      oneParticleTensorComplement (data.fA 0) ∅ z =
        ∏ i : Fin s,
          data.fA 0 (paperConfigurationToConfiguration z i) := by
    have h := oneParticleTensorComplement_empty_symm_apply
      (data.fA 0) (paperConfigurationToConfiguration z)
    simpa [paperConfigurationToConfiguration] using h
  rw [hfull]
  rw [ENNReal.ofReal_prod_of_nonneg]
  · unfold productDensity
    apply Finset.prod_congr rfl
    intro i _
    exact (initialOneParticleDensity_eq_ofReal_fA_zero h316 _).symm
  · intro i _
    rw [h316.1]
    exact data.initialOneParticleDensityReal_nonnegative _

/-- The complete all-target majorant has finite extended integral, bounded by
the exact retained certified-branch count.  No measurability of the arbitrary
source configuration maps is required for this domination theorem. -/
theorem
    lintegral_proposition518LayerZeroAllH0FAZeroCumulantMajorant_le_ofReal_retainedBranchCount
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes)
    (h316 : Proposition325Equation316 data classes integrals)
    (sources : Equation579NonemptyH0BottomForestSourceFamily d s) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant data
            (equation579AllH0FAZeroCumulantMoleculeMajorant data sources) z)
          ∂volume) ≤
      ENNReal.ofReal
        (equation579AllNonemptyH0RetainedBranchCount s) := by
  let count : ℝ := equation579AllNonemptyH0RetainedBranchCount s
  have hcount : 0 ≤ count :=
    equation579AllNonemptyH0RetainedBranchCount_nonnegative s
  calc
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          (proposition518LayerZeroNonemptyCumulantMajorant data
            (equation579AllH0FAZeroCumulantMoleculeMajorant data sources) z)
          ∂volume) ≤
        ∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal count *
            productDensity data.initialOneParticleDensity
              (paperConfigurationToConfiguration z) ∂volume := by
      apply lintegral_mono
      intro z
      calc
        ENNReal.ofReal
            (proposition518LayerZeroNonemptyCumulantMajorant data
              (equation579AllH0FAZeroCumulantMoleculeMajorant data sources) z) ≤
          ENNReal.ofReal
            (oneParticleTensorComplement (data.fA 0) ∅ z * count) :=
          ENNReal.ofReal_le_ofReal
            (proposition518LayerZeroAllH0FAZeroCumulantMajorant_le_fullTensor_mul_retainedBranchCount
              data classes integrals h316 sources z)
        _ = ENNReal.ofReal count *
            productDensity data.initialOneParticleDensity
              (paperConfigurationToConfiguration z) := by
          rw [show oneParticleTensorComplement (data.fA 0) ∅ z * count =
              count * oneParticleTensorComplement (data.fA 0) ∅ z by
            ac_rfl,
            ENNReal.ofReal_mul hcount,
            ofReal_oneParticleTensorComplement_fAZero_empty_eq_productDensity
              data classes integrals h316]
    _ = ENNReal.ofReal count *
        (∫⁻ z : PaperConfiguration d s,
          productDensity data.initialOneParticleDensity
            (paperConfigurationToConfiguration z) ∂volume) := by
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal count *
        (∫⁻ z : Boltzmann.Configuration d s,
          productDensity data.initialOneParticleDensity z ∂volume) := by
      rw [(measurePreserving_paperConfigurationToConfiguration d s).lintegral_comp
        (measurable_productDensity
          data.initialOneParticleDensity.measurable_toFun)]
    _ = ENNReal.ofReal count := by
      rw [lintegral_productDensity_eq_one, mul_one]

/-- The Maxwellian zero-time actual-cumulant endpoint has a finite terminal
right-hand side: the exact retained-branch count plus the independent
excluded-overlap epsilon power.  The count itself carries no epsilon rate. -/
theorem
    exists_pos_correlationErrorL1_zero_le_allH0FAZeroRetainedBranchCount_add_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
    (d L : ℕ) (beta A targetRate : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta)
    (hrate : targetRate < (d : ℝ)) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (T : ℝ), 0 ≤ T →
        ∀ (parameters : Proposition325Parameters),
          parameters.DimensionCompatible d → parameters.L = L →
          parameters.epsilon ≤ epsilon0 →
          ∀ (data : Proposition325Dependencies d parameters)
            (classes : Proposition325ClassEnumerations parameters)
            (integrals : Proposition325IntegralRealizations d parameters
              data.fA classes),
            Proposition325Equation316 data classes integrals →
            ∀ (initial : Proposition325InitialLaw d parameters)
              (originalFlow : Proposition325OriginalFlowRealization d),
              data.MatchesInitialLaw initial →
              data.MatchesOriginalFlow initial originalFlow →
              Proposition325Equation315 data →
              Proposition325Equation318 data classes integrals →
              Proposition325LayerZeroTruncationMatch data →
              Proposition325EmptyCumulant data →
              ∀ (f : TimeDependentDensity d),
                PaperBoltzmannSolution T
                    (fun w ↦ data.initialOneParticleDensity w) f →
                maxwellianEssSupBound beta A f T →
                ∀ {s : ℕ}, 1 ≤ s →
                  (s : ℝ) ≤ |Real.log parameters.epsilon| →
                  (∀ (H0 : PaperLabelSubset s), H0.1.Nonempty →
                    Proposition518Equation579H0TensorAmbientSeriesCumulantRepresentationAt
                      data H0) →
                  ∀ (_sources :
                    Equation579NonemptyH0BottomForestSourceFamily d s),
                    correlationErrorL1 parameters.epsilon
                        (originalGrandCanonicalEvolution
                          originalFlow.regularity
                          originalFlow.dimension_at_least_two
                          parameters.epsilon_positive
                          initial.oneParticleDensity)
                        s 0 initial.oneParticleDensity ≤
                      ENNReal.ofReal
                          (equation579AllNonemptyH0RetainedBranchCount s) +
                        ENNReal.ofReal
                          (parameters.epsilon ^ targetRate) := by
  obtain ⟨epsilon0, hepsilon0, hzeroTime⟩ :=
    exists_pos_correlationErrorL1_zero_le_allH0FAZeroCumulantMoleculeMajorantIntegral_add_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales
      d L beta A targetRate hd hbeta hrate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro T hT parameters hdimension hL hepsilon data classes integrals h316
    initial originalFlow hinitial hflow h315 h318 hzero hEmpty f solution hmax
    s hs1 hslog representations _sources
  have hbase := hzeroTime T hT parameters hdimension hL hepsilon data classes
    integrals h316 initial originalFlow hinitial hflow h315 h318 hzero hEmpty
      f solution hmax hs1 hslog representations _sources
  have hmajorant :=
    lintegral_proposition518LayerZeroAllH0FAZeroCumulantMajorant_le_ofReal_retainedBranchCount
      data classes integrals h316 _sources
  exact hbase.trans (add_le_add hmajorant le_rfl)

#print axioms equation579AllNonemptyH0RetainedBranchCount
#print axioms
  proposition518LayerZeroAllH0FAZeroCumulantMajorant_le_fullTensor_mul_retainedBranchCount
#print axioms
  lintegral_proposition518LayerZeroAllH0FAZeroCumulantMajorant_le_ofReal_retainedBranchCount
#print axioms
  exists_pos_correlationErrorL1_zero_le_allH0FAZeroRetainedBranchCount_add_rpow_of_paperSolution_maxwellianEssSupBound_of_cast_le_log_fixedScales

end

end Boltzmann.Main
