module

public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality
public import Boltzmann.HardSphere.Proposition512Equation539PhysicalTailOrbitPostL1Bridge

/-!
# A concrete pointwise norm majorant for the regular equation-(5.38) tail

For a factorized realization of equation (5.29), the complete prescribed-flow
fiber over an output configuration is finite: this follows from the stored
summability of every raw fiber sum, applied to the constant function one.
Consequently the triangle inequality gives a pointwise majorant by the
unsigned prescribed-flow operator.  The absolute value of the finite
`AL'(F)` multiplier is retained because the factorized realization does not
assert that this multiplier is bounded by one.

The two public declarations below specialize that algebraic estimate to the
literal regular equation-(5.38) tail summand on its selected normalized
physical chart.  They do not assert almost-everywhere strong measurability or
the infinite-`k` `L1` summability boundary required to interchange the tail
series and the non-root integral; those remain separate analytic obligations.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

namespace Definition510Equation529CarrierExactFactorizedRealization

/-- The unsigned prescribed-flow operator with the absolute equation-(5.29)
`AL'(F)` multiplier retained. -/
private noncomputable def weightedUnsignedMajorant
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (M : Definition57OneLayerMolecule ell) :
    Definition57LinearOperator
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount) :=
  (realization.associated M).unsignedOperator.comp
    (definition57MultiplicationOperator
      (fun configuration ↦
        |realization.allowedPrimeFactors.multiplier M configuration|))

private theorem abs_overlapAtomSign (data : MoleculeData) :
    |overlapAtomSign data| = 1 := by
  rcases overlapAtomSign_eq_one_or_neg_one data with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num

/-- The finite-fiber triangle inequality for the concrete factorized
equation-(5.29) operator. -/
private theorem artificialPenroseOperator_abs_le_weightedUnsignedMajorant
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (M : Definition57OneLayerMolecule ell)
    (truncated_eq : ∀ configuration,
      realization.truncatedFactors.multiplier M configuration =
        (realization.associated M).moleculeIndicator configuration)
    (f : Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    |realization.toPresentation.artificialPenroseOperator M f output| ≤
      realization.weightedUnsignedMajorant M
        (fun configuration ↦ |f configuration|) output := by
  let associated := realization.associated M
  let allowed := realization.allowedPrimeFactors.multiplier M
  let Fiber := ModifiedFlowPreimage associated.flow.dynamics.realization
    (associatedTransportTime M.molecule.data tau.1) output
  letI : Finite Fiber := by
    apply Finite.of_summable_const (b := (1 : ℝ)) zero_lt_one
    exact associated.rawSummable (fun _ ↦ (1 : ℝ)) output
  letI : Fintype Fiber := Fintype.ofFinite Fiber
  have transport_eq_sum : ∀
      (g : Definition57Function
        (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)),
      associated.transportOperator g output = ∑ input : Fiber, g input.1 := by
    intro g
    change modifiedFlowOperator associated.flow.dynamics.realization
        (associatedTransportTime M.molecule.data tau.1) g
          (associated.rawSummable g) output = _
    rw [modifiedFlowOperator_eq_tsum, tsum_fintype]
  have unsigned_eq_sum : ∀
      (g : Definition57Function
        (Boltzmann.Configuration d M.molecule.data.incidence.lineCount)),
      associated.unsignedOperator g output =
        ∑ input : Fiber, associated.moleculeIndicator input.1 * g input.1 := by
    intro g
    change associated.transportOperator
      (fun configuration ↦ associated.moleculeIndicator configuration *
        g configuration) output = _
    exact transport_eq_sum _
  rw [Definition510Equation529CarrierExactPresentation.artificialPenroseOperator_apply]
  change
    |overlapAtomSign M.molecule.data *
        associated.transportOperator
          (fun configuration ↦
            realization.truncatedFactors.multiplier M configuration *
              (allowed configuration * f configuration)) output| ≤
      associated.unsignedOperator
        (fun configuration ↦ |allowed configuration| * |f configuration|)
        output
  rw [abs_mul, abs_overlapAtomSign, one_mul, transport_eq_sum,
    unsigned_eq_sum]
  calc
    |∑ input : Fiber,
        realization.truncatedFactors.multiplier M input.1 *
          (allowed input.1 * f input.1)| ≤
        ∑ input : Fiber,
          |realization.truncatedFactors.multiplier M input.1 *
            (allowed input.1 * f input.1)| := by
      simpa using Finset.abs_sum_le_sum_abs
        (fun input : Fiber ↦
          realization.truncatedFactors.multiplier M input.1 *
            (allowed input.1 * f input.1)) Finset.univ
    _ = ∑ input : Fiber,
        associated.moleculeIndicator input.1 *
          (|allowed input.1| * |f input.1|) := by
      apply Finset.sum_congr rfl
      intro input _
      rw [truncated_eq]
      rcases moleculeReductionIndicator_mem_zero_one associated.flow
          associated.reducesToM input.1 with hzero | hone
      · have hindicator : associated.moleculeIndicator input.1 = 0 := hzero
        rw [hindicator]
        simp
      · have hindicator : associated.moleculeIndicator input.1 = 1 := hone
        rw [hindicator]
        simp [abs_mul]

/-- The same pointwise inequality after conjugation into a selected
normalized line chart.  This is carrier relabeling only; no measure transport
claim is used here. -/
private theorem chartedArtificialPenroseOperator_abs_le_weightedUnsignedMajorant
    {d ell : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (M : Definition57OneLayerMolecule ell)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (truncated_eq : ∀ configuration,
      realization.truncatedFactors.multiplier M configuration =
        (realization.associated M).moleculeIndicator configuration)
    (f : Definition57Function
      (Boltzmann.Configuration d M.molecule.data.incidence.lineCount))
    (output : Boltzmann.Configuration d
      M.molecule.data.incidence.lineCount) :
    |definition57ChartedPenroseOperator
        realization.toPresentation.artificialPenroseOperator M labels f
          output| ≤
      definition57ConjugateLinearOperator
        ((MoleculeDataIso.refl M.molecule.data).normalizedLineConfigurationEquiv
          d labels
          (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data))
        (realization.weightedUnsignedMajorant M)
        (fun configuration ↦ |f configuration|) output := by
  let chart :=
    (MoleculeDataIso.refl M.molecule.data).normalizedLineConfigurationEquiv d
      labels (MoleculeDataIso.canonicalNormalizedLineLabeling M.molecule.data)
  change
    |realization.toPresentation.artificialPenroseOperator M
        (definition57PullbackFunction chart f) (chart.symm output)| ≤
      realization.weightedUnsignedMajorant M
        (definition57PullbackFunction chart
          (fun configuration ↦ |f configuration|)) (chart.symm output)
  change
    |realization.toPresentation.artificialPenroseOperator M
        (definition57PullbackFunction chart f) (chart.symm output)| ≤
      realization.weightedUnsignedMajorant M
        (fun configuration ↦ |f (chart configuration)|) (chart.symm output)
  exact realization.artificialPenroseOperator_abs_le_weightedUnsignedMajorant
    M truncated_eq (definition57PullbackFunction chart f) (chart.symm output)

end Definition510Equation529CarrierExactFactorizedRealization

/-- The paper-facing pointwise majorant for one regular equation-(5.38) tail
summand.  The absolute finite `AL'(F)` multiplier is retained exactly. -/
noncomputable def definition539RegularPostL1OrbitWeightedUnsignedMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class) : ℝ :=
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let labels := remark513PhysicalNormalizedLineLabeling
    representative.1 normalized
  let output := assembleMoleculeConfiguration labels
    (remark513PaperConfigurationToMoleculeRoot representative.1 s
      (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
      z,
    nonroot)
  definition57ConjugateLinearOperator
      ((MoleculeDataIso.refl molecule.molecule.data).normalizedLineConfigurationEquiv
        d labels
        (MoleculeDataIso.canonicalNormalizedLineLabeling molecule.molecule.data))
      (realization.weightedUnsignedMajorant molecule)
    (fun configuration ↦
      |definition48TruncatedSignedCorrelationSummand data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k|)
    output

/-- The literal regular equation-(5.38) tail summand is pointwise dominated
in norm by the weighted unsigned candidate.  The only realization provenance
required is the exact global equality between the truncated multiplier and
the molecule indicator.  This theorem supplies neither measurability nor the
infinite-`k` `L1` majorant boundary. -/
theorem definition539RegularPostL1OrbitTailSummand_norm_le_weightedUnsignedMajorant
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d (i.1 + 1) parameters.epsilon parameters.positiveLayerWidth)
    (definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s)
    (z : PaperConfiguration d s)
    (permutation : NonrootLinePermutation
      (definition511FRemark513ChosenNormalizedRepresentative
        (parameters.definition57ParametersAt i) (i.1 + 1) s
        definition511Class).1)
    (k : ℕ)
    (nonroot : Definition539RegularPostL1OrbitNonrootConfiguration
      (d := d) i definition511Class)
    (truncated_eq :
      let index : Definition511FRemark513OrbitIndex
          (parameters.definition57ParametersAt i) (i.1 + 1) s :=
        ⟨definition511Class, permutation⟩
      let representative := definition539RegularOrbitExactRepresentative index
      let molecule := definition57ExactFToOneLayerMolecule
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative
      ∀ configuration,
        realization.truncatedFactors.multiplier molecule configuration =
          (realization.associated molecule).moleculeIndicator configuration) :
    ‖definition539RegularPostL1OrbitTailSummand data i
        realization.toPresentation.artificialPenroseOperator definition511Class
        z permutation k nonroot‖ ≤
      ‖definition539RegularPostL1OrbitWeightedUnsignedMajorant data i
        realization definition511Class z permutation k nonroot‖ := by
  let index : Definition511FRemark513OrbitIndex
      (parameters.definition57ParametersAt i) (i.1 + 1) s :=
    ⟨definition511Class, permutation⟩
  let representative := definition539RegularOrbitExactRepresentative index
  let normalized :=
    definition539RegularOrbitExactRepresentative_normalized index
  let molecule := definition57ExactFToOneLayerMolecule
    (parameters.definition57ParametersAt i) (i.1 + 1) s representative
  let labels := remark513PhysicalNormalizedLineLabeling
    representative.1 normalized
  let output := assembleMoleculeConfiguration labels
    (remark513PaperConfigurationToMoleculeRoot representative.1 s
      (definition57ExactFToOneLayerMolecule_rootLabelSet_eq_Icc
        (parameters.definition57ParametersAt i) (i.1 + 1) s representative)
      z,
    nonroot)
  let f : Definition57Function
      (Boltzmann.Configuration d molecule.molecule.data.incidence.lineCount) :=
    fun configuration ↦
      definition48TruncatedSignedCorrelationSummand data
        (definition48PreviousLayerOfFin i)
        molecule.molecule.data.incidence.lineCount configuration k
  have truncated_eq' : ∀ configuration,
      realization.truncatedFactors.multiplier molecule configuration =
        (realization.associated molecule).moleculeIndicator configuration := by
    simpa [index, representative, molecule] using truncated_eq
  have dominated :=
    realization.chartedArtificialPenroseOperator_abs_le_weightedUnsignedMajorant
      molecule labels truncated_eq' f output
  have majorant_nonnegative :
      0 ≤ definition57ConjugateLinearOperator
        ((MoleculeDataIso.refl molecule.molecule.data).normalizedLineConfigurationEquiv
          d labels
          (MoleculeDataIso.canonicalNormalizedLineLabeling molecule.molecule.data))
        (realization.weightedUnsignedMajorant molecule)
        (fun configuration ↦ |f configuration|) output :=
    (abs_nonneg _).trans dominated
  change
    ‖definition57ChartedPenroseOperator
        realization.toPresentation.artificialPenroseOperator molecule labels f
          output‖ ≤
      ‖definition57ConjugateLinearOperator
        ((MoleculeDataIso.refl molecule.molecule.data).normalizedLineConfigurationEquiv
          d labels
          (MoleculeDataIso.canonicalNormalizedLineLabeling molecule.molecule.data))
        (realization.weightedUnsignedMajorant molecule)
        (fun configuration ↦ |f configuration|) output‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg majorant_nonnegative]
  exact dominated

end

end Boltzmann.HardSphere
