module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517PaperRootSupport
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalEquation536SourceSplit

/-!
# Paper-root realized regular source in equation (5.37)

The regular equation-(5.17) source is nonzero only on the exact paper-root
realized pair range.  This module carries that range through the
Definition-5.11, admissible-tail-subset, residual-placement, and genuine
realized-complement coordinates used before the symmetry and factorial steps
of equation (5.37).

A residual placement belongs to the new carrier only when its retained class
lies in the image of a realized regular pair.  Thus the exact pair
equivalence and the concrete fixed-tail source equality never introduce an
unsupported broad retained class.  No integration, factorization, covariance,
orbit averaging, or factorial collapse is performed here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped BigOperators

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

noncomputable section

/-! ## Exact realized pair/retained tail carrier -/

/-- The residual physical placement fiber restricted to retained classes in
the exact paper-root realized regular image. -/
abbrev Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient)
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :=
  {placement : Definition537PhysicalRegularTailPlacementFiber subset //
    placement.1.1 ∈ Set.range
      (definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
        (N := s + n) (ell := i.1 + 1) (s := s)
        (parameters := parameters.definition57ParametersAt i)
        (s_le_N := s_le_ambient) source.core.two_le_Lambda)}

/-- A supported residual placement, repackaged as the realized retained
class needed by the genuine complement fiber. -/
def definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    {definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s}
    {subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class}
    (placement :
      Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
        source subset) :
    Definition510Equation517PhysicalPaperRootRealizedRegularRetainedClass
      (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i)
        s_le_ambient source.core.two_le_Lambda :=
  ⟨placement.1.1.1, placement.2⟩

/-- The complete support-only fixed-tail carrier: Definition-5.11 class,
admissible subset, realized residual placement, and realized complement. -/
abbrev Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    (n : ℕ) (s_le_ambient : s ≤ s + n)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient) :=
  Σ definition511Class : Definition511F
      (parameters.definition57ParametersAt i) (i.1 + 1) s,
    Σ subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class,
      Σ placement :
          Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
            source subset,
        Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
          source.core.two_le_Lambda
          (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
            placement)

/-- Exact decomposition of the realized regular pair carrier through the
equation-(5.37) tail coordinates.  Unsupported broad placements do not occur
in the codomain. -/
def definition537PhysicalPaperRootRealizedRegularPairTailFiberEquiv
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    (n : ℕ) (s_le_ambient : s ≤ s + n)
    (source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient) :
    Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
        (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i)
          s_le_ambient source.core.two_le_Lambda ≃
      Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
        n s_le_ambient source where
  toFun pairClass := by
    let retained :=
      definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
        source.core.two_le_Lambda pairClass
    let definition511Class :=
      definition510Equation517PhysicalRegularRetainedClassToDefinition511F
        retained
    let definition511Fiber :
        Definition510Equation517PhysicalRegularRetainedDefinition511Fiber
          (N := s + n) definition511Class :=
      ⟨retained, rfl⟩
    let subset :=
      definition537PhysicalRegularDefinition511FiberToTailSubset
        definition511Fiber
    let broadPlacement :
        Definition537PhysicalRegularTailPlacementFiber subset :=
      ⟨definition511Fiber, rfl⟩
    let supportedPlacement :
        Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
          source subset :=
      ⟨broadPlacement, ⟨pairClass, rfl⟩⟩
    exact
      ⟨definition511Class, subset, supportedPlacement, ⟨pairClass, rfl⟩⟩
  invFun indexed := indexed.2.2.2.1
  left_inv pairClass := rfl
  right_inv indexed := by
    rcases indexed with
      ⟨definition511Class, subset, ⟨placement, supported⟩,
        ⟨pairClass, retained_eq⟩⟩
    rcases placement with ⟨definition511Fiber, subset_eq⟩
    rcases definition511Fiber with ⟨retained, definition511_eq⟩
    change
      definition510Equation517PhysicalPaperRootRealizedRegularPairToRetained
          source.core.two_le_Lambda pairClass = retained at retained_eq
    subst retained
    subst definition511Class
    subst subset
    rfl

/-- A convergent realized regular pair series is exactly the four-level
equation-(5.37) series over supported placements and realized complements. -/
theorem definition537_tsum_physicalPaperRootRealizedRegularPair_eq_tailFibers
    {d s : ℕ} {parameters : Definition48Parameters}
    {data : Definition48GrandCanonicalDynamics d parameters}
    {i : Fin parameters.L}
    {family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i}
    {n : ℕ} {s_le_ambient : s ≤ s + n}
    {source : Definition536Equation517PhysicalAmbientSourceData
      data i family (s + n) s_le_ambient}
    (term :
      Definition510Equation517PhysicalPaperRootRealizedRegularPairClass
          (s + n) (i.1 + 1) s (parameters.definition57ParametersAt i)
            s_le_ambient source.core.two_le_Lambda → ℝ)
    (summable : Summable term) :
    (∑' pairClass, term pairClass) =
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement :
              Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
                source subset,
            ∑' complement :
                Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
                  source.core.two_le_Lambda
                  (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
                    placement),
              term complement.1 := by
  let reindex :=
    definition537PhysicalPaperRootRealizedRegularPairTailFiberEquiv
      n s_le_ambient source
  have indexedSummable :
      Summable (fun indexed ↦ term (reindex.symm indexed)) :=
    reindex.symm.summable_iff.mpr summable
  calc
    (∑' pairClass, term pairClass) =
        ∑' indexed, term (reindex.symm indexed) :=
      (reindex.symm.tsum_eq term).symm
    _ = ∑' definition511Class, ∑' tailIndexed,
          term (reindex.symm ⟨definition511Class, tailIndexed⟩) :=
      indexedSummable.tsum_sigma
    _ = ∑' definition511Class, ∑' subset, ∑' placementIndexed,
          term (reindex.symm
            ⟨definition511Class, subset, placementIndexed⟩) := by
      apply tsum_congr
      intro definition511Class
      exact (indexedSummable.sigma_factor definition511Class).tsum_sigma
    _ = ∑' definition511Class, ∑' subset, ∑' placement, ∑' complement,
          term (reindex.symm
            ⟨definition511Class, subset, placement, complement⟩) := by
      apply tsum_congr
      intro definition511Class
      apply tsum_congr
      intro subset
      exact ((indexedSummable.sigma_factor definition511Class).sigma_factor
        subset).tsum_sigma
    _ = ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement :
              Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
                source subset,
            ∑' complement :
                Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
                  source.core.two_le_Lambda
                  (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
                    placement),
              term complement.1 := by
      rfl

/-! ## The concrete fixed-tail realized regular source -/

/-- One concrete realized regular source term on the full ambient tail. -/
def definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (indexed : Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
      n (by omega) (sources (s + n) (by omega)))
    (tail : Boltzmann.Configuration d n) : ℝ :=
  let source := sources (s + n) (by omega)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
      indexed.2.2.2.1
    (definition536PreviousSignedSectorDensity data i (s + n)) output

/-- The realized regular fixed-tail source value, indexed only by the exact
support carrier. -/
def definition537PhysicalPaperRootRealizedRegularEquation517SourceTailValue
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) : ℝ :=
  ∑' indexed : Definition537PhysicalPaperRootRealizedRegularPairTailFiberIndex
      n (by omega) (sources (s + n) (by omega)),
    definition537PhysicalPaperRootRealizedRegularEquation517SourceTailTerm
      data i family sources z n indexed tail

/-- The existing broad regular source tail value is exactly its paper-root
realized-support presentation. -/
theorem definition537PhysicalRegularEquation517SourceTailValue_eq_paperRootRealized
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) :
    definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail =
      definition537PhysicalPaperRootRealizedRegularEquation517SourceTailValue
        data i family sources z n tail := by
  let source := sources (s + n) (by omega)
  let density := definition536PreviousSignedSectorDensity data i (s + n)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  let reindex :=
    definition537PhysicalPaperRootRealizedRegularPairTailFiberEquiv
      n (by omega) source
  calc
    definition537PhysicalRegularEquation517SourceTailValue
        data i family sources z n tail =
      ∑' pairClass,
        source.physicalRegularPairOperators pairClass density output := by
      unfold definition537PhysicalRegularEquation517SourceTailValue
      exact (definition537_tsum_regularPhysicalPair_eq_tailFibers
        (fun pairClass ↦
          source.physicalRegularPairOperators pairClass density output)
        (source.physicalRegularPairOperators_pointwiseSummable
          density output)).symm
    _ = ∑' pairClass,
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
          pairClass density output := by
      simpa only [definition57LinearOperatorSeries_apply] using
        congrArg
          (fun operator : Definition57LinearOperator
              (Definition51FullConfiguration d (s + n)) ↦
            operator density output)
          source.definition510Equation517PhysicalPaperRoot_physicalRegularPairOperatorSeries_eq_realized
    _ = ∑' indexed,
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
          (reindex.symm indexed) density output :=
      (reindex.symm.tsum_eq
        (fun pairClass ↦
          source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
            pairClass density output)).symm
    _ = definition537PhysicalPaperRootRealizedRegularEquation517SourceTailValue
        data i family sources z n tail := by
      unfold
        definition537PhysicalPaperRootRealizedRegularEquation517SourceTailValue
      apply tsum_congr
      intro indexed
      rfl

/-- The concrete realized source value can also be displayed as the four
nested equation-(5.37) sums. -/
theorem
    definition537PhysicalPaperRootRealizedRegularEquation517SourceTailValue_eq_tailFibers
    {d s : ℕ} {parameters : Definition48Parameters}
    (data : Definition48GrandCanonicalDynamics d parameters)
    (i : Fin parameters.L)
    (family : Definition512CurrentLayerGrandCanonicalPartialRealization
      data i)
    (sources : Definition536Equation517PhysicalAmbientSourceFamily
      (s := s) data i family)
    (z : Boltzmann.Configuration d s) (n : ℕ)
    (tail : Boltzmann.Configuration d n) :
    definition537PhysicalPaperRootRealizedRegularEquation517SourceTailValue
        data i family sources z n tail =
      ∑' definition511Class : Definition511F
          (parameters.definition57ParametersAt i) (i.1 + 1) s,
        ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset
            n definition511Class,
          ∑' placement :
              Definition537PhysicalPaperRootRealizedRegularTailPlacementFiber
                (sources (s + n) (by omega)) subset,
            ∑' complement :
                Definition510Equation517PhysicalPaperRootRealizedRegularComplementFiber
                  (sources (s + n) (by omega)).core.two_le_Lambda
                  (definition537PhysicalPaperRootRealizedRegularTailPlacementToRetained
                    placement),
              (sources (s + n) (by omega)).definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
                  complement.1
                (definition536PreviousSignedSectorDensity data i (s + n))
                ((definition51FullConfigurationEquiv d (s + n)).symm
                  (Boltzmann.Statistical.appendConfiguration z tail)) := by
  let source := sources (s + n) (by omega)
  let density := definition536PreviousSignedSectorDensity data i (s + n)
  let output := (definition51FullConfigurationEquiv d (s + n)).symm
    (Boltzmann.Statistical.appendConfiguration z tail)
  let reindex :=
    definition537PhysicalPaperRootRealizedRegularPairTailFiberEquiv
      n (by omega) source
  have pairSummable : Summable fun pairClass ↦
      source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
        pairClass density output :=
    source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators_pointwiseSummable
      density output
  calc
    definition537PhysicalPaperRootRealizedRegularEquation517SourceTailValue
        data i family sources z n tail =
      ∑' pairClass,
        source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
          pairClass density output := by
      unfold
        definition537PhysicalPaperRootRealizedRegularEquation517SourceTailValue
      change (∑' indexed,
          source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
            (reindex.symm indexed) density output) = _
      exact reindex.symm.tsum_eq
        (fun pairClass ↦
          source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
            pairClass density output)
    _ = _ :=
      definition537_tsum_physicalPaperRootRealizedRegularPair_eq_tailFibers
        (source := source)
        (fun pairClass ↦
          source.definition510Equation517PhysicalPaperRootRealizedRegularPairOperators
            pairClass density output)
        pairSummable

end

end Boltzmann.HardSphere
