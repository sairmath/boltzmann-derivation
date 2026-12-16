module

public import Boltzmann.Estimates.Section15ClassCoveragePositive
public import Boltzmann.Estimates.Section15ClassCoverageFirstLayer
public import Boltzmann.Estimates.Section15ActualFullTruncationCountClassBridge

/-!
# Section 15 class coverage: the (3.20) readback over supplied classes

Source: arXiv:2408.07818v3, equation (3.20) (printed page 34) with its proof
(printed pages 59--61), and the proof of Proposition 6.3 assuming
Proposition 15.1 (printed pages 178--179).

FRONT's readback
(`exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_fixedScales`)
bounds the actual signed truncation-error correlation by twice the sum over
the earlier layers of the whole-class PLUS layer mass, summed over every whole
truncation class, plus the positive-prior residual mass.  The Chapter 15
class statement can treat only the classes whose top has the same-E
provenance in the branch `Γ < ρ(Mℓ)`.  Every class reached by FRONT's proof
has it.  This module states the readback with the layer mass restricted to
those classes:

* `actualFullTruncationSuppliedClassPLUSLayerMass`: the root scale times the
  whole-class PLUS summed, through `Set.indicator`, over the classes with
  `WholeClassTopSupplied`, at FRONT's layer `priorNextLayer parameters prior`;
* `exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_fixedScales`:
  FRONT's statement with that layer mass and FRONT's own residual mass;
* `suppliedIndicator_eq_zero_or_section15Candidates`: for every whole class,
  either its summand vanishes, or every candidate of its quotient-out
  representative carries all the inputs of the Chapter 15 class statement;
* `actualFullTruncationSuppliedClassPLUSLayerMass_le` and
  `actualFullTruncationSuppliedClassPLUSLayerMass_eq_sum`: comparison with
  FRONT's layer mass, and the finite-sum form that the counted class sum
  consumes.

The threshold, the factor two, the root epsilon scale, the inverse tail
factorials, the residual mass and the physical width are FRONT's.

Nonclaims: no bound of a whole-class PLUS or of a residual mass is proved, so
(6.5) is not claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15ClassCoverage

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation
open Section6ActualPositiveLayerTruncationClassReadback
open Section6ActualFullTruncationClassReadback
open Section6ActualFullTruncationCorrelationBound
open Section6ActualFirstLayerTruncationClassSum (firstLayerIndex)
open Section6ActualPositiveLayerTruncationSplice (nextIndex)
open Section15ActualFullTruncationCountClassBridge
open Section92InitialLinkCandidateData
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- The supplied classes of a layer: those whose quotient-out representative
has the same-E provenance of its top in the branch `Γ < ρ(Mℓ)`. -/
abbrev suppliedClasses (d : ℕ) (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ) :
    Set (ActualPositiveTruncationWholeClass (parameters.fParameters ell) s) :=
  {target | WholeClassTopSupplied d parameters.epsilon parameters.Gamma target}

/-- **The supplied-class layer mass**: FRONT's whole-class PLUS layer mass at
the layer `priorNextLayer parameters prior = ⟨prior + 1, _⟩`, with the class
sum restricted to the supplied classes. -/
def actualFullTruncationSuppliedClassPLUSLayerMass
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (prior : Fin parameters.L) : ℝ≥0∞ :=
  ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
    ∑' target : ActualPositiveTruncationWholeClass
        (parameters.fParameters (priorNextLayer parameters prior)) s,
      (suppliedClasses d parameters (priorNextLayer parameters prior) s).indicator
        (actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
          parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near)
        target

/-- The supplied-class layer mass is at most FRONT's layer mass. -/
theorem actualFullTruncationSuppliedClassPLUSLayerMass_le
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (prior : Fin parameters.L) :
    actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior ≤
      actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior := by
  rw [actualFullTruncationWholeClassPLUSLayerMass_eq_tsum]
  exact mul_le_mul' le_rfl (ENNReal.tsum_le_tsum (fun target => Set.indicator_le_self _ _ target))

/-- **The supplied-class layer mass is a finite class sum**, under the
hypotheses that make the whole classes finite (`1 ≤ d` and
`Γ + 2 ≤ |log ε|`). -/
theorem actualFullTruncationSuppliedClassPLUSLayerMass_eq_sum {d : ℕ}
    (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (prior : Fin parameters.L)
    (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|) :
    letI : Fintype (ActualPositiveTruncationWholeClass
        (parameters.fParameters (priorNextLayer parameters prior)) s) :=
      @Fintype.ofFinite _
        (wholeClass_finite parameters dimension small (priorNextLayer parameters prior) s)
    actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior =
      ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
        ∑ target ∈ (Finset.univ : Finset (ActualPositiveTruncationWholeClass
            (parameters.fParameters (priorNextLayer parameters prior)) s)),
          (suppliedClasses d parameters (priorNextLayer parameters prior) s).indicator
            (actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
              parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near)
            target := by
  haveI := wholeClass_finite parameters dimension small (priorNextLayer parameters prior) s
  letI := Fintype.ofFinite (ActualPositiveTruncationWholeClass
    (parameters.fParameters (priorNextLayer parameters prior)) s)
  rw [actualFullTruncationSuppliedClassPLUSLayerMass, tsum_fintype]

/-- **Every summand of the supplied-class layer mass is either zero or a
class that the Chapter 15 class statement treats**: at every layer `ell` (the
first layer included), for every whole class, the indicator summand vanishes,
or every Proposition 10.1 candidate of the quotient-out representative
satisfies `Section15ClassInputs` (the literal Definition 3.20(4) pair, the
root cap, `LinkQualified`, and in the branch `Γ < ρ(Mℓ)` the same-E
provenance of the top). -/
theorem suppliedIndicator_eq_zero_or_section15Candidates
    {parameters : Proposition325Parameters} {d s : ℕ}
    (compatible : parameters.DimensionCompatible d) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (logRange : (s : ℝ) ≤ |Real.log parameters.epsilon|)
    (target : ActualPositiveTruncationWholeClass (parameters.fParameters ell) s) :
    (suppliedClasses d parameters ell s).indicator
        (actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
          parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near)
        target = 0 ∨
      ∀ candidate : Candidate (Quotient.out target).1.molecule,
        Section15ClassInputs parameters d ell (wholeClassCandidate target candidate) := by
  by_cases supplied : WholeClassTopSupplied d parameters.epsilon parameters.Gamma target
  · rw [Set.indicator_of_mem (show target ∈ suppliedClasses d parameters ell s from supplied)]
    exact wholeClass_zero_or_section15Candidates compatible hd two f0 finite ell logRange target
      supplied
  · left
    exact Set.indicator_of_notMem (show target ∉ suppliedClasses d parameters ell s from supplied) _

/-- **The (3.20) readback over the supplied classes.**  FRONT's
`exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_fixedScales`
with the whole-class layer mass restricted to the classes that carry the
Chapter 15 provenance clause.  The threshold is fixed before the parameters,
the initial data and the roots; the factor two, the root epsilon scale, the
inverse tail factorials, FRONT's residual mass and the physical width are
unchanged. -/
theorem exists_pos_actualErrorCorrelation_le_fullLayerSuppliedClassPLUSSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ s : ℕ, (s : ℝ) ≤ |Real.log parameters.epsilon| →
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
                (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
                  parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
              2 * ∑ prior : Fin parameters.L,
                (actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior +
                  actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) := by
  obtain ⟨epsilon0, positive0, positiveSource⟩ :=
    exists_pos_positiveLayer_physicalBadMass_le_suppliedClassPLUSSum_fixedScales d L rho hd
      rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial s logRange
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let bad (n : ℕ) (prior : Fin parameters.L) : ℝ≥0∞ :=
    ∫⁻ current : Configuration d (s + n) in
      section15PhysicalBadWordSource parameters.epsilon_positive
        (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (prior.1 + 1))
        parameters.Gamma (parameters.tau.1 : ℝ),
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
        parameters.Lambda parameters.Gamma parameters.tau.1 prior.1 f0 (s + n) current|
  have each (prior : Fin parameters.L) :
      rootScale * (∑' n : ℕ, inverseFactorial n * bad n prior) ≤
        actualFullTruncationSuppliedClassPLUSLayerMass parameters hd two f0 finite s prior +
          actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior := by
    by_cases initial : prior.1 = 0
    · have sameLayer : priorNextLayer parameters prior = firstLayerIndex parameters :=
        Subtype.ext (by simp only [priorNextLayer, firstLayerIndex, initial, zero_add])
      have first := actualZeroPrior_weightedPhysicalBadMass_le_suppliedClassPLUSSum
        parameters compatible hd two f0 finite s logRange
      dsimp only at first
      dsimp only [actualFullTruncationSuppliedClassPLUSLayerMass, suppliedClasses,
        actualFullTruncationPreviousResidualLayerMass]
      rw [ite_eq_left initial, add_zero, sameLayer]
      simpa only [rootScale, bad, initial, zero_add] using first
    · let previous : PositiveCumulantLayerIndex parameters.L :=
        ⟨prior.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have nextBound : previous.1 + 1 ≤ parameters.L := by
        change prior.1 + 1 ≤ parameters.L
        omega
      have sameLayer : nextIndex previous nextBound = priorNextLayer parameters prior :=
        Subtype.ext rfl
      have actual := positiveSource parameters compatible sameL small two f0 finite spatial
        .near previous nextBound s logRange
      dsimp only at actual
      rw [sameLayer] at actual
      dsimp only [actualFullTruncationSuppliedClassPLUSLayerMass, suppliedClasses,
        actualFullTruncationPreviousResidualLayerMass]
      rw [ite_eq_right initial]
      -- FRONT's private layer index of the residual mass is `⟨prior + 1, _⟩`, as
      -- `priorNextLayer parameters prior` is; the two agree definitionally.
      dsimp only [rootScale, bad, previous] at actual ⊢
      exact actual
  have original := actualErrorCorrelation_lintegral_le_physicalBadMass parameters hd two f0 s
  calc
    _ ≤ 2 * rootScale * (∑' n : ℕ, inverseFactorial n * ∑ prior : Fin parameters.L, bad n prior) :=
      original
    _ = 2 * ∑ prior : Fin parameters.L, rootScale * (∑' n : ℕ, inverseFactorial n * bad n prior) := by
      rw [mul_assoc]
      congr 1
      calc
        _ = rootScale * (∑' n : ℕ, ∑ prior : Fin parameters.L, inverseFactorial n * bad n prior) := by
          simp_rw [Finset.mul_sum]
        _ = rootScale * ∑ prior : Fin parameters.L, ∑' n : ℕ, inverseFactorial n * bad n prior := by
          congr 1
          simpa only [tsum_fintype] using
            (ENNReal.tsum_comm (f := fun (n : ℕ) (prior : Fin parameters.L) =>
              inverseFactorial n * bad n prior))
        _ = _ := Finset.mul_sum _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum (fun prior _ => each prior))

end
end Boltzmann.Estimates.Section15ClassCoverage
