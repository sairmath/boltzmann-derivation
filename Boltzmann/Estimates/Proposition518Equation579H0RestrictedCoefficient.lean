module

public import Boltzmann.Estimates.Proposition518Equation579H0FactorThroughObstruction

/-!
# An `H0`-restricted equation-(5.79) coefficient boundary

## Source map and exact external-factor split

On printed page 55, equations (5.74)--(5.79) regroup the initial expansion by
`H0 = H1 union p(L2)`.  The paper-faithful external indicator still compares
the retained carrier `H1` with its full complement `[s] \ H1`.  Whenever
`H1 subset H0`, this module splits that original indicator exactly into:

* the retained-pairwise factor together with the cross factor from `H1` to
  the relative complement `H0 \ H1`; and
* the remaining cross factor from `H1` to `[s] \ H0`.

The second factor is zero or one.  Consequently the original indicator is
bounded above by the first, genuinely `H0`-local factor.

## Corrected local coefficient

The coefficient defined below deliberately uses that larger local upper-bound
factor.  It is first defined on `LabelConfiguration d H0.1` and then lifted
through `restrictPaperConfiguration H0`.  The independent tensor carrier `H`
comes with the visible premise `H.1 subset H0.1`; it is not identified with
`H0`.  A retained carrier outside `H0` is assigned coefficient zero.  This
does not discard a term selected by the canonical filter, since
`h0Candidate = H0` implies `H1.1 subset H0.1`.

The grand-canonical partition inverse, factorial, Boltzmann--Grad activity,
tail-label carrier and its explicit equivalence with `Fin n`, nonoverlap
domain, retained-to-tail coverage product, product density, and the single
`parameters.epsilon` are retained exactly.

## Nonclaims

Dropping the explicit `[s] \ H0` cross factor is a new upper-bound boundary.
The resulting corrected coefficient is not equal to the original coefficient
and is not claimed to be equation (5.79) of the paper.  Locality of this
coefficient alone does not make the existing full-complement Penrose
multiplier or its complete finite signed sum local.

This Estimates module introduces no cumulant representation and imports no
Main module.  It does not identify `H`, `H0`, or `H1`; infer a termwise fact
from an aggregate identity; identify the certified concrete range with all
paper forests; or prove an individual cumulant, full signed equation (5.79),
estimate (5.71), Proposition 5.18, the zero-time bound, or Theorem 1.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private abbrev equation579H0ComplementLabel
    {s : ℕ} (H0 H1 : PaperLabelSubset s) :=
  {label : ℕ // label ∈ H0.1 ∧ label ∉ H1.1}

/-- Every term retained by the canonical `H0` filter has `H1 ⊆ H0`, so the
zero branch in the corrected coefficient cannot remove a retained term. -/
theorem equation579H1_subset_H0_of_h0Candidate_eq
    {s : ℕ} (H1 H0 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (hH0 :
      (equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F = H0) :
    H1.1 ⊆ H0.1 := by
  intro label hlabel
  rw [← hH0,
    Equation579UnorderedEdgeRealization.h0Candidate_val]
  exact Finset.mem_union_left _ hlabel

/-- The external factor corrected to inspect only retained coordinates and
the relative complement `H0 \ H1`.  The visible subset proof prevents an
out-of-`H0` retained coordinate from entering through `H1`. -/
noncomputable def equation579H0RestrictedExternalIndicator
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (zH0 : LabelConfiguration d H0.1)
    (epsilon : ℝ) : ℝ≥0∞ := by
  classical
  exact
    retainedPairwiseNonoverlapIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩)) epsilon *
      if ∀ (retainedLabel : Equation580RetainedLabel H1)
          (complementLabel : equation579H0ComplementLabel H0 H1),
          epsilon ≤ dist
            (Boltzmann.position
              (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
            (Boltzmann.position
              (zH0 ⟨complementLabel.1, complementLabel.2.1⟩))
      then 1 else 0

/-- The remaining paper-faithful cross indicator from retained labels `H1`
to labels outside `H0`. -/
noncomputable def equation579PaperOutsideH0CrossIndicator
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (epsilon : ℝ) : ℝ≥0∞ := by
  classical
  exact if ∀ (retainedLabel : Equation580RetainedLabel H1)
      (outsideLabel : PaperComplementLabel s H0.1),
      epsilon ≤ dist
        (Boltzmann.position (restrictPaperConfiguration H1 z retainedLabel))
        (Boltzmann.position (z ⟨outsideLabel.1, outsideLabel.2.1⟩))
    then 1 else 0

/-- Under the visible containment `H1 ⊆ H0`, the original `[s] \ H1`
external factor is exactly the relative-`H0` factor times the remaining
`[s] \ H0` cross factor. -/
theorem equation579PaperExternalIndicator_eq_h0Restricted_mul_outside
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (z : PaperConfiguration d s)
    (epsilon : ℝ) :
    equation579PaperExternalIndicator H1 z epsilon =
      equation579H0RestrictedExternalIndicator H0 H1 hH1
          (restrictPaperConfiguration H0 z) epsilon *
        equation579PaperOutsideH0CrossIndicator H0 H1 z epsilon := by
  classical
  have hsplit :
      (∀ (retainedLabel : Equation580RetainedLabel H1)
          (complementLabel : PaperComplementLabel s H1.1),
          epsilon ≤ dist
            (Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
            (Boltzmann.position
              (z ⟨complementLabel.1, complementLabel.2.1⟩))) ↔
        (∀ (retainedLabel : Equation580RetainedLabel H1)
            (complementLabel : equation579H0ComplementLabel H0 H1),
            epsilon ≤ dist
              (Boltzmann.position
                ((restrictPaperConfiguration H0 z)
                  ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
              (Boltzmann.position
                ((restrictPaperConfiguration H0 z)
                  ⟨complementLabel.1, complementLabel.2.1⟩))) ∧
          ∀ (retainedLabel : Equation580RetainedLabel H1)
            (outsideLabel : PaperComplementLabel s H0.1),
            epsilon ≤ dist
              (Boltzmann.position
                (restrictPaperConfiguration H1 z retainedLabel))
              (Boltzmann.position
                (z ⟨outsideLabel.1, outsideLabel.2.1⟩)) := by
    constructor
    · intro hfull
      constructor
      · intro retainedLabel complementLabel
        simpa [restrictPaperConfiguration] using
          hfull retainedLabel
            ⟨complementLabel.1,
              (Finset.mem_powerset.mp H0.2) complementLabel.2.1,
              complementLabel.2.2⟩
      · intro retainedLabel outsideLabel
        exact hfull retainedLabel
          ⟨outsideLabel.1, outsideLabel.2.1,
            fun hlabel ↦ outsideLabel.2.2 (hH1 hlabel)⟩
    · rintro ⟨hinside, houtside⟩ retainedLabel complementLabel
      by_cases hlabel : complementLabel.1 ∈ H0.1
      · simpa [restrictPaperConfiguration] using
          hinside retainedLabel
            ⟨complementLabel.1, hlabel, complementLabel.2.2⟩
      · exact houtside retainedLabel
          ⟨complementLabel.1, complementLabel.2.1, hlabel⟩
  have hretained :
      (fun retainedLabel : Equation580RetainedLabel H1 ↦
        Boltzmann.position
          (restrictPaperConfiguration H1 z retainedLabel)) =
      fun retainedLabel : Equation580RetainedLabel H1 ↦
        Boltzmann.position
          ((restrictPaperConfiguration H0 z)
            ⟨retainedLabel.1, hH1 retainedLabel.2⟩) := by
    funext retainedLabel
    rfl
  unfold equation579PaperExternalIndicator
    equation579H0RestrictedExternalIndicator
  rw [hretained, mul_assoc]
  apply congrArg
  unfold equation579PaperRetainedComplementNonoverlapIndicator
    equation579PaperOutsideH0CrossIndicator
  simp only [hsplit, ite_and, ite_mul, one_mul, zero_mul]

private theorem equation579PaperOutsideH0CrossIndicator_le_one
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (epsilon : ℝ) :
    equation579PaperOutsideH0CrossIndicator H0 H1 z epsilon ≤ 1 := by
  classical
  unfold equation579PaperOutsideH0CrossIndicator
  split_ifs <;> simp

/-- Dropping the explicit outside-`H0` cross factor gives the exact
paper-faithful pointwise upper bound for the original external indicator. -/
theorem equation579PaperExternalIndicator_le_h0Restricted
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (z : PaperConfiguration d s)
    (epsilon : ℝ) :
    equation579PaperExternalIndicator H1 z epsilon ≤
      equation579H0RestrictedExternalIndicator H0 H1 hH1
        (restrictPaperConfiguration H0 z) epsilon := by
  rw [equation579PaperExternalIndicator_eq_h0Restricted_mul_outside
    (hH1 := hH1)]
  calc
    equation579H0RestrictedExternalIndicator H0 H1 hH1
          (restrictPaperConfiguration H0 z) epsilon *
        equation579PaperOutsideH0CrossIndicator H0 H1 z epsilon ≤
      equation579H0RestrictedExternalIndicator H0 H1 hH1
          (restrictPaperConfiguration H0 z) epsilon * 1 :=
      mul_le_mul_right
        (equation579PaperOutsideH0CrossIndicator_le_one
          H0 H1 z epsilon) _
    _ = _ := mul_one _

/-- The complete native tail series with the external factor restricted to
`H0`, while retaining the original partition, factorial, activity, tail
carrier, nonoverlap domain, and retained-to-tail coverage normalization. -/
noncomputable def
    grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
    {d s : ℕ} (H0 H1 : PaperLabelSubset s)
    (hH1 : H1.1 ⊆ H0.1) (zH0 : LabelConfiguration d H0.1)
    (epsilon : ℝ) (f0 : OneParticleProbabilityDensity d) : ℝ≥0∞ :=
  equation579H0RestrictedExternalIndicator
      H0 H1 hH1 zH0 epsilon *
    ((grandCanonicalPartitionFunction d epsilon f0)⁻¹ *
      ∑' n : ℕ, inverseFactorial n *
        (boltzmannGradActivity d epsilon ^ n *
          ∫⁻ zTail : Boltzmann.Configuration d n in
              Boltzmann.nonoverlapSet d n epsilon,
            retainedTailCoverageIndicator
              (fun retainedLabel : Equation580RetainedLabel H1 ↦
                Boltzmann.position
                  (zH0 ⟨retainedLabel.1, hH1 retainedLabel.2⟩))
              (fun tailLabel : Equation580TailLabel s n ↦
                Boltzmann.position
                  (zTail (equation580TailLabelEquivFin s n tailLabel)))
              epsilon * productDensity (fun w ↦ f0 w) zTail ∂volume))

/-- A genuinely `H0`-local real coefficient.  The independent tensor
carrier `H` is related to `H0` only by the explicit subset proof `hH`; it is
not definitionally identified with `H0`.  Retained carriers outside `H0`
are assigned zero. -/
noncomputable def equation579H0LocalAmbientSeriesRealCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (H1 : PaperLabelSubset s) (zH0 : LabelConfiguration d H0.1) : ℝ := by
  classical
  exact if hH1 : H1.1 ⊆ H0.1 then
    ((∏ label : {label : ℕ // label ∈ H.1},
        data.initialOneParticleDensity
          (zH0 ⟨label.1, hH label.2⟩)) *
      grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
        H0 H1 hH1 zH0 parameters.epsilon
          data.initialOneParticleDensity).toReal
  else 0

/-- The explicit implementation lift of the local corrected coefficient to
the full paper configuration. -/
noncomputable def equation579H0RestrictedAmbientSeriesCoefficient
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (H1 : PaperLabelSubset s)
    (_F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (z : PaperConfiguration d s) : ℝ :=
  equation579H0LocalAmbientSeriesRealCoefficient
    data H H0 hH H1 (restrictPaperConfiguration H0 z)

/-- The corrected coefficient factors through `z_H0` by construction. -/
theorem equation579H0RestrictedAmbientSeriesCoefficient_factorsThrough
    {d s : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (H H0 : PaperLabelSubset s) (hH : H.1 ⊆ H0.1)
    (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)}) :
    Function.FactorsThrough
      (equation579H0RestrictedAmbientSeriesCoefficient
        data H H0 hH H1 F)
      (restrictPaperConfiguration H0) := by
  intro z z' hrestrict
  unfold equation579H0RestrictedAmbientSeriesCoefficient
  rw [hrestrict]

#print axioms equation579H1_subset_H0_of_h0Candidate_eq
#print axioms equation579H0RestrictedExternalIndicator
#print axioms equation579PaperOutsideH0CrossIndicator
#print axioms equation579PaperExternalIndicator_eq_h0Restricted_mul_outside
#print axioms equation579PaperExternalIndicator_le_h0Restricted
#print axioms grandCanonicalWeightedEquation579H0RestrictedCoverageSeries
#print axioms equation579H0LocalAmbientSeriesRealCoefficient
#print axioms equation579H0RestrictedAmbientSeriesCoefficient
#print axioms equation579H0RestrictedAmbientSeriesCoefficient_factorsThrough

end

end Boltzmann.Estimates
