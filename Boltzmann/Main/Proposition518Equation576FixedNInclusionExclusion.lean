module

public import Boltzmann.Main.Proposition518Equation579LayerZeroAggregateFiniteAlgebra

/-!
# Fixed-particle-number inclusion-exclusion for equations (5.76)--(5.77)

## Source map and exact content

On printed page 55, equation (5.76) expands the visible-particle exclusion
condition over every retained subset `H1`, and equation (5.77) supplies the
Penrose close-event product on the complementary visible labels.  This module
proves the resulting identity at one fixed tail particle number `n`.

For every `H1 : PaperLabelSubset s`, all external, complement, and tail
coverage factors use the same hard-core diameter `epsilon`.  The signed finite
`H1` sum is reduced by inclusion-exclusion.  Each Boolean tail integrand is
measurable and dominated by the integrable product density, so commuting this
finite sum with the tail integral is legal.

The final statement holds almost everywhere in the visible configuration.
That qualification is essential: closed nonoverlap and strict separation are
identified only away from the contact-null set, never by a pointwise contact
claim.  After the head/tail measure-preserving split, the result is the full
closed nonoverlap indicator on `appendConfiguration z zTail`, including
head--head, tail--tail, and head--tail pairs.

## Scope and nonclaims

This module does not sum over `n`, introduce grand-canonical weights, use an
initial law or equation (3.16), sum over `H0`, reconstruct a raw aggregate, or
represent any individual cumulant.  It also does not prove an all-forest
formula, the full equation (5.79), equations (5.81) or (5.82), Proposition
5.18, or any quantitative convergence rate.
-/

@[expose] public section


namespace Boltzmann.Main

open Boltzmann.Combinatorics Boltzmann.Estimates Boltzmann.Kinetic
  Boltzmann.Molecule Boltzmann.Statistical MeasureTheory Metric
open scoped BigOperators ENNReal

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private theorem sum_powerset_neg_one_pow_mul_prod
    {α : Type*} [DecidableEq α] (S : Finset α) (a : α → ℝ) :
    (∑ T ∈ S.powerset,
        (-1 : ℝ) ^ T.card * ∏ x ∈ T, a x) =
      ∏ x ∈ S, (1 - a x) := by
  rw [show (∏ x ∈ S, (1 - a x)) =
      ∏ x ∈ S, (1 + (-a x)) by
        apply Finset.prod_congr rfl
        intro x _
        ring]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_neg]

private theorem sum_paperLabelSubset_neg_one_pow_mul_prod
    (s : ℕ) (a : PaperParticleLabel s → ℝ) :
    (∑ H : PaperLabelSubset s,
        (-1 : ℝ) ^ H.1.card *
          ∏ label : {label : ℕ // label ∈ H.1},
            a ⟨label.1, (Finset.mem_powerset.mp H.2) label.2⟩) =
      ∏ label : PaperParticleLabel s, (1 - a label) := by
  classical
  let aNat : ℕ → ℝ := fun label ↦
    if hlabel : label ∈ paperParticleLabelSet s then
      a ⟨label, hlabel⟩ else 0
  calc
    (∑ H : PaperLabelSubset s,
        (-1 : ℝ) ^ H.1.card *
          ∏ label : {label : ℕ // label ∈ H.1},
            a ⟨label.1, (Finset.mem_powerset.mp H.2) label.2⟩) =
        ∑ H : PaperLabelSubset s,
          (-1 : ℝ) ^ H.1.card *
            ∏ label : {label : ℕ // label ∈ H.1}, aNat label := by
      apply Finset.sum_congr rfl
      intro H _
      congr 1
      apply Finset.prod_congr rfl
      intro label _
      simp only [aNat]
      rw [dite_eq_left ((Finset.mem_powerset.mp H.2) label.2)]
    _ = ∑ H ∈ (paperParticleLabelSet s).powerset,
          (-1 : ℝ) ^ H.card * ∏ label ∈ H, aNat label := by
      rw [← Finset.sum_subtype
        ((paperParticleLabelSet s).powerset)
        (fun H : Finset ℕ ↦ by rfl)
        (fun H : Finset ℕ ↦
          (-1 : ℝ) ^ H.card *
            ∏ label : {label : ℕ // label ∈ H}, aNat label)]
      apply Finset.sum_congr rfl
      intro H _
      congr 1
      symm
      exact Finset.prod_subtype H (fun label : ℕ ↦ by rfl) aNat
    _ = ∏ label ∈ paperParticleLabelSet s, (1 - aNat label) :=
      sum_powerset_neg_one_pow_mul_prod _ _
    _ = ∏ label : PaperParticleLabel s, (1 - a label) := by
      rw [Finset.prod_subtype (paperParticleLabelSet s)
        (fun label : ℕ ↦ by rfl)
        (fun label ↦ 1 - aNat label)]
      apply Finset.prod_congr rfl
      intro label hlabel
      simp [aNat]

private theorem equation579PaperExternalIndicator_toReal_eq_one_of_strictHead
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ)
    (hhead : ∀ first second : PaperParticleLabel s, first ≠ second →
      epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))) :
    (equation579PaperExternalIndicator H1 z epsilon).toReal = 1 := by
  classical
  have hretained : ∀ (p q : Equation580RetainedLabel H1), p ≠ q →
      epsilon ≤ dist
        (Boltzmann.position (restrictPaperConfiguration H1 z p))
        (Boltzmann.position (restrictPaperConfiguration H1 z q)) := by
    intro p q hpq
    exact (hhead
      ⟨p.1, (Finset.mem_powerset.mp H1.2) p.2⟩
      ⟨q.1, (Finset.mem_powerset.mp H1.2) q.2⟩
      (by
        intro heq
        apply hpq
        exact Subtype.ext (congrArg
          (fun label : PaperParticleLabel s ↦ label.1) heq))).le
  have hcross : ∀ (p : Equation580RetainedLabel H1)
      (q : PaperComplementLabel s H1.1),
      epsilon ≤ dist
        (Boltzmann.position (restrictPaperConfiguration H1 z p))
        (Boltzmann.position (z ⟨q.1, q.2.1⟩)) := by
    intro p q
    exact (hhead
      ⟨p.1, (Finset.mem_powerset.mp H1.2) p.2⟩
      ⟨q.1, q.2.1⟩
      (by
        intro heq
        have hpq : p.1 = q.1 := congrArg
          (fun label : PaperParticleLabel s ↦ label.1) heq
        exact q.2.2 (hpq ▸ p.2))).le
  have hretainedIndicator : retainedPairwiseNonoverlapIndicator
      (fun p : Equation580RetainedLabel H1 ↦
        Boltzmann.position (restrictPaperConfiguration H1 z p)) epsilon = 1 := by
    rw [retainedPairwiseNonoverlapIndicator]
    split
    · rfl
    · rename_i hnot
      exact False.elim (hnot hretained)
  have hcrossIndicator :
      equation579PaperRetainedComplementNonoverlapIndicator
        H1 z epsilon = 1 := by
    rw [equation579PaperRetainedComplementNonoverlapIndicator]
    split
    · rfl
    · rename_i hnot
      exact False.elim (hnot hcross)
  rw [equation579PaperExternalIndicator, hretainedIndicator,
    hcrossIndicator, one_mul]
  rfl

private theorem equation579UnorderedPenroseCloseEvent_false_of_strictHead
    {d s : ℕ} {H1 : PaperLabelSubset s} (z : PaperConfiguration d s)
    (epsilon : ℝ)
    (hhead : ∀ first second : PaperParticleLabel s, first ≠ second →
      epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second)))
    (edge : Equation579UnorderedPenroseEdge H1) :
    ¬ equation579UnorderedPenroseCloseEvent z epsilon edge := by
  rcases edge with ⟨edge, hedge⟩
  induction edge using Sym2.inductionOn with
  | _ first second =>
      have hne : first ≠ second := by
        intro heq
        change (⊤ : SimpleGraph (PaperComplementLabel s H1.1)).Adj
          first second at hedge
        exact hedge.ne heq
      have hstrict := hhead
        (⟨first.1, first.2.1⟩ : PaperParticleLabel s)
        (⟨second.1, second.2.1⟩ : PaperParticleLabel s)
        (by
          intro heq
          apply hne
          exact Subtype.ext (congrArg
            (fun label : PaperParticleLabel s ↦ label.1) heq))
      unfold equation579UnorderedPenroseCloseEvent
      change ¬ dist
        (Boltzmann.position (z ⟨first.1, first.2.1⟩))
        (Boltzmann.position (z ⟨second.1, second.2.1⟩)) ≤ epsilon
      exact not_le_of_gt hstrict

private theorem equation579ComplementProduct_eq_one_of_strictHead
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ)
    (hhead : ∀ first second : PaperParticleLabel s, first ≠ second →
      epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))) :
    (∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
        (1 - penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge))) = 1 := by
  classical
  apply Finset.prod_eq_one
  intro edge _
  simp [penroseEventIndicator,
    equation579UnorderedPenroseCloseEvent_false_of_strictHead
      z epsilon hhead edge]

private noncomputable def equation579TailCoversPaperLabel
    {d s n : ℕ} (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ)
    (label : PaperParticleLabel s) : ℝ :=
  if ∃ tailLabel : Equation580TailLabel s n,
      dist (Boltzmann.position (z label))
        (Boltzmann.position
          (zTail (equation580TailLabelEquivFin s n tailLabel))) ≤ epsilon
    then 1 else 0

private theorem retainedTailCoverageIndicator_toReal_eq_paperLabelProduct
    {d s n : ℕ} (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (zTail : Boltzmann.Configuration d n)
    (epsilon : ℝ) :
    (retainedTailCoverageIndicator
      (fun retainedLabel : Equation580RetainedLabel H1 ↦
        Boltzmann.position
          (restrictPaperConfiguration H1 z retainedLabel))
      (fun tailLabel : Equation580TailLabel s n ↦
        Boltzmann.position
          (zTail (equation580TailLabelEquivFin s n tailLabel)))
      epsilon).toReal =
      ∏ label : {label : ℕ // label ∈ H1.1},
        equation579TailCoversPaperLabel z zTail epsilon
          ⟨label.1, (Finset.mem_powerset.mp H1.2) label.2⟩ := by
  classical
  unfold retainedTailCoverageIndicator equation579TailCoversPaperLabel
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro label _
  change
    (if ∃ q : Equation580TailLabel s n,
        dist
          (Boltzmann.position
            (z ⟨label.1, (Finset.mem_powerset.mp H1.2) label.2⟩))
          (Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n q))) ≤ epsilon
      then (1 : ℝ≥0∞) else 0).toReal =
    if ∃ tailLabel : Equation580TailLabel s n,
        dist
          (Boltzmann.position
            (z ⟨label.1, (Finset.mem_powerset.mp H1.2) label.2⟩))
          (Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel))) ≤ epsilon
      then 1 else 0
  split <;> rfl

private theorem paperLabelProduct_one_sub_tailCoverage_eq_strictIndicator
    {d s n : ℕ} (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    (∏ label : PaperParticleLabel s,
      (1 - equation579TailCoversPaperLabel z zTail epsilon label)) =
      if (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
          epsilon < dist (Boltzmann.position (z label))
            (Boltzmann.position (zTail tailLabel)))
        then 1 else 0 := by
  classical
  by_cases hstrict : ∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
      epsilon < dist (Boltzmann.position (z label))
        (Boltzmann.position (zTail tailLabel))
  · rw [ite_eq_left hstrict]
    apply Finset.prod_eq_one
    intro label _
    have hnotCovered : ¬ ∃ tailLabel : Equation580TailLabel s n,
        dist (Boltzmann.position (z label))
          (Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel))) ≤ epsilon := by
      rintro ⟨tailLabel, hclose⟩
      exact (not_le_of_gt
        (hstrict label (equation580TailLabelEquivFin s n tailLabel))) hclose
    simp [equation579TailCoversPaperLabel, hnotCovered]
  · rw [ite_eq_right hstrict]
    simp only [not_forall] at hstrict
    obtain ⟨label, hlabel⟩ := hstrict
    obtain ⟨tailLabel, hclose⟩ := hlabel
    have hcovered : ∃ paperTailLabel : Equation580TailLabel s n,
        dist (Boltzmann.position (z label))
          (Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n paperTailLabel))) ≤
          epsilon := by
      refine ⟨(equation580TailLabelEquivFin s n).symm tailLabel, ?_⟩
      simpa using (not_lt.mp hclose)
    apply Finset.prod_eq_zero (Finset.mem_univ label)
    simp [equation579TailCoversPaperLabel, hcovered]

private theorem equation579FixedNH1BooleanSum_eq_strictHeadTailIndicator
    {d s n : ℕ} (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ)
    (hhead : ∀ first second : PaperParticleLabel s, first ≠ second →
      epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))) :
    (∑ H1 : PaperLabelSubset s,
      (equation579PaperExternalIndicator H1 z epsilon).toReal *
        ((-1 : ℝ) ^ H1.1.card *
          ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
            (1 - penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent z epsilon edge))) *
        (retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon).toReal) =
      if (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
          epsilon < dist (Boltzmann.position (z label))
            (Boltzmann.position (zTail tailLabel)))
        then 1 else 0 := by
  classical
  simp_rw [equation579PaperExternalIndicator_toReal_eq_one_of_strictHead
    _ _ _ hhead]
  simp_rw [equation579ComplementProduct_eq_one_of_strictHead
    _ _ _ hhead]
  simp_rw [retainedTailCoverageIndicator_toReal_eq_paperLabelProduct]
  simp only [one_mul, mul_one]
  rw [sum_paperLabelSubset_neg_one_pow_mul_prod]
  exact paperLabelProduct_one_sub_tailCoverage_eq_strictIndicator
    z zTail epsilon

private theorem retainedTailCoverageIndicator_le_one
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d)
    (tail : Q → Boltzmann.Position d) (epsilon : ℝ) :
    retainedTailCoverageIndicator retained tail epsilon ≤ 1 := by
  classical
  unfold retainedTailCoverageIndicator
  apply Finset.prod_le_one₀
  · intro p _
    split_ifs <;> simp
  · intro p _
    split_ifs <;> simp

private theorem measurable_retainedTailCoverageIndicator
    {d : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]
    (retained : P → Boltzmann.Position d) (epsilon : ℝ) :
    Measurable (fun tail : Q → Boltzmann.PhasePoint d ↦
      retainedTailCoverageIndicator retained
        (fun q ↦ Boltzmann.position (tail q)) epsilon) := by
  classical
  unfold retainedTailCoverageIndicator
  apply Finset.measurable_prod
  intro p _
  apply Measurable.ite
  · change MeasurableSet {tail : Q → Boltzmann.PhasePoint d |
      ∃ q, dist (retained p) (Boltzmann.position (tail q)) ≤ epsilon}
    rw [show {tail : Q → Boltzmann.PhasePoint d |
        ∃ q, dist (retained p) (Boltzmann.position (tail q)) ≤ epsilon} =
      ⋃ q : Q, {tail : Q → Boltzmann.PhasePoint d |
        dist (retained p) (Boltzmann.position (tail q)) ≤ epsilon} by
          ext tail
          simp]
    apply MeasurableSet.iUnion
    intro q
    exact measurableSet_le (by
      unfold Boltzmann.position
      fun_prop) measurable_const
  · exact measurable_const
  · exact measurable_const

private theorem measurable_equation579TailCoverageIntegrand
    {d s n : ℕ} (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) :
    Measurable (fun zTail : Boltzmann.Configuration d n ↦
      retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity (fun w ↦ f0 w) zTail) := by
  have hcoverage := measurable_retainedTailCoverageIndicator
    (d := d) (P := Equation580RetainedLabel H1)
    (Q := Equation580TailLabel s n)
    (fun retainedLabel : Equation580RetainedLabel H1 ↦
      Boltzmann.position (restrictPaperConfiguration H1 z retainedLabel))
    epsilon
  have hprecompose : Measurable
      (fun zTail : Boltzmann.Configuration d n ↦
        fun tailLabel : Equation580TailLabel s n ↦
          zTail (equation580TailLabelEquivFin s n tailLabel)) := by
    fun_prop
  exact (hcoverage.comp hprecompose).mul
    (measurable_productDensity f0.measurable_toFun)

private theorem integrable_equation579TailCoverageIntegrand_toReal
    {d s n : ℕ} (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d) :
    Integrable (fun zTail : Boltzmann.Configuration d n ↦
      (retainedTailCoverageIndicator
        (fun retainedLabel : Equation580RetainedLabel H1 ↦
          Boltzmann.position
            (restrictPaperConfiguration H1 z retainedLabel))
        (fun tailLabel : Equation580TailLabel s n ↦
          Boltzmann.position
            (zTail (equation580TailLabelEquivFin s n tailLabel)))
        epsilon * productDensity (fun w ↦ f0 w) zTail).toReal)
      (volume.restrict (Boltzmann.nonoverlapSet d n epsilon)) := by
  apply integrable_toReal_of_lintegral_ne_top
  · exact (measurable_equation579TailCoverageIntegrand
      H1 z epsilon f0).aemeasurable
  · apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      (∫⁻ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon * productDensity (fun w ↦ f0 w) zTail ∂volume) ≤
          ∫⁻ zTail : Boltzmann.Configuration d n in
            Boltzmann.nonoverlapSet d n epsilon,
              productDensity (fun w ↦ f0 w) zTail ∂volume := by
        apply setLIntegral_mono'
          (Boltzmann.measurableSet_nonoverlapSet d n epsilon)
        intro zTail _
        calc
          retainedTailCoverageIndicator
                (fun retainedLabel : Equation580RetainedLabel H1 ↦
                  Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel))
                (fun tailLabel : Equation580TailLabel s n ↦
                  Boltzmann.position
                    (zTail (equation580TailLabelEquivFin s n tailLabel)))
                epsilon * productDensity (fun w ↦ f0 w) zTail ≤
              1 * productDensity (fun w ↦ f0 w) zTail :=
            mul_le_mul_left
              (retainedTailCoverageIndicator_le_one
                (fun retainedLabel : Equation580RetainedLabel H1 ↦
                  Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel))
                (fun tailLabel : Equation580TailLabel s n ↦
                  Boltzmann.position
                    (zTail (equation580TailLabelEquivFin s n tailLabel)))
                epsilon) _
          _ = productDensity (fun w ↦ f0 w) zTail := one_mul _
      _ ≤ ∫⁻ zTail : Boltzmann.Configuration d n,
          productDensity (fun w ↦ f0 w) zTail ∂volume :=
        setLIntegral_le_lintegral _ _
      _ = 1 := lintegral_productDensity_eq_one f0

private noncomputable def equation579FixedNH1BooleanCoefficient
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (epsilon : ℝ) : ℝ :=
  (equation579PaperExternalIndicator H1 z epsilon).toReal *
    ((-1 : ℝ) ^ H1.1.card *
      ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
        (1 - penroseEventIndicator
          (equation579UnorderedPenroseCloseEvent z epsilon edge)))

private theorem equation579FixedNH1BooleanCoefficient_eq_zero_of_headOverlap
    {d s : ℕ} (H1 : PaperLabelSubset s)
    (z : PaperConfiguration d s) (epsilon : ℝ)
    (first second : PaperParticleLabel s) (hne : first ≠ second)
    (hoverlap : dist (Boltzmann.position (z first))
      (Boltzmann.position (z second)) < epsilon) :
    equation579FixedNH1BooleanCoefficient H1 z epsilon = 0 := by
  classical
  by_cases hfirst : first.1 ∈ H1.1
  · by_cases hsecond : second.1 ∈ H1.1
    · have hnotRetained : ¬ ∀ (p q : Equation580RetainedLabel H1), p ≠ q →
          epsilon ≤ dist
            (Boltzmann.position (restrictPaperConfiguration H1 z p))
            (Boltzmann.position (restrictPaperConfiguration H1 z q)) := by
        intro hall
        have hle := hall ⟨first.1, hfirst⟩ ⟨second.1, hsecond⟩
          (by
            intro heq
            apply hne
            exact Subtype.ext (congrArg
              (fun label : Equation580RetainedLabel H1 ↦ label.1) heq))
        exact (not_le_of_gt hoverlap) hle
      have hexternal : equation579PaperExternalIndicator H1 z epsilon = 0 := by
        unfold equation579PaperExternalIndicator
          retainedPairwiseNonoverlapIndicator
        rw [ite_eq_right hnotRetained, zero_mul]
      simp [equation579FixedNH1BooleanCoefficient, hexternal]
    · have hnotCross : ¬ ∀ (p : Equation580RetainedLabel H1)
          (q : PaperComplementLabel s H1.1),
          epsilon ≤ dist
            (Boltzmann.position (restrictPaperConfiguration H1 z p))
            (Boltzmann.position (z ⟨q.1, q.2.1⟩)) := by
        intro hall
        have hle := hall ⟨first.1, hfirst⟩
          ⟨second.1, second.2, hsecond⟩
        exact (not_le_of_gt hoverlap) hle
      have hcross :
          equation579PaperRetainedComplementNonoverlapIndicator
            H1 z epsilon = 0 := by
        unfold equation579PaperRetainedComplementNonoverlapIndicator
        rw [ite_eq_right hnotCross]
      simp [equation579FixedNH1BooleanCoefficient,
        equation579PaperExternalIndicator, hcross]
  · by_cases hsecond : second.1 ∈ H1.1
    · have hnotCross : ¬ ∀ (p : Equation580RetainedLabel H1)
          (q : PaperComplementLabel s H1.1),
          epsilon ≤ dist
            (Boltzmann.position (restrictPaperConfiguration H1 z p))
            (Boltzmann.position (z ⟨q.1, q.2.1⟩)) := by
        intro hall
        have hle := hall ⟨second.1, hsecond⟩
          ⟨first.1, first.2, hfirst⟩
        change epsilon ≤ dist (Boltzmann.position (z second))
          (Boltzmann.position (z first)) at hle
        have hle' : epsilon ≤ dist (Boltzmann.position (z first))
            (Boltzmann.position (z second)) := by
          simpa only [dist_comm] using hle
        exact (not_le_of_gt hoverlap) hle'
      have hcross :
          equation579PaperRetainedComplementNonoverlapIndicator
            H1 z epsilon = 0 := by
        unfold equation579PaperRetainedComplementNonoverlapIndicator
        rw [ite_eq_right hnotCross]
      simp [equation579FixedNH1BooleanCoefficient,
        equation579PaperExternalIndicator, hcross]
    · let firstComplement : PaperComplementLabel s H1.1 :=
        ⟨first.1, first.2, hfirst⟩
      let secondComplement : PaperComplementLabel s H1.1 :=
        ⟨second.1, second.2, hsecond⟩
      have hcomplementNe : firstComplement ≠ secondComplement := by
        intro heq
        apply hne
        exact Subtype.ext (congrArg
          (fun label : PaperComplementLabel s H1.1 ↦ label.1) heq)
      let edge : Equation579UnorderedPenroseEdge H1 :=
        ⟨s(firstComplement, secondComplement), by
          change (⊤ : SimpleGraph (PaperComplementLabel s H1.1)).Adj
            firstComplement secondComplement
          simpa using hcomplementNe⟩
      have hclose : equation579UnorderedPenroseCloseEvent
          z epsilon edge := by
        unfold equation579UnorderedPenroseCloseEvent
        change dist (Boltzmann.position (z first))
          (Boltzmann.position (z second)) ≤ epsilon
        exact hoverlap.le
      have hproduct :
          (∏ candidate ∈ equation579UnorderedPenrosePossibleEdges H1,
            (1 - penroseEventIndicator
              (equation579UnorderedPenroseCloseEvent
                z epsilon candidate))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ edge)
        simp [penroseEventIndicator, hclose]
      simp [equation579FixedNH1BooleanCoefficient, hproduct]

private theorem equation579FixedNH1BooleanSum_eq_strictFullHeadIndicator
    {d s n : ℕ} (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ)
    (hboundary :
      (∀ first second : PaperParticleLabel s, first ≠ second →
        epsilon ≤ dist (Boltzmann.position (z first))
          (Boltzmann.position (z second))) ↔
      (∀ first second : PaperParticleLabel s, first ≠ second →
        epsilon < dist (Boltzmann.position (z first))
          (Boltzmann.position (z second)))) :
    (∑ H1 : PaperLabelSubset s,
      equation579FixedNH1BooleanCoefficient H1 z epsilon *
        (retainedTailCoverageIndicator
          (fun retainedLabel : Equation580RetainedLabel H1 ↦
            Boltzmann.position
              (restrictPaperConfiguration H1 z retainedLabel))
          (fun tailLabel : Equation580TailLabel s n ↦
            Boltzmann.position
              (zTail (equation580TailLabelEquivFin s n tailLabel)))
          epsilon).toReal) =
      if ((∀ first second : PaperParticleLabel s, first ≠ second →
            epsilon < dist (Boltzmann.position (z first))
              (Boltzmann.position (z second))) ∧
          (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
            epsilon < dist (Boltzmann.position (z label))
              (Boltzmann.position (zTail tailLabel))))
        then 1 else 0 := by
  classical
  by_cases hhead : ∀ first second : PaperParticleLabel s,
      first ≠ second → epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))
  · have hcore := equation579FixedNH1BooleanSum_eq_strictHeadTailIndicator
      z zTail epsilon hhead
    by_cases htail : ∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
        epsilon < dist (Boltzmann.position (z label))
          (Boltzmann.position (zTail tailLabel))
    · rw [ite_eq_left ⟨hhead, htail⟩]
      simpa only [equation579FixedNH1BooleanCoefficient, ite_eq_left htail]
        using hcore
    · rw [ite_eq_right (fun hall ↦ htail hall.2)]
      simpa only [equation579FixedNH1BooleanCoefficient, ite_eq_right htail]
        using hcore
  · rw [ite_eq_right (fun hall ↦ hhead hall.1)]
    have hnotClosed : ¬ ∀ first second : PaperParticleLabel s,
        first ≠ second → epsilon ≤ dist (Boltzmann.position (z first))
          (Boltzmann.position (z second)) := by
      intro hclosed
      exact hhead (hboundary.mp hclosed)
    push Not at hnotClosed
    obtain ⟨first, second, hne, hoverlap⟩ := hnotClosed
    apply Finset.sum_eq_zero
    intro H1 _
    rw [equation579FixedNH1BooleanCoefficient_eq_zero_of_headOverlap
      H1 z epsilon first second hne hoverlap, zero_mul]

private theorem equation579FixedNH1TailIntegralSum_eq_strictHeadTailIntegral
    {d s n : ℕ} (z : PaperConfiguration d s) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d)
    (hhead : ∀ first second : PaperParticleLabel s, first ≠ second →
      epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))) :
    (∑ H1 : PaperLabelSubset s,
      equation579FixedNH1BooleanCoefficient H1 z epsilon *
        (equation579FixedNTailCoverageIntegral
          (n := n) H1 z epsilon f0).toReal) =
      ∫ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        (if (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
            epsilon < dist (Boltzmann.position (z label))
              (Boltzmann.position (zTail tailLabel)))
          then 1 else 0) *
            (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
  classical
  calc
    (∑ H1 : PaperLabelSubset s,
        equation579FixedNH1BooleanCoefficient H1 z epsilon *
          (equation579FixedNTailCoverageIntegral
            (n := n) H1 z epsilon f0).toReal) =
        ∑ H1 : PaperLabelSubset s,
          ∫ zTail : Boltzmann.Configuration d n in
              Boltzmann.nonoverlapSet d n epsilon,
            equation579FixedNH1BooleanCoefficient H1 z epsilon *
              (retainedTailCoverageIndicator
                (fun retainedLabel : Equation580RetainedLabel H1 ↦
                  Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel))
                (fun tailLabel : Equation580TailLabel s n ↦
                  Boltzmann.position
                    (zTail
                      (equation580TailLabelEquivFin s n tailLabel)))
                epsilon * productDensity (fun w ↦ f0 w) zTail).toReal
                  ∂volume := by
      apply Finset.sum_congr rfl
      intro H1 _
      rw [equation579FixedNTailCoverageIntegral_toReal_eq_integral]
      rw [integral_const_mul]
    _ = ∫ zTail : Boltzmann.Configuration d n in
            Boltzmann.nonoverlapSet d n epsilon,
          ∑ H1 : PaperLabelSubset s,
            equation579FixedNH1BooleanCoefficient H1 z epsilon *
              (retainedTailCoverageIndicator
                (fun retainedLabel : Equation580RetainedLabel H1 ↦
                  Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel))
                (fun tailLabel : Equation580TailLabel s n ↦
                  Boltzmann.position
                    (zTail
                      (equation580TailLabelEquivFin s n tailLabel)))
                epsilon * productDensity (fun w ↦ f0 w) zTail).toReal
                    ∂volume := by
      symm
      apply integral_finsetSum
      intro H1 _
      exact (integrable_equation579TailCoverageIntegrand_toReal
        H1 z epsilon f0).const_mul _
    _ = ∫ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        (if (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
            epsilon < dist (Boltzmann.position (z label))
              (Boltzmann.position (zTail tailLabel)))
          then 1 else 0) *
            (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
      apply integral_congr_ae
      filter_upwards with zTail
      simp_rw [ENNReal.toReal_mul]
      calc
        (∑ H1 : PaperLabelSubset s,
            equation579FixedNH1BooleanCoefficient H1 z epsilon *
              ((retainedTailCoverageIndicator
                (fun retainedLabel : Equation580RetainedLabel H1 ↦
                  Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel))
                (fun tailLabel : Equation580TailLabel s n ↦
                  Boltzmann.position
                    (zTail
                      (equation580TailLabelEquivFin s n tailLabel)))
                epsilon).toReal *
                  (productDensity (fun w ↦ f0 w) zTail).toReal)) =
            (∑ H1 : PaperLabelSubset s,
              equation579FixedNH1BooleanCoefficient H1 z epsilon *
                (retainedTailCoverageIndicator
                  (fun retainedLabel : Equation580RetainedLabel H1 ↦
                    Boltzmann.position
                      (restrictPaperConfiguration H1 z retainedLabel))
                  (fun tailLabel : Equation580TailLabel s n ↦
                    Boltzmann.position
                      (zTail
                        (equation580TailLabelEquivFin s n tailLabel)))
                  epsilon).toReal) *
                    (productDensity (fun w ↦ f0 w) zTail).toReal := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro H1 _
          ring
        _ = (if (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
              epsilon < dist (Boltzmann.position (z label))
                (Boltzmann.position (zTail tailLabel)))
            then 1 else 0) *
              (productDensity (fun w ↦ f0 w) zTail).toReal := by
          apply congrArg
            (fun value : ℝ ↦ value *
              (productDensity (fun w ↦ f0 w) zTail).toReal)
          simpa only [equation579FixedNH1BooleanCoefficient] using
            equation579FixedNH1BooleanSum_eq_strictHeadTailIndicator
              z zTail epsilon hhead

private theorem equation579FixedNH1TailIntegralSum_eq_strictFullHeadIntegral
    {d s n : ℕ} (z : PaperConfiguration d s) (epsilon : ℝ)
    (f0 : OneParticleProbabilityDensity d)
    (hboundary :
      (∀ first second : PaperParticleLabel s, first ≠ second →
        epsilon ≤ dist (Boltzmann.position (z first))
          (Boltzmann.position (z second))) ↔
      (∀ first second : PaperParticleLabel s, first ≠ second →
        epsilon < dist (Boltzmann.position (z first))
          (Boltzmann.position (z second)))) :
    (∑ H1 : PaperLabelSubset s,
      equation579FixedNH1BooleanCoefficient H1 z epsilon *
        (equation579FixedNTailCoverageIntegral
          (n := n) H1 z epsilon f0).toReal) =
      ∫ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        (if ((∀ first second : PaperParticleLabel s, first ≠ second →
                epsilon < dist (Boltzmann.position (z first))
                  (Boltzmann.position (z second))) ∧
              (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
                epsilon < dist (Boltzmann.position (z label))
                  (Boltzmann.position (zTail tailLabel))))
          then 1 else 0) *
            (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
  classical
  by_cases hhead : ∀ first second : PaperParticleLabel s,
      first ≠ second → epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))
  · calc
      (∑ H1 : PaperLabelSubset s,
          equation579FixedNH1BooleanCoefficient H1 z epsilon *
            (equation579FixedNTailCoverageIntegral
              (n := n) H1 z epsilon f0).toReal) =
          ∫ zTail : Boltzmann.Configuration d n in
              Boltzmann.nonoverlapSet d n epsilon,
            (if (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
                epsilon < dist (Boltzmann.position (z label))
                  (Boltzmann.position (zTail tailLabel)))
              then 1 else 0) *
                (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume :=
        equation579FixedNH1TailIntegralSum_eq_strictHeadTailIntegral
          z epsilon f0 hhead
      _ = ∫ zTail : Boltzmann.Configuration d n in
            Boltzmann.nonoverlapSet d n epsilon,
          (if ((∀ first second : PaperParticleLabel s,
                  first ≠ second →
                    epsilon < dist (Boltzmann.position (z first))
                      (Boltzmann.position (z second))) ∧
                (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
                  epsilon < dist (Boltzmann.position (z label))
                    (Boltzmann.position (zTail tailLabel))))
            then 1 else 0) *
              (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
        apply integral_congr_ae
        filter_upwards with zTail
        by_cases htail : ∀ label : PaperParticleLabel s,
            ∀ tailLabel : Fin n,
              epsilon < dist (Boltzmann.position (z label))
                (Boltzmann.position (zTail tailLabel))
        · rw [ite_eq_left htail, ite_eq_left ⟨hhead, htail⟩]
        · rw [ite_eq_right htail, ite_eq_right (fun hall ↦ htail hall.2)]
  · have hnotClosed : ¬ ∀ first second : PaperParticleLabel s,
        first ≠ second → epsilon ≤ dist (Boltzmann.position (z first))
          (Boltzmann.position (z second)) := by
      intro hclosed
      exact hhead (hboundary.mp hclosed)
    push Not at hnotClosed
    obtain ⟨first, second, hne, hoverlap⟩ := hnotClosed
    have hleft : (∑ H1 : PaperLabelSubset s,
        equation579FixedNH1BooleanCoefficient H1 z epsilon *
          (equation579FixedNTailCoverageIntegral
            (n := n) H1 z epsilon f0).toReal) = 0 := by
      apply Finset.sum_eq_zero
      intro H1 _
      rw [equation579FixedNH1BooleanCoefficient_eq_zero_of_headOverlap
        H1 z epsilon first second hne hoverlap, zero_mul]
    rw [hleft]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards with zTail
    rw [ite_eq_right (fun hall ↦ hhead hall.1), zero_mul]
    rfl

private theorem paperPairwiseNonoverlap_iff_configurationNonoverlap
    {d s : ℕ} (z : PaperConfiguration d s) (epsilon : ℝ) :
    (∀ first second : PaperParticleLabel s, first ≠ second →
      epsilon ≤ dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))) ↔
      Boltzmann.Nonoverlap epsilon (paperConfigurationToConfiguration z) := by
  constructor
  · intro hpaper first second hne
    have h := hpaper
      ((paperParticleLabelEquivFin s).symm first)
      ((paperParticleLabelEquivFin s).symm second)
      ((paperParticleLabelEquivFin s).symm.injective.ne hne)
    have hfirst : (paperParticleLabelEquivFin s).symm first =
        finToPaperParticleLabel first := rfl
    have hsecond : (paperParticleLabelEquivFin s).symm second =
        finToPaperParticleLabel second := rfl
    rw [hfirst, hsecond] at h
    simpa only [paperConfigurationToConfiguration_apply] using h
  · intro hconfiguration first second hne
    have h := hconfiguration
      (paperParticleLabelEquivFin s first)
      (paperParticleLabelEquivFin s second)
      ((paperParticleLabelEquivFin s).injective.ne hne)
    have hfirst : finToPaperParticleLabel
        (paperParticleLabelEquivFin s first) = first :=
      (paperParticleLabelEquivFin s).symm_apply_apply first
    have hsecond : finToPaperParticleLabel
        (paperParticleLabelEquivFin s second) = second :=
      (paperParticleLabelEquivFin s).symm_apply_apply second
    simpa only [paperConfigurationToConfiguration_apply,
      hfirst, hsecond] using h

private theorem paperPairwiseStrict_iff_configurationStrict
    {d s : ℕ} (z : PaperConfiguration d s) (epsilon : ℝ) :
    (∀ first second : PaperParticleLabel s, first ≠ second →
      epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))) ↔
      ∀ first second : Fin s, first ≠ second →
        epsilon < dist
          (Boltzmann.position ((paperConfigurationToConfiguration z) first))
          (Boltzmann.position
            ((paperConfigurationToConfiguration z) second)) := by
  constructor
  · intro hpaper first second hne
    have h := hpaper
      ((paperParticleLabelEquivFin s).symm first)
      ((paperParticleLabelEquivFin s).symm second)
      ((paperParticleLabelEquivFin s).symm.injective.ne hne)
    have hfirst : (paperParticleLabelEquivFin s).symm first =
        finToPaperParticleLabel first := rfl
    have hsecond : (paperParticleLabelEquivFin s).symm second =
        finToPaperParticleLabel second := rfl
    rw [hfirst, hsecond] at h
    simpa only [paperConfigurationToConfiguration_apply] using h
  · intro hconfiguration first second hne
    have h := hconfiguration
      (paperParticleLabelEquivFin s first)
      (paperParticleLabelEquivFin s second)
      ((paperParticleLabelEquivFin s).injective.ne hne)
    have hfirst : finToPaperParticleLabel
        (paperParticleLabelEquivFin s first) = first :=
      (paperParticleLabelEquivFin s).symm_apply_apply first
    have hsecond : finToPaperParticleLabel
        (paperParticleLabelEquivFin s second) = second :=
      (paperParticleLabelEquivFin s).symm_apply_apply second
    simpa only [paperConfigurationToConfiguration_apply,
      hfirst, hsecond] using h

private theorem equation579FixedNH1TailIntegralSum_ae_eq_strictFullHeadIntegral
    {d s n : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) :
    (fun z : Boltzmann.Configuration d s ↦
      ∑ H1 : PaperLabelSubset s,
        (equation579PaperExternalIndicator H1
            ((paperConfigurationMeasurableEquiv d s).symm z) epsilon).toReal *
          ((-1 : ℝ) ^ H1.1.card *
            ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
              (1 - penroseEventIndicator
                (equation579UnorderedPenroseCloseEvent
                  ((paperConfigurationMeasurableEquiv d s).symm z)
                    epsilon edge))) *
          (equation579FixedNTailCoverageIntegral
            (n := n) H1
              ((paperConfigurationMeasurableEquiv d s).symm z)
              epsilon f0).toReal) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s ↦
        ∫ zTail : Boltzmann.Configuration d n in
            Boltzmann.nonoverlapSet d n epsilon,
          (if ((∀ first second : PaperParticleLabel s,
                    first ≠ second →
                      epsilon < dist
                        (Boltzmann.position
                          ((paperConfigurationMeasurableEquiv d s).symm
                            z first))
                        (Boltzmann.position
                          ((paperConfigurationMeasurableEquiv d s).symm
                            z second))) ∧
                (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
                  epsilon < dist
                    (Boltzmann.position
                      ((paperConfigurationMeasurableEquiv d s).symm z label))
                    (Boltzmann.position (zTail tailLabel))))
            then 1 else 0) *
              (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
  have hsets := Boltzmann.Statistical.nonoverlapSet_ae_eq_strict
    (d := d) (N := s) hepsilon
  filter_upwards [hsets] with z hz
  apply equation579FixedNH1TailIntegralSum_eq_strictFullHeadIntegral
  rw [paperPairwiseNonoverlap_iff_configurationNonoverlap,
    paperPairwiseStrict_iff_configurationStrict]
  apply iff_of_eq
  change
    (∀ first second : Fin s, first ≠ second →
      epsilon ≤ dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))) =
    (∀ first second : Fin s, first ≠ second →
      epsilon < dist (Boltzmann.position (z first))
        (Boltzmann.position (z second))) at hz
  exact hz

private theorem appendConfiguration_strict_iff
    {d s n : ℕ} (z : Boltzmann.Configuration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    (∀ first second : Fin (s + n), first ≠ second →
      epsilon < dist
        (Boltzmann.position (appendConfiguration z zTail first))
        (Boltzmann.position (appendConfiguration z zTail second))) ↔
      (∀ first second : Fin s, first ≠ second →
        epsilon < dist (Boltzmann.position (z first))
          (Boltzmann.position (z second))) ∧
      (∀ first second : Fin n, first ≠ second →
        epsilon < dist (Boltzmann.position (zTail first))
          (Boltzmann.position (zTail second))) ∧
      (∀ first : Fin s, ∀ second : Fin n,
        epsilon < dist (Boltzmann.position (z first))
          (Boltzmann.position (zTail second))) := by
  constructor
  · intro hfull
    refine ⟨?_, ?_, ?_⟩
    · intro first second hne
      simpa only [appendConfiguration_castAdd] using
        hfull (Fin.castAdd n first) (Fin.castAdd n second)
          (by
            intro heq
            exact hne (Fin.castAdd_injective s n heq))
    · intro first second hne
      simpa only [appendConfiguration_natAdd] using
        hfull (Fin.natAdd s first) (Fin.natAdd s second)
          (by
            intro heq
            exact hne (Fin.natAdd_injective n s heq))
    · intro first second
      have hne : Fin.castAdd n first ≠ Fin.natAdd s second := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      have h := hfull (Fin.castAdd n first) (Fin.natAdd s second) hne
      simpa only [appendConfiguration_castAdd,
        appendConfiguration_natAdd] using h
  · rintro ⟨hhead, htail, hcross⟩
    intro first
    refine Fin.addCases (motive := fun first : Fin (s + n) ↦
      ∀ second : Fin (s + n), first ≠ second →
        epsilon < dist
          (Boltzmann.position (appendConfiguration z zTail first))
          (Boltzmann.position (appendConfiguration z zTail second)))
      ?_ ?_ first
    · intro headFirst second
      refine Fin.addCases (motive := fun second : Fin (s + n) ↦
        Fin.castAdd n headFirst ≠ second → epsilon < dist
          (Boltzmann.position
            (appendConfiguration z zTail (Fin.castAdd n headFirst)))
          (Boltzmann.position (appendConfiguration z zTail second)))
        ?_ ?_ second
      · intro headSecond hneFull
        simp only [appendConfiguration_castAdd]
        apply hhead headFirst headSecond
        intro heq
        apply hneFull
        exact congrArg (Fin.castAdd n) heq
      · intro tailSecond _
        simpa only [appendConfiguration_castAdd,
          appendConfiguration_natAdd] using hcross headFirst tailSecond
    · intro tailFirst second
      refine Fin.addCases (motive := fun second : Fin (s + n) ↦
        Fin.natAdd s tailFirst ≠ second → epsilon < dist
          (Boltzmann.position
            (appendConfiguration z zTail (Fin.natAdd s tailFirst)))
          (Boltzmann.position (appendConfiguration z zTail second)))
        ?_ ?_ second
      · intro headSecond _
        simpa only [appendConfiguration_castAdd,
          appendConfiguration_natAdd, dist_comm] using
            hcross headSecond tailFirst
      · intro tailSecond hneFull
        simp only [appendConfiguration_natAdd]
        apply htail tailFirst tailSecond
        intro heq
        apply hneFull
        exact congrArg (Fin.natAdd s) heq

private theorem paperHeadTailStrict_iff_configurationHeadTailStrict
    {d s n : ℕ} (z : PaperConfiguration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) :
    (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
      epsilon < dist (Boltzmann.position (z label))
        (Boltzmann.position (zTail tailLabel))) ↔
      ∀ label : Fin s, ∀ tailLabel : Fin n,
        epsilon < dist
          (Boltzmann.position ((paperConfigurationToConfiguration z) label))
          (Boltzmann.position (zTail tailLabel)) := by
  constructor
  · intro hpaper label tailLabel
    have h := hpaper ((paperParticleLabelEquivFin s).symm label) tailLabel
    have hlabel : (paperParticleLabelEquivFin s).symm label =
        finToPaperParticleLabel label := rfl
    rw [hlabel] at h
    simpa only [paperConfigurationToConfiguration_apply] using h
  · intro hconfiguration label tailLabel
    have h := hconfiguration (paperParticleLabelEquivFin s label) tailLabel
    have hlabel : finToPaperParticleLabel
        (paperParticleLabelEquivFin s label) = label :=
      (paperParticleLabelEquivFin s).symm_apply_apply label
    simpa only [paperConfigurationToConfiguration_apply, hlabel] using h

private noncomputable def equation579StrictVisibleTailIndicator
    {d s n : ℕ} (z : Boltzmann.Configuration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) : ℝ :=
  if ((∀ first second : PaperParticleLabel s, first ≠ second →
          epsilon < dist
            (Boltzmann.position
              ((paperConfigurationMeasurableEquiv d s).symm z first))
            (Boltzmann.position
              ((paperConfigurationMeasurableEquiv d s).symm z second))) ∧
      (∀ label : PaperParticleLabel s, ∀ tailLabel : Fin n,
        epsilon < dist
          (Boltzmann.position
            ((paperConfigurationMeasurableEquiv d s).symm z label))
          (Boltzmann.position (zTail tailLabel))))
    then 1 else 0

private noncomputable def equation579FullStrictIndicator
    {d s n : ℕ} (z : Boltzmann.Configuration d s)
    (zTail : Boltzmann.Configuration d n) (epsilon : ℝ) : ℝ :=
  if (∀ first second : Fin (s + n), first ≠ second →
      epsilon < dist
        (Boltzmann.position (appendConfiguration z zTail first))
        (Boltzmann.position (appendConfiguration z zTail second)))
    then 1 else 0

private theorem equation579StrictVisibleTailIntegral_ae_eq_fullNonoverlapIntegral
    {d s n : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) :
    (fun z : Boltzmann.Configuration d s ↦
      ∫ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        equation579StrictVisibleTailIndicator z zTail epsilon *
          (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s ↦
        ∫ zTail : Boltzmann.Configuration d n,
          (nonoverlapIndicator d (s + n) epsilon
            (appendConfiguration z zTail)).toReal *
              (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
  have hfull := Boltzmann.Statistical.nonoverlapIndicator_ae_eq_strict
    (d := d) (N := s + n) hepsilon
  have hpairs :
      (fun parts : Boltzmann.Configuration d s ×
          Boltzmann.Configuration d n ↦
        nonoverlapIndicator d (s + n) epsilon
          (appendConfiguration parts.1 parts.2)) =ᵐ[
            (volume : Measure (Boltzmann.Configuration d s)).prod
              (volume : Measure (Boltzmann.Configuration d n))]
      (fun parts : Boltzmann.Configuration d s ×
          Boltzmann.Configuration d n ↦
        if (∀ first second : Fin (s + n), first ≠ second →
            epsilon < dist
              (Boltzmann.position
                (appendConfiguration parts.1 parts.2 first))
              (Boltzmann.position
                (appendConfiguration parts.1 parts.2 second)))
          then (1 : ℝ≥0∞) else 0) := by
    have hcomp :=
      (Boltzmann.HardSphere.measurePreserving_definition538ConfigurationHeadTailMeasurableEquiv
        d s n).symm.quasiMeasurePreserving.ae_eq_comp hfull
    filter_upwards [hcomp] with parts hparts
    simpa only [Function.comp_apply,
      Boltzmann.HardSphere.definition538ConfigurationHeadTailMeasurableEquiv_symm_apply,
      configurationAppendEquiv_apply] using hparts
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d s)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin s ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin s ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  letI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d n)) := by
    change SigmaFinite (Measure.pi
      (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d))))
    exact Measure.pi.sigmaFinite
      (fun _ : Fin n ↦ (volume : Measure (Boltzmann.PhasePoint d)))
  have hslices := Measure.ae_ae_eq_curry_of_prod hpairs
  have htailSets := Boltzmann.Statistical.nonoverlapSet_ae_eq_strict
    (d := d) (N := n) hepsilon
  filter_upwards [hslices] with z hz
  have hclosedToStrict :
      (∫ zTail : Boltzmann.Configuration d n,
        (nonoverlapIndicator d (s + n) epsilon
          (appendConfiguration z zTail)).toReal *
            (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume) =
      ∫ zTail : Boltzmann.Configuration d n,
        equation579FullStrictIndicator z zTail epsilon *
          (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
    apply integral_congr_ae
    filter_upwards [hz] with zTail hztail
    change nonoverlapIndicator d (s + n) epsilon
        (appendConfiguration z zTail) =
      (if (∀ first second : Fin (s + n), first ≠ second →
          epsilon < dist
            (Boltzmann.position (appendConfiguration z zTail first))
            (Boltzmann.position (appendConfiguration z zTail second)))
        then (1 : ℝ≥0∞) else 0) at hztail
    rw [hztail]
    simp only [equation579FullStrictIndicator]
    split <;> rfl
  have hstrictSupport :
      (∫ zTail : Boltzmann.Configuration d n in
          Boltzmann.nonoverlapSet d n epsilon,
        equation579FullStrictIndicator z zTail epsilon *
          (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume) =
      ∫ zTail : Boltzmann.Configuration d n,
        equation579FullStrictIndicator z zTail epsilon *
          (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro zTail hnotTail
    have hnotTailStrict : ¬ ∀ first second : Fin n, first ≠ second →
        epsilon < dist (Boltzmann.position (zTail first))
          (Boltzmann.position (zTail second)) := by
      intro htailStrict
      apply hnotTail
      intro first second hne
      exact (htailStrict first second hne).le
    have hnotFullStrict : ¬ ∀ first second : Fin (s + n),
        first ≠ second → epsilon < dist
          (Boltzmann.position (appendConfiguration z zTail first))
          (Boltzmann.position (appendConfiguration z zTail second)) := by
      intro hfullStrict
      exact hnotTailStrict
        ((appendConfiguration_strict_iff z zTail epsilon).mp
          hfullStrict).2.1
    simp [equation579FullStrictIndicator, hnotFullStrict]
  rw [hclosedToStrict, ← hstrictSupport]
  apply setIntegral_congr_ae
    (Boltzmann.measurableSet_nonoverlapSet d n epsilon)
  filter_upwards [htailSets] with zTail htailBoundary htailMem
  have htailStrict : ∀ first second : Fin n, first ≠ second →
      epsilon < dist (Boltzmann.position (zTail first))
        (Boltzmann.position (zTail second)) := by
    exact (iff_of_eq htailBoundary).mp htailMem
  have hindicator : equation579StrictVisibleTailIndicator z zTail epsilon =
      equation579FullStrictIndicator z zTail epsilon := by
    unfold equation579StrictVisibleTailIndicator
      equation579FullStrictIndicator
    apply if_congr
    · rw [appendConfiguration_strict_iff]
      rw [paperPairwiseStrict_iff_configurationStrict,
        paperHeadTailStrict_iff_configurationHeadTailStrict]
      simp only [paperConfigurationToConfiguration,
        MeasurableEquiv.apply_symm_apply]
      constructor
      · rintro ⟨hhead, hcross⟩
        exact ⟨hhead, htailStrict, hcross⟩
      · rintro ⟨hhead, _htail, hcross⟩
        exact ⟨hhead, hcross⟩
    · rfl
    · rfl
  rw [hindicator]

theorem equation579FixedNH1TailIntegralSum_ae_eq_fullNonoverlapIntegral
    {d s n : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (f0 : OneParticleProbabilityDensity d) :
    (fun z : Boltzmann.Configuration d s ↦
      ∑ H1 : PaperLabelSubset s,
        (equation579PaperExternalIndicator H1
            ((paperConfigurationMeasurableEquiv d s).symm z) epsilon).toReal *
          ((-1 : ℝ) ^ H1.1.card *
            ∏ edge ∈ equation579UnorderedPenrosePossibleEdges H1,
              (1 - penroseEventIndicator
                (equation579UnorderedPenroseCloseEvent
                  ((paperConfigurationMeasurableEquiv d s).symm z)
                    epsilon edge))) *
          (equation579FixedNTailCoverageIntegral
            (n := n) H1
              ((paperConfigurationMeasurableEquiv d s).symm z)
              epsilon f0).toReal) =ᵐ[volume]
      fun z : Boltzmann.Configuration d s ↦
        ∫ zTail : Boltzmann.Configuration d n,
          (nonoverlapIndicator d (s + n) epsilon
            (appendConfiguration z zTail)).toReal *
              (productDensity (fun w ↦ f0 w) zTail).toReal ∂volume := by
  simpa only [equation579FixedNH1BooleanCoefficient] using
    (equation579FixedNH1TailIntegralSum_ae_eq_strictFullHeadIntegral
      (n := n) hepsilon f0).trans
      (by
        simpa only [equation579StrictVisibleTailIndicator] using
          equation579StrictVisibleTailIntegral_ae_eq_fullNonoverlapIntegral
            (s := s) (n := n) hepsilon f0)


end

end Boltzmann.Main
