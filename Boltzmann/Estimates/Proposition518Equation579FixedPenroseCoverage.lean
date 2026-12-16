module

public import Boltzmann.Combinatorics.PenroseExpansion
public import Boltzmann.Estimates.Proposition518Equation579AmbientCoverage

/-!
# Fixed Penrose-output coverage boundary around equation (5.79)

On printed page 55, equations (5.76)--(5.77) apply a Penrose map to the
complement of a retained label set.  For one selected output `L2`, the signed
factor in (5.79) is

`(-1)^(|H1| + |L2|) * prod_(edge in L2) 1_edge *
  prod_(edge in AL(L2)) (1 - 1_edge)`.

This module freezes the corresponding finite zero-one multiplier for
arbitrary edge and output carriers, an explicitly supplied
`PenroseMapSpecification`, one certified output in its finite range, and a
supplied event predicate.  It then places the absolute value of that fixed
multiplier outside the complete ambient equation-(5.79) coverage series, in
the paper's displayed order.  The sharp bound drops only the allowed-edge
factors and retains the selected-edge product; a coarser corollary drops the
selected product as well.

This is a conditional fixed-output representation boundary.  It does not
construct the printed edge set, Penrose map, range output, forbidden set, or
physical contact event.  The abstract output type named `Forest` carries no
acyclicity theorem by itself.  The factor `1 - indicator` is the exact strict
complement used by the finite Penrose algebra; it does not repair the
paper's overlapping non-strict contact conventions pointwise.  No theorem
here identifies the selected product with the physical `1_L2`.

The retained tensor `(f^A(0))^{tensor H1}` is deliberately absent.  The
module also does not construct `H0`, prove `H1 union p(L2) = H0`, reindex a
paper graph, identify the full equation-(5.79) initial cumulant, sum over
Penrose outputs, prove Proposition 5.18, or derive a zero-time correlation
estimate.  In particular, the complete fixed summand of (5.79) is not
claimed to be bounded by the ambient series without a separate retained-
tensor bound.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Statistical
  Metric MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

private theorem finset_prod_eq_zero_or_one
    {Edge : Type*} [DecidableEq Edge]
    (A : Finset Edge) (factor : Edge → ℝ)
    (hfactor : ∀ edge ∈ A, factor edge = 0 ∨ factor edge = 1) :
    (∏ edge ∈ A, factor edge) = 0 ∨
      (∏ edge ∈ A, factor edge) = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert edge A hedge ih =>
      rw [Finset.prod_insert hedge]
      rcases hfactor edge (by simp) with hedgeZero | hedgeOne
      · simp [hedgeZero]
      · rw [hedgeOne, one_mul]
        apply ih
        intro current hcurrent
        exact hfactor current (by simp [hcurrent])

/-- The signed factor
`(-1)^(|H1| + |L2|) * 1^Pen_L2` associated with one output of an explicitly
supplied abstract Penrose map.  The selected and allowed products use the
exact complementary zero-one convention of the finite expansion. -/
noncomputable def equation579FixedPenroseMultiplier
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    (retainedCard : ℕ) (E : Finset Edge)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : Edge → Prop) : ℝ :=
  (-1 : ℝ) ^ (retainedCard + (specification.selected F.1).card) *
      (∏ edge ∈ specification.selected F.1,
        penroseEventIndicator (event edge)) *
    ∏ edge ∈ penroseAllowedSet E (specification.selected F.1)
        (specification.forbidden F.1),
      (1 - penroseEventIndicator (event edge))

private theorem abs_equation579FixedPenroseMultiplier_le_one
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    (retainedCard : ℕ) (E : Finset Edge)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : Edge → Prop) :
    |equation579FixedPenroseMultiplier
        retainedCard E specification F event| ≤ 1 := by
  have hselected :
      (∏ edge ∈ specification.selected F.1,
          penroseEventIndicator (event edge)) = 0 ∨
        (∏ edge ∈ specification.selected F.1,
          penroseEventIndicator (event edge)) = 1 := by
    apply finset_prod_eq_zero_or_one
    intro edge hedge
    by_cases hevent : event edge
    · exact Or.inr (by simp [penroseEventIndicator, hevent])
    · exact Or.inl (by simp [penroseEventIndicator, hevent])
  have hallowed :
      (∏ edge ∈ penroseAllowedSet E (specification.selected F.1)
          (specification.forbidden F.1),
          (1 - penroseEventIndicator (event edge))) = 0 ∨
        (∏ edge ∈ penroseAllowedSet E (specification.selected F.1)
          (specification.forbidden F.1),
          (1 - penroseEventIndicator (event edge))) = 1 := by
    apply finset_prod_eq_zero_or_one
    intro edge hedge
    by_cases hevent : event edge
    · exact Or.inl (by simp [penroseEventIndicator, hevent])
    · exact Or.inr (by simp [penroseEventIndicator, hevent])
  rcases hselected with hselected | hselected <;>
    rcases hallowed with hallowed | hallowed <;>
    simp [equation579FixedPenroseMultiplier, hselected, hallowed]

private theorem abs_equation579FixedPenroseMultiplier_le_selected
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    (retainedCard : ℕ) (E : Finset Edge)
    (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : Edge → Prop) :
    |equation579FixedPenroseMultiplier
        retainedCard E specification F event| ≤
      ∏ edge ∈ specification.selected F.1,
        penroseEventIndicator (event edge) := by
  have hselected :
      (∏ edge ∈ specification.selected F.1,
          penroseEventIndicator (event edge)) = 0 ∨
        (∏ edge ∈ specification.selected F.1,
          penroseEventIndicator (event edge)) = 1 := by
    apply finset_prod_eq_zero_or_one
    intro edge hedge
    by_cases hevent : event edge
    · exact Or.inr (by simp [penroseEventIndicator, hevent])
    · exact Or.inl (by simp [penroseEventIndicator, hevent])
  have hallowed :
      (∏ edge ∈ penroseAllowedSet E (specification.selected F.1)
          (specification.forbidden F.1),
          (1 - penroseEventIndicator (event edge))) = 0 ∨
        (∏ edge ∈ penroseAllowedSet E (specification.selected F.1)
          (specification.forbidden F.1),
          (1 - penroseEventIndicator (event edge))) = 1 := by
    apply finset_prod_eq_zero_or_one
    intro edge hedge
    by_cases hevent : event edge
    · exact Or.inl (by simp [penroseEventIndicator, hevent])
    · exact Or.inr (by simp [penroseEventIndicator, hevent])
  rcases hselected with hselected | hselected <;>
    rcases hallowed with hallowed | hallowed <;>
    simp [equation579FixedPenroseMultiplier, hselected, hallowed]

/-- Absolute coverage series for one certified output of an explicitly
supplied abstract Penrose map.  The external retained-configuration factor
and the fixed Penrose multiplier remain outside the complete normalized tail
series, as in the displayed order of equation (5.79). -/
noncomputable def
    grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : OneParticleProbabilityDensity d)
    (E : Finset Edge) (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : PaperConfiguration d s → Edge → Prop) : ℝ≥0∞ :=
  equation579PaperExternalIndicator H1 z epsilon *
    (ENNReal.ofReal
        |equation579FixedPenroseMultiplier H1.1.card E
          specification F (event z)| *
      ((grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        ∑' n : ℕ, inverseFactorial n *
          (boltzmannGradActivity d epsilon ^ n *
            ∫⁻ zTail : Boltzmann.Configuration d n in
                Boltzmann.nonoverlapSet d n epsilon,
              retainedTailCoverageIndicator
                (fun retainedLabel : Equation580RetainedLabel H1 ↦
                  Boltzmann.position
                    (restrictPaperConfiguration H1 z retainedLabel))
                (fun tailLabel : Equation580TailLabel s n ↦
                  Boltzmann.position
                    (zTail (equation580TailLabelEquivFin s n tailLabel)))
                epsilon * productDensity (fun w ↦ f₀ w) zTail ∂volume)))

/-- The fixed-output absolute coverage series keeps the selected close-edge
product and drops only the allowed-edge zero-one factors. -/
theorem
    grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries_le_selected_mul_ambient
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : OneParticleProbabilityDensity d)
    (E : Finset Edge) (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : PaperConfiguration d s → Edge → Prop) :
    grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries
        H1 z epsilon f₀ E specification F event ≤
      ENNReal.ofReal
          (∏ edge ∈ specification.selected F.1,
            penroseEventIndicator (event z edge)) *
        grandCanonicalWeightedEquation579PaperExternalCoverageSeries
          H1 z epsilon f₀ := by
  have hfactor :
      ENNReal.ofReal
          |equation579FixedPenroseMultiplier H1.1.card E
            specification F (event z)| ≤
        ENNReal.ofReal
          (∏ edge ∈ specification.selected F.1,
            penroseEventIndicator (event z edge)) :=
    ENNReal.ofReal_le_ofReal
      (abs_equation579FixedPenroseMultiplier_le_selected
        H1.1.card E specification F (event z))
  unfold grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries
  unfold grandCanonicalWeightedEquation579PaperExternalCoverageSeries
  calc
    equation579PaperExternalIndicator H1 z epsilon *
          (ENNReal.ofReal
              |equation579FixedPenroseMultiplier H1.1.card E
                specification F (event z)| *
            ((grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
              ∑' n : ℕ, inverseFactorial n *
                (boltzmannGradActivity d epsilon ^ n *
                  ∫⁻ zTail : Boltzmann.Configuration d n in
                      Boltzmann.nonoverlapSet d n epsilon,
                    retainedTailCoverageIndicator
                      (fun retainedLabel : Equation580RetainedLabel H1 ↦
                        Boltzmann.position
                          (restrictPaperConfiguration H1 z retainedLabel))
                      (fun tailLabel : Equation580TailLabel s n ↦
                        Boltzmann.position
                          (zTail
                            (equation580TailLabelEquivFin s n tailLabel)))
                      epsilon * productDensity (fun w ↦ f₀ w) zTail
                        ∂volume))) ≤
        equation579PaperExternalIndicator H1 z epsilon *
          (ENNReal.ofReal
              (∏ edge ∈ specification.selected F.1,
                penroseEventIndicator (event z edge)) *
            ((grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
              ∑' n : ℕ, inverseFactorial n *
                (boltzmannGradActivity d epsilon ^ n *
                  ∫⁻ zTail : Boltzmann.Configuration d n in
                      Boltzmann.nonoverlapSet d n epsilon,
                    retainedTailCoverageIndicator
                      (fun retainedLabel : Equation580RetainedLabel H1 ↦
                        Boltzmann.position
                          (restrictPaperConfiguration H1 z retainedLabel))
                      (fun tailLabel : Equation580TailLabel s n ↦
                        Boltzmann.position
                          (zTail
                            (equation580TailLabelEquivFin s n tailLabel)))
                      epsilon * productDensity (fun w ↦ f₀ w) zTail
                        ∂volume))) := by
      gcongr
    _ = ENNReal.ofReal
          (∏ edge ∈ specification.selected F.1,
            penroseEventIndicator (event z edge)) *
        (equation579PaperExternalIndicator H1 z epsilon *
          ((grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
            ∑' n : ℕ, inverseFactorial n *
              (boltzmannGradActivity d epsilon ^ n *
                ∫⁻ zTail : Boltzmann.Configuration d n in
                    Boltzmann.nonoverlapSet d n epsilon,
                  retainedTailCoverageIndicator
                    (fun retainedLabel : Equation580RetainedLabel H1 ↦
                      Boltzmann.position
                        (restrictPaperConfiguration H1 z retainedLabel))
                    (fun tailLabel : Equation580TailLabel s n ↦
                      Boltzmann.position
                        (zTail (equation580TailLabelEquivFin s n tailLabel)))
                    epsilon * productDensity (fun w ↦ f₀ w) zTail
                      ∂volume))) := by
      ac_rfl

/-- Coarser fixed-output bound obtained by dropping the selected close-edge
product as well as the allowed-edge factors. -/
theorem
    grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries_le_ambient
    {Edge Forest : Type*} [DecidableEq Edge] [DecidableEq Forest]
    {d s : ℕ} (H1 : PaperLabelSubset s) (z : PaperConfiguration d s)
    (epsilon : ℝ) (f₀ : OneParticleProbabilityDensity d)
    (E : Finset Edge) (specification : PenroseMapSpecification E Forest)
    (F : {output : Forest // output ∈ specification.range E})
    (event : PaperConfiguration d s → Edge → Prop) :
    grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries
        H1 z epsilon f₀ E specification F event ≤
      grandCanonicalWeightedEquation579PaperExternalCoverageSeries
        H1 z epsilon f₀ := by
  unfold grandCanonicalWeightedEquation579FixedPenroseAbsoluteCoverageSeries
  unfold grandCanonicalWeightedEquation579PaperExternalCoverageSeries
  have hfactor :
      ENNReal.ofReal
          |equation579FixedPenroseMultiplier H1.1.card E
            specification F (event z)| ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (abs_equation579FixedPenroseMultiplier_le_one
        H1.1.card E specification F (event z))
  let core : ℝ≥0∞ :=
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
      ∑' n : ℕ, inverseFactorial n *
        (boltzmannGradActivity d epsilon ^ n *
          ∫⁻ zTail : Boltzmann.Configuration d n in
              Boltzmann.nonoverlapSet d n epsilon,
            retainedTailCoverageIndicator
              (fun retainedLabel : Equation580RetainedLabel H1 ↦
                Boltzmann.position
                  (restrictPaperConfiguration H1 z retainedLabel))
              (fun tailLabel : Equation580TailLabel s n ↦
                Boltzmann.position
                  (zTail (equation580TailLabelEquivFin s n tailLabel)))
              epsilon * productDensity (fun w ↦ f₀ w) zTail ∂volume)
  change equation579PaperExternalIndicator H1 z epsilon *
      (ENNReal.ofReal
        |equation579FixedPenroseMultiplier H1.1.card E
          specification F (event z)| * core) ≤
    equation579PaperExternalIndicator H1 z epsilon * core
  calc
    equation579PaperExternalIndicator H1 z epsilon *
          (ENNReal.ofReal
              |equation579FixedPenroseMultiplier H1.1.card E
                specification F (event z)| * core) ≤
        equation579PaperExternalIndicator H1 z epsilon * (1 * core) := by
      gcongr
    _ = equation579PaperExternalIndicator H1 z epsilon * core := by
      rw [one_mul]

end

end Boltzmann.Estimates
