module

public import Boltzmann.Estimates.ExcludedOverlap
public import Boltzmann.Statistical.GrandCanonical

/-!
# Factoring a close-pair integral into its two-particle part

The excluded-overlap estimate reduces, by a union bound, to a uniform bound on
the integral of `f^{otimes[s]}` over the set where two fixed particles are
within `eps`.  The integrand there depends on the two distinguished coordinates
only through the constraint, so the integral factors: the `s-2` free
coordinates each contribute the full mass of `f`, and what is left is a genuine
two-particle integral.

This file performs that factorization.  Its point is to replace a hypothesis
about `s` particles by one about two, which is what the source's proof actually
uses and what carries the `eps^d`.

The argument is bookkeeping and is proved in full: the coordinates are split
along the predicate "is one of the two distinguished labels" by the
product-measure equivalence, the product of `f` over all labels splits the same
way, and the constraint depends only on the first block.  Nothing about the
geometry of the constraint is used, so the factorization is stated for an
arbitrary constraint on the two distinguished coordinates and specialized to
the close-pair set afterwards.

The remaining two-particle integral is *not* estimated here.  Bounding it by
`C eps^d` needs the volume of a ball of radius `eps` together with a bound on
the spatial density, which is what the standing bound (1.29) supplies; that is
the analytic content and it stays a visible hypothesis.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-! ## The product integral at an arbitrary finite index -/

/-- The product of a measurable function over any finite index set is
measurable. -/
theorem measurable_pi_prod {ι : Type*} [Fintype ι]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun z : ι → Boltzmann.PhasePoint d ↦ ∏ i, f (z i) :=
  Finset.measurable_prod _ fun i _ ↦ hf.comp (measurable_pi_apply i)

/-- The product-integral identity at an arbitrary finite index set.

The library already has this for the initial segments `Fin N`; the
factorization below needs it at a subtype of labels, which is not an initial
segment, so it is transported along the cardinality equivalence. -/
theorem lintegral_pi_prod {ι : Type*} [Fintype ι]
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : ι → Boltzmann.PhasePoint d, ∏ i, f (z i) ∂volume) =
      (∫⁻ w : Boltzmann.PhasePoint d, f w ∂volume) ^ Fintype.card ι := by
  classical
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
  have hmp :
      MeasurePreserving
        (MeasurableEquiv.arrowCongr' e
          (MeasurableEquiv.refl (Boltzmann.PhasePoint d)))
        (volume : Measure (Fin (Fintype.card ι) → Boltzmann.PhasePoint d))
        (volume : Measure (ι → Boltzmann.PhasePoint d)) :=
    volume_preserving_arrowCongr' e (MeasurableEquiv.refl _)
      (MeasurePreserving.id _)
  rw [← hmp.lintegral_comp (measurable_pi_prod (ι := ι) hf)]
  have hpoint : ∀ z : Fin (Fintype.card ι) → Boltzmann.PhasePoint d,
      (∏ i : ι, f ((MeasurableEquiv.arrowCongr' e
          (MeasurableEquiv.refl (Boltzmann.PhasePoint d))) z i)) =
        ∏ k : Fin (Fintype.card ι), f (z k) := by
    intro z
    have happ : ∀ i : ι,
        (MeasurableEquiv.arrowCongr' e
            (MeasurableEquiv.refl (Boltzmann.PhasePoint d))) z i = z (e.symm i) :=
      fun _ ↦ rfl
    simp only [happ]
    exact Equiv.prod_comp e.symm fun k ↦ f (z k)
  simp only [hpoint]
  exact Statistical.lintegral_productDensity hf

/-! ## Splitting off two distinguished labels -/

/-- The predicate selecting the two distinguished labels. -/
def IsDistinguished {s : ℕ} (i j : Fin s) (k : Fin s) : Prop := k = i ∨ k = j

instance {s : ℕ} (i j : Fin s) : DecidablePred (IsDistinguished i j) := by
  unfold IsDistinguished
  infer_instance

/-- The two distinguished labels, as elements of their own subtype. -/
def firstDistinguished {s : ℕ} (i j : Fin s) : Subtype (IsDistinguished i j) :=
  ⟨i, Or.inl rfl⟩

/-- The second distinguished label. -/
def secondDistinguished {s : ℕ} (i j : Fin s) :
    Subtype (IsDistinguished i j) :=
  ⟨j, Or.inr rfl⟩

/-- Exactly two labels are distinguished when the two are distinct. -/
theorem card_isDistinguished {s : ℕ} {i j : Fin s} (hij : i ≠ j) :
    Fintype.card (Subtype (IsDistinguished i j)) = 2 := by
  classical
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (IsDistinguished i j)) = ({i, j} : Finset (Fin s)) := by
    ext k
    simp [IsDistinguished]
  rw [this, Finset.card_pair hij]

/-- The free labels number `s - 2`. -/
theorem card_not_isDistinguished {s : ℕ} {i j : Fin s} (hij : i ≠ j) :
    Fintype.card {k : Fin s // ¬ IsDistinguished i j k} = s - 2 := by
  classical
  rw [Fintype.card_subtype_compl, card_isDistinguished hij, Fintype.card_fin]

/-- **The factorization.**

An integral of `f^{otimes[s]}` over a constraint involving only the two
distinguished coordinates splits into the constrained two-particle integral and
`s-2` free copies of the mass of `f`.

The constraint is arbitrary: nothing in the argument uses that it is a distance
condition. -/
theorem lintegral_constraint_prod_eq {s : ℕ}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    {i j : Fin s} (hij : i ≠ j)
    {A : Set (Subtype (IsDistinguished i j) → Boltzmann.PhasePoint d)}
    (hA : MeasurableSet A) :
    (∫⁻ z : Boltzmann.Configuration d s in
        {z | (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈ A},
        ∏ k, f (z k) ∂volume) =
      (∫⁻ y : Subtype (IsDistinguished i j) → Boltzmann.PhasePoint d in A,
          ∏ k, f (y k) ∂volume) *
        (∫⁻ w : Boltzmann.PhasePoint d, f w ∂volume) ^ (s - 2) := by
  haveI : SigmaFinite (volume : Measure
      ({k : Fin s // ¬ IsDistinguished i j k} → Boltzmann.PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hmp := volume_preserving_piEquivPiSubtypeProd
    (fun _ : Fin s ↦ Boltzmann.PhasePoint d) (IsDistinguished i j)
  have hG₁ : Measurable
      (A.indicator fun u : Subtype (IsDistinguished i j) →
        Boltzmann.PhasePoint d ↦ ∏ k, f (u k)) :=
    (measurable_pi_prod hf).indicator hA
  have hG₂ : Measurable fun w : {k : Fin s // ¬ IsDistinguished i j k} →
      Boltzmann.PhasePoint d ↦ ∏ k, f (w k) :=
    measurable_pi_prod hf
  have hGmeas : Measurable fun y :
      ((Subtype (IsDistinguished i j) → Boltzmann.PhasePoint d) ×
        ({k : Fin s // ¬ IsDistinguished i j k} → Boltzmann.PhasePoint d)) ↦
      A.indicator (fun u ↦ ∏ k, f (u k)) y.1 * ∏ k, f (y.2 k) :=
    (hG₁.comp measurable_fst).mul (hG₂.comp measurable_snd)
  have hmeasfun : Measurable fun (z : Boltzmann.Configuration d s)
      (k : Subtype (IsDistinguished i j)) ↦ z k.1 :=
    measurable_pi_lambda _ fun k ↦ measurable_pi_apply (k : Fin s)
  have hset : MeasurableSet
      {z : Boltzmann.Configuration d s |
        (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈ A} :=
    hmeasfun hA
  have hpoint : ∀ z : Boltzmann.Configuration d s,
      {z : Boltzmann.Configuration d s |
          (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈ A}.indicator
          (fun z ↦ ∏ k, f (z k)) z =
        A.indicator (fun u ↦ ∏ k, f (u k))
            (fun k : Subtype (IsDistinguished i j) ↦ z k.1) *
          ∏ k : {k : Fin s // ¬ IsDistinguished i j k}, f (z k.1) := by
    intro z
    by_cases hz : (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈ A
    · have houter : z ∈ {z : Boltzmann.Configuration d s |
          (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈ A} := hz
      rw [Set.indicator_of_mem houter, Set.indicator_of_mem hz]
      exact (Fintype.prod_subtype_mul_prod_subtype (IsDistinguished i j)
        fun k ↦ f (z k)).symm
    · have houter : z ∉ {z : Boltzmann.Configuration d s |
          (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈ A} := hz
      rw [Set.indicator_of_notMem houter, Set.indicator_of_notMem hz, zero_mul]
  calc (∫⁻ z : Boltzmann.Configuration d s in
        {z | (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈ A},
        ∏ k, f (z k) ∂volume)
      = ∫⁻ z : Boltzmann.Configuration d s,
          {z : Boltzmann.Configuration d s |
            (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈ A}.indicator
            (fun z ↦ ∏ k, f (z k)) z ∂volume := (lintegral_indicator hset _).symm
    _ = ∫⁻ z : Boltzmann.Configuration d s,
          A.indicator (fun u ↦ ∏ k, f (u k))
              (fun k : Subtype (IsDistinguished i j) ↦ z k.1) *
            ∏ k : {k : Fin s // ¬ IsDistinguished i j k}, f (z k.1) ∂volume :=
        lintegral_congr hpoint
    _ = _ := hmp.lintegral_comp hGmeas
    _ = _ := by
        rw [Measure.volume_eq_prod,
          lintegral_prod_mul hG₁.aemeasurable hG₂.aemeasurable,
          lintegral_indicator hA, lintegral_pi_prod hf,
          card_not_isDistinguished hij]

/-! ## Specialization to the close-pair set -/

/-- The close-pair constraint, read on the two distinguished coordinates. -/
def closePairConstraint (d : ℕ) {s : ℕ} (ε : ℝ) (i j : Fin s) :
    Set (Subtype (IsDistinguished i j) → Boltzmann.PhasePoint d) :=
  {y | dist (Boltzmann.position (y (firstDistinguished i j)))
      (Boltzmann.position (y (secondDistinguished i j))) < ε}

theorem measurableSet_closePairConstraint (d : ℕ) {s : ℕ} (ε : ℝ)
    (i j : Fin s) : MeasurableSet (closePairConstraint d ε i j) := by
  unfold closePairConstraint Boltzmann.position
  measurability

/-- The close-pair set is the preimage of the close-pair constraint. -/
theorem closePairSet_eq_preimage (d s : ℕ) (ε : ℝ) (i j : Fin s) :
    closePairSet d s ε i j =
      {z : Boltzmann.Configuration d s |
        (fun k : Subtype (IsDistinguished i j) ↦ z k.1) ∈
          closePairConstraint d ε i j} := by
  rfl

/-- **The close-pair integral factors.**

The `s`-particle integral over the close-pair set equals the two-particle
constrained integral times `s-2` free copies of the mass of `f`. -/
theorem lintegral_closePairSet_prod_eq {s : ℕ}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    {ε : ℝ} {i j : Fin s} (hij : i ≠ j) :
    (∫⁻ z in closePairSet d s ε i j, ∏ k, f (z k) ∂volume) =
      (∫⁻ y in closePairConstraint d ε i j, ∏ k, f (y k) ∂volume) *
        (∫⁻ w : Boltzmann.PhasePoint d, f w ∂volume) ^ (s - 2) := by
  rw [closePairSet_eq_preimage]
  exact lintegral_constraint_prod_eq hf hij (measurableSet_closePairConstraint d ε i j)

/-- **The close-pair hypothesis reduces to a two-particle one.**

If the constrained two-particle integral is bounded by `bound` for every pair of
distinct labels, and `f` is a probability density, then the `s`-particle
close-pair hypothesis of the excluded-overlap estimate holds with the same
bound.

The mass hypothesis is the source's own: `f` is a Boltzmann solution with unit
mass, which is why the `s-2` free coordinates cost nothing. -/
theorem closePairBound_of_pairConstraint {s : ℕ}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f) {ε : ℝ}
    (hmass : (∫⁻ w : Boltzmann.PhasePoint d, f w ∂volume) = 1)
    {bound : ℝ≥0∞}
    (hpair : ∀ i j : Fin s, i ≠ j →
      (∫⁻ y in closePairConstraint d ε i j, ∏ k, f (y k) ∂volume) ≤ bound) :
    ClosePairBound d s ε (Statistical.productDensity f) bound := by
  intro i j hij
  have := lintegral_closePairSet_prod_eq (d := d) (s := s) hf (ε := ε) hij
  simp only [Statistical.productDensity]
  rw [this, hmass, one_pow, mul_one]
  exact hpair i j hij

/-! ## The general split -/

/-- **Splitting a product integral along a predicate on labels.**

If the integrand is a function of the coordinates satisfying `p` times a product
of one-particle factors over the coordinates that do not, the integral is the
product of the two.

This is the general form of the factorization above.  Equation (3.15) has
exactly this shape: the cumulant `E_H` depends on the coordinates in `H` and the
tensor factor is a product over the complement, so the sum in (6.6) splits term
by term.  Connecting it to (3.15) still needs the label index of the cumulant to
be reconciled with the subtype used here; that is not done. -/
theorem lintegral_split_prod_mul {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] {F : (Subtype p → Boltzmann.PhasePoint d) → ℝ≥0∞}
    (hF : Measurable F) {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z : ι → Boltzmann.PhasePoint d,
        F (fun k : Subtype p ↦ z k.1) *
          ∏ k : {k : ι // ¬ p k}, f (z k.1) ∂volume) =
      (∫⁻ y : Subtype p → Boltzmann.PhasePoint d, F y ∂volume) *
        (∫⁻ w : Boltzmann.PhasePoint d, f w ∂volume) ^
          Fintype.card {k : ι // ¬ p k} := by
  haveI : SigmaFinite (volume : Measure
      ({k : ι // ¬ p k} → Boltzmann.PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hmp := volume_preserving_piEquivPiSubtypeProd
    (fun _ : ι ↦ Boltzmann.PhasePoint d) p
  have hG₂ : Measurable fun w : {k : ι // ¬ p k} →
      Boltzmann.PhasePoint d ↦ ∏ k, f (w k) :=
    measurable_pi_prod hf
  have hGmeas : Measurable fun y :
      ((Subtype p → Boltzmann.PhasePoint d) ×
        ({k : ι // ¬ p k} → Boltzmann.PhasePoint d)) ↦
      F y.1 * ∏ k, f (y.2 k) :=
    (hF.comp measurable_fst).mul (hG₂.comp measurable_snd)
  calc (∫⁻ z : ι → Boltzmann.PhasePoint d,
        F (fun k : Subtype p ↦ z k.1) *
          ∏ k : {k : ι // ¬ p k}, f (z k.1) ∂volume)
      = _ := hmp.lintegral_comp hGmeas
    _ = _ := by
        rw [Measure.volume_eq_prod,
          lintegral_prod_mul hF.aemeasurable hG₂.aemeasurable,
          lintegral_pi_prod hf]

end

end Boltzmann.Estimates
