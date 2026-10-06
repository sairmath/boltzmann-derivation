module

public import Boltzmann.Statistical.SymmetricDensity

/-!
# Null contact boundaries in finite hard-sphere configurations

Definition 1.1 uses the closed non-overlap condition with pair distances at
least `epsilon`.  The contact equality for any fixed pair of labels has zero
configuration volume when `epsilon > 0`.  Consequently the closed domain and
its strict version, and their characteristic functions, agree almost
everywhere.

These results preserve the paper's closed pointwise domain.  They provide
only an almost-everywhere representation bridge and do not select a value for
the overlapping equality branches in equation (5.72), repair the pointwise
identity used near equation (5.76), or prove Proposition 5.18.
-/

@[expose] public section

namespace Boltzmann.Statistical

open MeasureTheory Set
open scoped ENNReal

noncomputable section

set_option autoImplicit false

private theorem positionSphere_volume_zero
    {d : ℕ} (x₀ : Boltzmann.Position d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    volume (Metric.sphere x₀ epsilon) = 0 := by
  exact Measure.addHaar_sphere_of_ne_zero volume x₀ hepsilon.ne'

private theorem phasePointContactFiber_volume_zero
    {d : ℕ} (x₀ : Boltzmann.Position d) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    volume {z : Boltzmann.PhasePoint d |
      dist (Boltzmann.position z) x₀ = epsilon} = 0 := by
  have hset :
      {z : Boltzmann.PhasePoint d |
          dist (Boltzmann.position z) x₀ = epsilon} =
        Metric.sphere x₀ epsilon ×ˢ
          (Set.univ : Set (Boltzmann.Velocity d)) := by
    ext z
    change (dist z.1 x₀ = epsilon) ↔ dist z.1 x₀ = epsilon ∧ True
    simp only [and_true]
  rw [hset, Boltzmann.phasePoint_volume_eq_prod, Measure.prod_prod,
    positionSphere_volume_zero x₀ hepsilon, zero_mul]

private def twoParticleContactSet (d : ℕ) (epsilon : ℝ) :
    Set (Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :=
  {z | dist (Boltzmann.position z.1) (Boltzmann.position z.2) = epsilon}

private theorem measurableSet_twoParticleContactSet
    (d : ℕ) (epsilon : ℝ) :
    MeasurableSet (twoParticleContactSet d epsilon) := by
  unfold twoParticleContactSet Boltzmann.position
  measurability

private theorem twoParticleContactSet_volume_zero
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    volume (twoParticleContactSet d epsilon) = 0 := by
  change (volume.prod volume) (twoParticleContactSet d epsilon) = 0
  rw [Measure.measure_prod_null
    (measurableSet_twoParticleContactSet d epsilon)]
  filter_upwards [] with z₁
  have hfiber := phasePointContactFiber_volume_zero
    (Boltzmann.position z₁) hepsilon
  have hsection :
      Prod.mk z₁ ⁻¹' twoParticleContactSet d epsilon =
        {z₂ : Boltzmann.PhasePoint d |
          dist (Boltzmann.position z₂) (Boltzmann.position z₁) = epsilon} := by
    ext z₂
    simp [twoParticleContactSet, dist_comm]
  rw [hsection]
  exact hfiber

private def IsContactCoordinate {N : ℕ}
    (i j : Fin N) (k : Fin N) : Prop :=
  k = i ∨ k = j

private instance {N : ℕ} (i j : Fin N) :
    DecidablePred (IsContactCoordinate i j) := by
  unfold IsContactCoordinate
  infer_instance

private def firstContactCoordinate {N : ℕ} (i j : Fin N) :
    Subtype (IsContactCoordinate i j) :=
  ⟨i, Or.inl rfl⟩

private def secondContactCoordinate {N : ℕ} (i j : Fin N) :
    Subtype (IsContactCoordinate i j) :=
  ⟨j, Or.inr rfl⟩

private def contactCoordinateEquiv {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Fin 2 ≃ Subtype (IsContactCoordinate i j) where
  toFun := ![firstContactCoordinate i j, secondContactCoordinate i j]
  invFun k := if (k : Fin N) = i then 0 else 1
  left_inv := by
    rw [Function.leftInverse_iff_comp]
    funext n
    fin_cases n
    · simp [firstContactCoordinate]
    · simp [secondContactCoordinate, Ne.symm hij]
  right_inv := by
    intro k
    by_cases hk : (k : Fin N) = i
    · simp only [hk]
      exact Subtype.ext (by simp [firstContactCoordinate, hk])
    · have hkj : (k : Fin N) = j := k.2.resolve_left hk
      simp only [hk]
      exact Subtype.ext (by simp [secondContactCoordinate, hkj])

private def contactPairPhaseEquiv
    {d N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (Subtype (IsContactCoordinate i j) → Boltzmann.PhasePoint d) ≃ᵐ
      (Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :=
  (MeasurableEquiv.arrowCongr' (contactCoordinateEquiv hij)
      (MeasurableEquiv.refl (Boltzmann.PhasePoint d))).symm.trans
    MeasurableEquiv.finTwoArrow

private theorem measurePreserving_contactPairPhaseEquiv
    {d N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    MeasurePreserving (contactPairPhaseEquiv (d := d) hij) volume volume :=
  (volume_preserving_finTwoArrow (Boltzmann.PhasePoint d)).comp
    ((volume_preserving_arrowCongr' (contactCoordinateEquiv hij)
      (MeasurableEquiv.refl (Boltzmann.PhasePoint d))
      (MeasurePreserving.id _)).symm _)

private def pairContactSet
    (d N : ℕ) (epsilon : ℝ) (i j : Fin N) :
    Set (Boltzmann.Configuration d N) :=
  {z | dist (Boltzmann.position (z i))
    (Boltzmann.position (z j)) = epsilon}

private theorem distinguishedContactConstraint_volume_zero
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {i j : Fin N} (hij : i ≠ j) :
    volume
      {y : Subtype (IsContactCoordinate i j) → Boltzmann.PhasePoint d |
        dist
          (Boltzmann.position (y (firstContactCoordinate i j)))
          (Boltzmann.position (y (secondContactCoordinate i j))) = epsilon} =
      0 := by
  let A : Set
      (Subtype (IsContactCoordinate i j) → Boltzmann.PhasePoint d) :=
    {y |
      dist
        (Boltzmann.position (y (firstContactCoordinate i j)))
        (Boltzmann.position (y (secondContactCoordinate i j))) = epsilon}
  have hA : A = contactPairPhaseEquiv (d := d) hij ⁻¹'
      twoParticleContactSet d epsilon := by
    rfl
  rw [show
      {y : Subtype (IsContactCoordinate i j) → Boltzmann.PhasePoint d |
        dist
          (Boltzmann.position (y (firstContactCoordinate i j)))
          (Boltzmann.position (y (secondContactCoordinate i j))) = epsilon} = A
      by rfl,
    hA,
    (measurePreserving_contactPairPhaseEquiv (d := d) hij).measure_preimage
      (measurableSet_twoParticleContactSet d epsilon).nullMeasurableSet,
    twoParticleContactSet_volume_zero hepsilon]

private theorem pairContactSet_volume_zero
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (i j : Fin N) :
    volume (pairContactSet d N epsilon i j) = 0 := by
  by_cases hij : i = j
  · subst j
    have hempty : pairContactSet d N epsilon i i = ∅ := by
      ext z
      constructor
      · intro hz
        have hzero : 0 = epsilon := by
          simpa [pairContactSet] using hz
        exact (hepsilon.ne' hzero.symm).elim
      · intro hz
        simp only [Set.mem_empty_iff_false] at hz
    rw [hempty, measure_empty]
  · let A : Set
        (Subtype (IsContactCoordinate i j) → Boltzmann.PhasePoint d) :=
      {y |
        dist
          (Boltzmann.position (y (firstContactCoordinate i j)))
          (Boltzmann.position (y (secondContactCoordinate i j))) = epsilon}
    let split := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : Fin N ↦ Boltzmann.PhasePoint d)
      (IsContactCoordinate i j)
    have hset : pairContactSet d N epsilon i j =
        split ⁻¹' (A ×ˢ Set.univ) := by
      ext z
      change
        (dist (Boltzmann.position (z i)) (Boltzmann.position (z j)) =
            epsilon) ↔
          (dist (Boltzmann.position (z i)) (Boltzmann.position (z j)) =
            epsilon) ∧ True
      simp only [and_true]
    have hAmeas : MeasurableSet A := by
      unfold A Boltzmann.position
      measurability
    have hAzero : volume A = 0 := by
      exact distinguishedContactConstraint_volume_zero hepsilon hij
    haveI : SigmaFinite
        (volume : Measure
          ({k : Fin N // ¬ IsContactCoordinate i j k} →
            Boltzmann.PhasePoint d)) := by
      rw [volume_pi]
      exact Measure.pi.sigmaFinite _
    have hmp := volume_preserving_piEquivPiSubtypeProd
      (fun _ : Fin N ↦ Boltzmann.PhasePoint d)
      (IsContactCoordinate i j)
    rw [hset,
      hmp.measure_preimage (hAmeas.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, hAzero, zero_mul]

/-- For positive hard-sphere diameter, the equality constraint for any fixed
pair of labels has zero volume in the full labeled configuration space. -/
theorem configurationContactSet_volume_zero
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (i j : Fin N) :
    volume
      {z : Boltzmann.Configuration d N |
        dist (Boltzmann.position (z i))
          (Boltzmann.position (z j)) = epsilon} = 0 := by
  exact pairContactSet_volume_zero hepsilon i j

/-- The closed non-overlap domain of Definition 1.1 and its strict interior
agree almost everywhere for positive diameter.  The closed domain remains the
pointwise paper definition. -/
theorem nonoverlapSet_ae_eq_strict
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Boltzmann.nonoverlapSet d N epsilon =ᵐ[volume]
      {z : Boltzmann.Configuration d N |
        ∀ i j, i ≠ j →
          epsilon < dist (Boltzmann.position (z i))
            (Boltzmann.position (z j))} := by
  have hall : ∀ᵐ z : Boltzmann.Configuration d N ∂volume,
      ∀ i j : Fin N, z ∉ pairContactSet d N epsilon i j := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact measure_eq_zero_iff_ae_notMem.mp
      (pairContactSet_volume_zero hepsilon i j)
  filter_upwards [hall] with z hz
  apply propext
  constructor
  · intro hclosed i j hij
    have hle := hclosed i j hij
    have hne :
        dist (Boltzmann.position (z i))
          (Boltzmann.position (z j)) ≠ epsilon := by
      simpa [pairContactSet] using hz i j
    exact lt_of_le_of_ne hle hne.symm
  · intro hstrict i j hij
    exact (hstrict i j hij).le

/-- The existing closed-domain `nonoverlapIndicator` agrees almost everywhere
with the strict-domain characteristic function.  No pointwise convention is
changed. -/
theorem nonoverlapIndicator_ae_eq_strict
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    nonoverlapIndicator d N epsilon =ᵐ[volume]
      (fun z : Boltzmann.Configuration d N ↦
        if (∀ i j, i ≠ j →
            epsilon < dist (Boltzmann.position (z i))
              (Boltzmann.position (z j)))
        then (1 : ℝ≥0∞) else 0) := by
  classical
  have hsets := nonoverlapSet_ae_eq_strict
    (d := d) (N := N) hepsilon
  filter_upwards [hsets] with z hz
  change (if Boltzmann.Nonoverlap epsilon z then 1 else 0) =
    if (∀ i j, i ≠ j →
      epsilon < dist (Boltzmann.position (z i))
        (Boltzmann.position (z j))) then 1 else 0
  have hiff : Boltzmann.Nonoverlap epsilon z ↔
      ∀ i j, i ≠ j →
        epsilon < dist (Boltzmann.position (z i))
          (Boltzmann.position (z j)) := by
    exact iff_of_eq hz
  simp only [hiff]

end

end Boltzmann.Statistical
