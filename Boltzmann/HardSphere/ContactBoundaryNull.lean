module

public import Boltzmann.HardSphere.ExtendedDynamicsAEOriginalAgreement
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The contact boundary of `D_N` is a null set

Locked source: arXiv:2408.07818v3, Definition 1.1, printed page 3;
Proposition 4.5(2), printed page 35; Appendix A, printed pages 186-188.

The paper's domain `D_N` is the non-strict non-overlap set `|x_i - x_j| ≥ ε`,
while Appendix A argues from strict separation `|x_i - x_j| > ε`.  The
difference is the contact boundary, on which some pair is at distance
exactly `ε`.  For each pair that is the preimage of a sphere under one
position coordinate, hence a Lebesgue null set; the boundary is the finite
union over pairs.  Consequently almost every point of `D_N` is strictly
separated, and the flow-map half of Proposition 4.5(2) holds almost
everywhere on the paper's domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open MeasureTheory Measure
open scoped NNReal Classical

noncomputable section

variable {d N : ℕ}

/-- The configurations at which the pair `(i, j)` is exactly at contact. -/
def contactPairSet (epsilon : ℝ) (i j : Fin N) : Set (Boltzmann.Configuration d N) :=
  {z | i ≠ j ∧ dist (Boltzmann.position (z i)) (Boltzmann.position (z j)) = epsilon}

/-- The contact boundary: some pair exactly at contact. -/
def contactBoundary (epsilon : ℝ) : Set (Boltzmann.Configuration d N) :=
  {z | ∃ i j : Fin N, i ≠ j ∧ dist (Boltzmann.position (z i)) (Boltzmann.position (z j)) = epsilon}

theorem contactBoundary_eq_iUnion (epsilon : ℝ) :
    contactBoundary (d := d) (N := N) epsilon = ⋃ i, ⋃ j, contactPairSet epsilon i j := by
  ext z
  simp only [contactBoundary, contactPairSet, Set.mem_setOf_eq, Set.mem_iUnion]

/-- One position coordinate among the others. -/
private def coordinateSplit (i : Fin N) :
    (Fin N → Boltzmann.Position d) ≃ᵐ
      ({k : Fin N // k ≠ i} → Boltzmann.Position d) ×
        ({k : Fin N // ¬ k ≠ i} → Boltzmann.Position d) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Boltzmann.Position d) (fun k => k ≠ i)

private instance uniqueEqIndex (i : Fin N) : Unique {k : Fin N // ¬ k ≠ i} where
  default := ⟨i, not_not.mpr rfl⟩
  uniq k := Subtype.ext (not_not.mp k.2)

/-- The position-space contact set of the pair `(i, j)`. -/
private def positionContactSet (epsilon : ℝ) (i j : Fin N) :
    Set (Fin N → Boltzmann.Position d) :=
  {x | dist (x i) (x j) = epsilon}

private theorem measurableSet_positionContactSet (epsilon : ℝ) (i j : Fin N) :
    MeasurableSet (positionContactSet (d := d) epsilon i j) :=
  (isClosed_eq (by fun_prop) continuous_const).measurableSet

/-- For a fixed value of the other coordinates, the contact condition on the
`i`-th position is a sphere, hence null. -/
private theorem volume_section_eq_zero {epsilon : ℝ} (hε : epsilon ≠ 0) (i : Fin N)
    (c : Boltzmann.Position d) :
    (volume : Measure ({k : Fin N // ¬ k ≠ i} → Boltzmann.Position d))
      {a | dist (a default) c = epsilon} = 0 := by
  have hpre : {a : {k : Fin N // ¬ k ≠ i} → Boltzmann.Position d | dist (a default) c = epsilon} =
      MeasurableEquiv.piUnique (fun _ : {k : Fin N // ¬ k ≠ i} => Boltzmann.Position d) ⁻¹'
        Metric.sphere c epsilon := by
    ext a
    show dist (a default) c = epsilon ↔
      MeasurableEquiv.piUnique (fun _ : {k : Fin N // ¬ k ≠ i} => Boltzmann.Position d) a ∈
        Metric.sphere c epsilon
    rw [Metric.mem_sphere]
    rfl
  rw [hpre, (volume_preserving_piUnique
      (fun _ : {k : Fin N // ¬ k ≠ i} => Boltzmann.Position d)).measure_preimage
      Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
  exact addHaar_sphere_of_ne_zero volume c hε

private theorem volume_positionContactSet_eq_zero {epsilon : ℝ} (hε : epsilon ≠ 0)
    {i j : Fin N} (hij : i ≠ j) :
    (volume : Measure (Fin N → Boltzmann.Position d)) (positionContactSet epsilon i j) = 0 := by
  let B : Set (({k : Fin N // k ≠ i} → Boltzmann.Position d) ×
      ({k : Fin N // ¬ k ≠ i} → Boltzmann.Position d)) :=
    {p | dist (p.2 default) (p.1 ⟨j, hij.symm⟩) = epsilon}
  have hB : MeasurableSet B :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hpre : positionContactSet (d := d) epsilon i j = coordinateSplit i ⁻¹' B := by
    ext x
    rfl
  have hsplit : MeasurePreserving (coordinateSplit (d := d) i)
      (volume : Measure (Fin N → Boltzmann.Position d))
      ((volume : Measure ({k : Fin N // k ≠ i} → Boltzmann.Position d)).prod
        (volume : Measure ({k : Fin N // ¬ k ≠ i} → Boltzmann.Position d))) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (α := fun _ : Fin N => Boltzmann.Position d)
      (fun _ => (volume : Measure (Boltzmann.Position d))) (fun k => k ≠ i) using 1 <;> rfl
  rw [hpre, hsplit.measure_preimage hB.nullMeasurableSet, measure_prod_null hB]
  refine Filter.Eventually.of_forall fun b => ?_
  show (volume : Measure ({k : Fin N // ¬ k ≠ i} → Boltzmann.Position d))
    (Prod.mk b ⁻¹' B) = 0
  exact volume_section_eq_zero hε i (b ⟨j, hij.symm⟩)

/-- **Each pair's contact set is null.** -/
theorem volume_contactPairSet_eq_zero {epsilon : ℝ} (hε : epsilon ≠ 0) (i j : Fin N) :
    (volume : Measure (Boltzmann.Configuration d N)) (contactPairSet epsilon i j) = 0 := by
  by_cases hij : i = j
  · have : contactPairSet (d := d) epsilon i j = ∅ := by
      ext z
      simp [contactPairSet, hij]
    rw [this, measure_empty]
  · let e := MeasurableEquiv.arrowProdEquivProdArrow (Boltzmann.Position d)
      (Boltzmann.Velocity d) (Fin N)
    have hpre : contactPairSet (d := d) epsilon i j =
        e ⁻¹' (positionContactSet epsilon i j ×ˢ Set.univ) := by
      ext z
      simp only [contactPairSet, positionContactSet, Set.mem_setOf_eq, Set.mem_preimage,
        Set.mem_prod, Set.mem_univ, and_true]
      exact ⟨fun h => h.2, fun h => ⟨hij, h⟩⟩
    have hmp := volume_measurePreserving_arrowProdEquivProdArrow (Boltzmann.Position d)
      (Boltzmann.Velocity d) (Fin N)
    rw [hpre, hmp.measure_preimage
      ((measurableSet_positionContactSet epsilon i j).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, prod_prod, volume_positionContactSet_eq_zero hε hij, zero_mul]

/-- **The contact boundary is null.** -/
theorem volume_contactBoundary_eq_zero {epsilon : ℝ} (hε : epsilon ≠ 0) :
    (volume : Measure (Boltzmann.Configuration d N)) (contactBoundary epsilon) = 0 := by
  rw [contactBoundary_eq_iUnion]
  exact measure_iUnion_null fun i => measure_iUnion_null fun j =>
    volume_contactPairSet_eq_zero hε i j

/-- A non-overlapping configuration off the contact boundary is strictly
separated. -/
theorem strictNonoverlap_of_nonoverlap_of_notMem {epsilon : ℝ}
    {z : Boltzmann.Configuration d N} (h : Boltzmann.Nonoverlap epsilon z)
    (hz : z ∉ contactBoundary epsilon) : StrictNonoverlap epsilon z := by
  intro i j hij
  rcases lt_or_eq_of_le (h i j hij) with hlt | heq
  · exact hlt
  · exact absurd ⟨i, j, hij, heq.symm⟩ hz

/-- **Almost every point of `D_N` is strictly separated.** -/
theorem ae_strictNonoverlap_of_nonoverlap {epsilon : ℝ} (hε : epsilon ≠ 0) :
    ∀ᵐ z : Boltzmann.Configuration d N ∂volume,
      Boltzmann.Nonoverlap epsilon z → StrictNonoverlap epsilon z := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_contactBoundary_eq_zero hε)]
    with z hz h
  exact strictNonoverlap_of_nonoverlap_of_notMem h hz

namespace ExtendedDynamicsAERealization

variable {epsilon bound : ℝ} (realization : ExtendedDynamicsAERealization d N epsilon)
  (original : OriginalHardSphereFlowCertificate d N epsilon bound)

/-- Almost every regular point lies in the agreement domain. -/
theorem ae_mem_agreementDomain (hε : epsilon ≠ 0) :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
      z0 ∈ originalRegularSet d N epsilon original.exceptional →
        z0 ∈ realization.agreementDomain original := by
  filter_upwards [ae_strictNonoverlap_of_nonoverlap (d := d) (N := N) hε,
    measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null] with z0 hstrict hexc hreg
  exact ⟨hreg, hstrict hreg.1, hexc⟩

/-- **The flow-map half of Proposition 4.5(2) on the paper's `D_N`**, almost
everywhere: for almost every regular initial datum the E-flow is the original
flow at every time. -/
theorem ae_flowMap_eq_original (hε : epsilon ≠ 0)
    (finite : realization.FiniteCollisionHistories) :
    ∀ᵐ z0 : Boltzmann.Configuration d N ∂volume,
      ∀ (h : z0 ∈ originalRegularSet d N epsilon original.exceptional) (t : ℝ≥0),
        realization.flowMap t z0 = original.trajectory ⟨z0, h⟩ t := by
  filter_upwards [realization.ae_mem_agreementDomain original hε] with z0 hz0 h t
  exact realization.flowMap_eq_original original finite (hz0 h) t

end ExtendedDynamicsAERealization

end

end Boltzmann.HardSphere
