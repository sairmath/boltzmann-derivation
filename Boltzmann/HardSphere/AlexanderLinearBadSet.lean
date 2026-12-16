module

public import Boltzmann.HardSphere.AlexanderExceptionalSet
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Simultaneous contacts of actual linear particle trajectories

This module develops the first-event bad-set geometry used in
`latex/Alexander.tex`.  Real contact times are not replaced by rational
times.  For a pair initially away from contact, the contact times are roots
of a nonzero quadratic and hence finite.  Fixing all particles except one
then reduces a simultaneous-contact section to a finite union of contact
spheres.  The existential real-time set is measurable because it is a
countable union of projections with a compact time coordinate.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory Set Polynomial
open scoped InnerProductSpace

noncomputable section

set_option autoImplicit false
set_option warningAsError true

private instance configurationVolume_sigmaFinite (d n : ℕ) :
    SigmaFinite (volume : Measure (Boltzmann.Configuration d n)) := by
  rw [Boltzmann.configuration_volume_eq_pi]
  exact Measure.pi.sigmaFinite _

/-- Actual contact of two independently free-moving phase points at a real
time.  No collision law or sign restriction is built into this predicate. -/
def LinearContactAt {d : ℕ} (epsilon : ℝ) (first second : Boltzmann.PhasePoint d)
    (t : ℝ) : Prop :=
  dist (Boltzmann.Kinetic.freeTransport t first).1
    (Boltzmann.Kinetic.freeTransport t second).1 = epsilon

private def affineContactPolynomial {d : ℕ} (epsilon : ℝ)
    (r u : Boltzmann.Position d) : Polynomial ℝ :=
  C (‖u‖ ^ 2) * X ^ 2 + C (2 * inner ℝ r u) * X + C (‖r‖ ^ 2 - epsilon ^ 2)

private theorem affineContactPolynomial_eval {d : ℕ} (epsilon t : ℝ)
    (r u : Boltzmann.Position d) :
    (affineContactPolynomial epsilon r u).eval t = ‖r + t • u‖ ^ 2 - epsilon ^ 2 := by
  simp only [affineContactPolynomial, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- An affine relative trajectory initially away from the contact sphere
can meet that sphere at only finitely many real times.  This includes zero
relative velocity: then the nonzero constant polynomial has no roots. -/
theorem finite_affineContactTimes_of_not_initialContact
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (r u : Boltzmann.Position d) (initial : ‖r‖ ≠ epsilon) :
    {t : ℝ | ‖r + t • u‖ = epsilon}.Finite := by
  have constant_ne : ‖r‖ ^ 2 - epsilon ^ 2 ≠ 0 := by
    intro h
    exact initial ((sq_eq_sq₀ (norm_nonneg r) hepsilon.le).mp (sub_eq_zero.mp h))
  have polynomial_ne : affineContactPolynomial epsilon r u ≠ 0 := by
    intro h
    have hc : (affineContactPolynomial epsilon r u).eval 0 = 0 := by rw [h]; simp
    rw [affineContactPolynomial_eval, zero_smul, add_zero] at hc
    exact constant_ne hc
  apply (Polynomial.finite_setOfPred_isRoot polynomial_ne).subset
  intro t ht
  change (affineContactPolynomial epsilon r u).eval t = 0
  rw [affineContactPolynomial_eval, ht, sub_self]

/-- The preceding finite-root result for actual free transport of two
particles, with their positions and velocities kept in phase space. -/
theorem finite_linearContactTimes_of_not_initialContact
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (first second : Boltzmann.PhasePoint d)
    (initial : dist first.1 second.1 ≠ epsilon) :
    {t : ℝ | LinearContactAt epsilon first second t}.Finite := by
  have hrelative (t : ℝ) :
      (first.1 + t • first.2) - (second.1 + t • second.2) =
        (first.1 - second.1) + t • (first.2 - second.2) := by module
  simpa only [LinearContactAt, Boltzmann.Kinetic.freeTransport, dist_eq_norm, hrelative] using
    finite_affineContactTimes_of_not_initialContact hepsilon
      (first.1 - second.1) (first.2 - second.2) (by simpa only [dist_eq_norm] using initial)

/-- At a fixed time, the phase points contacting a prescribed free-moving
particle form a null set in one-particle phase volume. -/
theorem volume_linearContact_phaseFiber
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (second : Boltzmann.PhasePoint d) (t : ℝ) :
    volume {first : Boltzmann.PhasePoint d | LinearContactAt epsilon first second t} = 0 := by
  let target := (Boltzmann.Kinetic.freeTransport t second).1
  have sphere_null : volume (Metric.sphere target epsilon) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume target hepsilon.ne'
  have boundary_null : volume (Metric.sphere target epsilon ×ˢ
      (Set.univ : Set (Boltzmann.Velocity d))) = 0 := by
    rw [Boltzmann.phasePoint_volume_eq_prod, Measure.prod_prod, sphere_null, zero_mul]
  have hset : {first : Boltzmann.PhasePoint d | LinearContactAt epsilon first second t} =
      (Boltzmann.Kinetic.freeTransport t) ⁻¹'
        (Metric.sphere target epsilon ×ˢ (Set.univ : Set (Boltzmann.Velocity d))) := by
    ext first
    simp only [LinearContactAt, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod,
      Metric.mem_sphere, Set.mem_univ, and_true, target]
  rw [hset]
  exact (Boltzmann.Kinetic.measurePreserving_freeTransport t).quasiMeasurePreserving.preimage_null
    boundary_null

/-- A distinguished particle contacts a target at the same real time that
two reference particles contact.  The other initial data are carried by Y. -/
def simultaneousLinearContactSet {d : ℕ} {Y : Type*} (epsilon : ℝ)
    (target left right : Y → Boltzmann.PhasePoint d) : Set (Y × Boltzmann.PhasePoint d) :=
  {p | ∃ t : ℝ, LinearContactAt epsilon p.2 (target p.1) t ∧
    LinearContactAt epsilon (left p.1) (right p.1) t}

/-- The unrestricted real-time simultaneous-contact set is Borel
measurable.  Compact time projections justify the existential quantifier;
no measurability of a root-selection function is assumed. -/
theorem measurableSet_simultaneousLinearContactSet
    {d : ℕ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (epsilon : ℝ) (target left right : Y → Boltzmann.PhasePoint d)
    (htarget : Continuous target) (hleft : Continuous left) (hright : Continuous right) :
    MeasurableSet (simultaneousLinearContactSet epsilon target left right) := by
  let bounded (n : ℕ) : Set (Y × Boltzmann.PhasePoint d) :=
    {p | ∃ t : Set.Icc (-(n : ℝ)) (n : ℝ),
      LinearContactAt epsilon p.2 (target p.1) t ∧
        LinearContactAt epsilon (left p.1) (right p.1) t}
  have bounded_closed (n : ℕ) : IsClosed (bounded n) := by
    let relation : Set ((Y × Boltzmann.PhasePoint d) × Set.Icc (-(n : ℝ)) (n : ℝ)) :=
      {q | LinearContactAt epsilon q.1.2 (target q.1.1) q.2 ∧
        LinearContactAt epsilon (left q.1.1) (right q.1.1) q.2}
    have hrelation : IsClosed relation := by
      unfold relation LinearContactAt Boltzmann.Kinetic.freeTransport
      apply IsClosed.inter
      · apply isClosed_eq _ continuous_const
        fun_prop
      · apply isClosed_eq _ continuous_const
        fun_prop
    have hset : bounded n = Prod.fst '' relation := by
      ext p
      constructor
      · rintro ⟨t, hfirst, hsecond⟩
        exact ⟨(p, t), ⟨hfirst, hsecond⟩, rfl⟩
      · rintro ⟨⟨p, t⟩, hpair, rfl⟩
        exact ⟨t, hpair⟩
    rw [hset]
    exact isClosedMap_fst_of_compactSpace relation hrelation
  have hset : simultaneousLinearContactSet epsilon target left right = ⋃ n : ℕ, bounded n := by
    ext p
    constructor
    · rintro ⟨t, hfirst, hsecond⟩
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact Set.mem_iUnion.mpr ⟨n, ⟨t, abs_le.mp hn⟩, hfirst, hsecond⟩
    · intro hp
      obtain ⟨n, t, hfirst, hsecond⟩ := Set.mem_iUnion.mp hp
      exact ⟨t, hfirst, hsecond⟩
  rw [hset]
  exact MeasurableSet.iUnion fun n => (bounded_closed n).measurableSet

/-- The simultaneous-contact set has zero product measure when the
reference pair is initially away from contact almost everywhere.  The
proof fixes the other initial data, uses its finite real contact times,
and then integrates the null one-particle contact fibers. -/
theorem measure_simultaneousLinearContactSet
    {d : ℕ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [SFinite μ] {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (target left right : Y → Boltzmann.PhasePoint d)
    (htarget : Continuous target) (hleft : Continuous left) (hright : Continuous right)
    (initial : ∀ᵐ y ∂μ, dist (left y).1 (right y).1 ≠ epsilon) :
    (μ.prod volume) (simultaneousLinearContactSet epsilon target left right) = 0 := by
  rw [Measure.measure_prod_null
    (measurableSet_simultaneousLinearContactSet epsilon target left right htarget hleft hright)]
  filter_upwards [initial] with y hy
  have htimes := finite_linearContactTimes_of_not_initialContact hepsilon (left y) (right y) hy
  letI : Fintype {t : ℝ // LinearContactAt epsilon (left y) (right y) t} := htimes.fintype
  have hunion : volume (⋃ t : {t : ℝ // LinearContactAt epsilon (left y) (right y) t},
      {first : Boltzmann.PhasePoint d | LinearContactAt epsilon first (target y) t}) = 0 :=
    measure_iUnion_null fun t => volume_linearContact_phaseFiber hepsilon (target y) t
  apply measure_mono_null _ hunion
  intro first hfirst
  obtain ⟨t, htargetTime, hreferenceTime⟩ := hfirst
  exact Set.mem_iUnion.mpr ⟨⟨t, hreferenceTime⟩, htargetTime⟩

/-- Concrete Euclidean particle geometry: an extra particle and a specified
target almost never contact at the same real time as a specified distinct
pair among the other particles.  The target may be a member of that pair,
so both shared-particle and disjoint-pair events are included. -/
theorem volume_simultaneousLinearContact_extraParticle
    {d n : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (target left right : Fin n) :
    ((volume : Measure (Boltzmann.Configuration d n)).prod
      (volume : Measure (Boltzmann.PhasePoint d)))
      (simultaneousLinearContactSet (d := d) epsilon
      (fun z : Boltzmann.Configuration d n => z target)
      (fun z : Boltzmann.Configuration d n => z left)
      (fun z : Boltzmann.Configuration d n => z right)) = 0 := by
  have hinitial : ∀ᵐ z : Boltzmann.Configuration d n ∂volume,
      dist (z left).1 (z right).1 ≠ epsilon :=
    measure_eq_zero_iff_ae_notMem.mp
      (Boltzmann.Statistical.configurationContactSet_volume_zero hepsilon left right)
  exact measure_simultaneousLinearContactSet (volume : Measure (Boltzmann.Configuration d n))
    hepsilon _ _ _
    (continuous_apply target) (continuous_apply left) (continuous_apply right) hinitial

/-- The contact predicate is independent of the order of the two physical
particles. -/
theorem linearContactAt_swap_iff {d : ℕ} (epsilon : ℝ)
    (first second : Boltzmann.PhasePoint d) (t : ℝ) :
    LinearContactAt epsilon first second t ↔ LinearContactAt epsilon second first t := by
  simp only [LinearContactAt, dist_comm]

/-- The extra-particle nullity result in the original labeled configuration
coordinates.  The distinguished particle is absent from the reference
pair; the target is allowed to belong to that pair. -/
theorem volume_simultaneousLinearContact_exclusiveParticle
    {d n : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (first target left right : Fin (n + 1))
    (htarget : first ≠ target) (hleft : first ≠ left) (hright : first ≠ right) :
    volume {z : Boltzmann.Configuration d (n + 1) | ∃ t : ℝ,
      LinearContactAt epsilon (z first) (z target) t ∧
        LinearContactAt epsilon (z left) (z right) t} = 0 := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq htarget.symm
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hleft.symm
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hright.symm
  let split : Boltzmann.Configuration d (n + 1) →
      Boltzmann.Configuration d n × Boltzmann.PhasePoint d :=
    fun z => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) =>
      Boltzmann.PhasePoint d) first z).swap
  have preserving : MeasurePreserving split volume
      ((volume : Measure (Boltzmann.Configuration d n)).prod volume) :=
    Measure.measurePreserving_swap.comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Boltzmann.PhasePoint d) first)
  exact preserving.quasiMeasurePreserving.preimage_null
    (volume_simultaneousLinearContact_extraParticle (d := d) hepsilon j k l)

private theorem exclusiveEndpoint_of_distinct_pairs
    {Label : Type*} {i j k l : Label} (hij : i ≠ j)
    (different : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
  by_cases hik : i = k
  · subst k
    exact Or.inr ⟨hij.symm, fun hjl => different (Or.inl ⟨rfl, hjl⟩)⟩
  · by_cases hil : i = l
    · subst l
      exact Or.inr ⟨fun hjk => different (Or.inr ⟨rfl, hjk⟩), hij.symm⟩
    · exact Or.inl ⟨hik, hil⟩

/-- Two different unordered physical pairs almost never make contact at
the same real time under free transport.  Both shared-particle and
disjoint-pair cases are covered by selecting an exclusive endpoint. -/
theorem volume_simultaneousLinearContact_distinctPairs
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (i j k l : Fin N) (hij : i ≠ j)
    (different : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    volume {z : Boltzmann.Configuration d N | ∃ t : ℝ,
      LinearContactAt epsilon (z i) (z j) t ∧
        LinearContactAt epsilon (z k) (z l) t} = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    rcases exclusiveEndpoint_of_distinct_pairs hij different with hi | hj
    · exact volume_simultaneousLinearContact_exclusiveParticle hepsilon i j k l hij hi.1 hi.2
    · have hnull := volume_simultaneousLinearContact_exclusiveParticle (d := d) hepsilon j i k l
        hij.symm hj.1 hj.2
      simpa only [LinearContactAt, dist_comm] using hnull

/-- Initial configurations whose linear particle trajectories have two
different unordered contacting pairs at some real time.  Distinctness of
the two particles in each pair is retained in the source-facing carrier. -/
def linearMultipleContactInitialSet (d N : ℕ) (epsilon : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  {z | ∃ i j k l : Fin N, i ≠ j ∧ k ≠ l ∧
    ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧ ∃ t : ℝ,
      LinearContactAt epsilon (z i) (z j) t ∧ LinearContactAt epsilon (z k) (z l) t}

/-- The actual simultaneous-linear-contact bad set is Lebesgue null.
In particular this controls simultaneous candidate first collisions at an
existentially quantified real time, not merely at rational checkpoints. -/
theorem volume_linearMultipleContactInitialSet
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    volume (linearMultipleContactInitialSet d N epsilon) = 0 := by
  have hset : linearMultipleContactInitialSet d N epsilon =
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ k : Fin N, ⋃ l : Fin N,
        {z : Boltzmann.Configuration d N | i ≠ j ∧ k ≠ l ∧
          ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧ ∃ t : ℝ,
            LinearContactAt epsilon (z i) (z j) t ∧
              LinearContactAt epsilon (z k) (z l) t} := by
    ext z
    simp only [linearMultipleContactInitialSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hset]
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro j
  apply measure_iUnion_null
  intro k
  apply measure_iUnion_null
  intro l
  by_cases valid : i ≠ j ∧ k ≠ l ∧ ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))
  · apply measure_mono_null _
      (volume_simultaneousLinearContact_distinctPairs hepsilon i j k l valid.1 valid.2.2)
    intro z hz
    exact hz.2.2.2
  · have hempty : {z : Boltzmann.Configuration d N | i ≠ j ∧ k ≠ l ∧
          ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧ ∃ t : ℝ,
            LinearContactAt epsilon (z i) (z j) t ∧
              LinearContactAt epsilon (z k) (z l) t} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hz => valid ⟨hz.1, hz.2.1, hz.2.2.1⟩
    rw [hempty, measure_empty]

end

end Boltzmann.HardSphere
