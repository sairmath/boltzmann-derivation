module

public import Boltzmann.HardSphere.AlexanderExceptionalSet
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Nullity of free-flight grazing states

The contact quadratic has a double root at a grazing contact.  Its
discriminant is a quadratic homogeneous function of the relative position
plus a nonzero constant when the relative velocity is nonzero.  A dilation
and Fubini argument proves that such a level set is null.  The zero-relative
velocity case is instead contained in the initial contact sphere.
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

/-- A nonzero level of a continuous degree-two homogeneous real function
on Euclidean space is Lebesgue null.  Along every radial line its inverse
image is the finite root set of a nonzero quadratic; scalar-dilation
Fubini transfers that one-dimensional nullity back to Euclidean volume. -/
theorem volume_homogeneousQuadratic_level
    {d : ℕ} (Q : Boltzmann.Position d → ℝ) (continuousQ : Continuous Q)
    (homogeneous : ∀ (t : ℝ) (x : Boltzmann.Position d), Q (t • x) = t ^ 2 * Q x)
    {c : ℝ} (hc : c ≠ 0) :
    volume {x : Boltzmann.Position d | Q x + c = 0} = 0 := by
  have htime (x : Boltzmann.Position d) :
      {t : ℝ | Q (t • x) + c = 0}.Finite := by
    let p : Polynomial ℝ := C (Q x) * X ^ 2 + C c
    have hp : p ≠ 0 := by
      intro h
      have heval : p.eval 0 = 0 := by rw [h]; simp
      exact hc (by simpa [p] using heval)
    apply (Polynomial.finite_setOfPred_isRoot hp).subset
    intro t ht
    change p.eval t = 0
    change Q (t • x) + c = 0 at ht
    rw [homogeneous t x] at ht
    simpa only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X, mul_comm] using ht
  have hall : ∀ᵐ x : Boltzmann.Position d ∂volume,
      ∀ᵐ t : ℝ ∂volume, Q (t • x) + c ≠ 0 :=
    Filter.Eventually.of_forall fun x =>
      measure_eq_zero_iff_ae_notMem.mp ((htime x).measure_zero volume)
  have measurablePredicate : MeasurableSet
      {p : Boltzmann.Position d × ℝ | Q (p.2 • p.1) + c ≠ 0} := by
    apply MeasurableSet.compl
    exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hswap := (Measure.ae_ae_comm measurablePredicate).mp hall
  obtain ⟨t, ht, hnonzero⟩ := (hswap.and ((volume : Measure ℝ).ae_ne 0)).exists
  have pulled := (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Boltzmann.Position d)) (inv_ne_zero hnonzero)).ae ht
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [pulled] with x hx
  simpa only [smul_smul, mul_inv_cancel₀ hnonzero, one_smul] using hx

/-- One quarter of the usual contact-quadratic discriminant in relative
position and velocity coordinates. -/
def affineGrazingDiscriminant {d : ℕ} (epsilon : ℝ)
    (r u : Boltzmann.Position d) : ℝ :=
  (inner ℝ r u) ^ 2 - ‖u‖ ^ 2 * (‖r‖ ^ 2 - epsilon ^ 2)

/-- A measurable envelope for all real-time grazing events.  The
zero-relative-velocity branch retains initial contact explicitly; the
discriminant equation alone would include every such relative state. -/
def affineGrazingEnvelope (d : ℕ) (epsilon : ℝ) : Set (Boltzmann.PhasePoint d) :=
  {z | (z.2 = 0 ∧ ‖z.1‖ = epsilon) ∨
    (z.2 ≠ 0 ∧ affineGrazingDiscriminant epsilon z.1 z.2 = 0)}

/-- The algebraic grazing envelope is Borel measurable. -/
theorem measurableSet_affineGrazingEnvelope (d : ℕ) (epsilon : ℝ) :
    MeasurableSet (affineGrazingEnvelope d epsilon) := by
  unfold affineGrazingEnvelope affineGrazingDiscriminant
  measurability

/-- For every fixed nonzero relative velocity, the zero discriminant set
of relative positions has Lebesgue measure zero. -/
theorem volume_affineGrazingDiscriminant_zero
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (u : Boltzmann.Velocity d) (hu : u ≠ 0) :
    volume {r : Boltzmann.Position d | affineGrazingDiscriminant epsilon r u = 0} = 0 := by
  let Q : Boltzmann.Position d → ℝ :=
    fun r => (inner ℝ r u) ^ 2 - ‖u‖ ^ 2 * ‖r‖ ^ 2
  have hQ : Continuous Q := by unfold Q; fun_prop
  have homogeneous : ∀ (t : ℝ) (r : Boltzmann.Position d), Q (t • r) = t ^ 2 * Q r := by
    intro t r
    simp only [Q, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hc : epsilon ^ 2 * ‖u‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hepsilon.ne') (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  have hdiscriminant (r : Boltzmann.Position d) :
      affineGrazingDiscriminant epsilon r u = Q r + epsilon ^ 2 * ‖u‖ ^ 2 := by
    unfold affineGrazingDiscriminant Q
    ring
  simpa only [hdiscriminant] using volume_homogeneousQuadratic_level Q hQ homogeneous hc

/-- The complete grazing envelope is null in relative phase space,
including the stationary-contact branch. -/
theorem volume_affineGrazingEnvelope {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    volume (affineGrazingEnvelope d epsilon) = 0 := by
  have hswap : (volume.prod volume)
      ((Prod.swap : Boltzmann.Velocity d × Boltzmann.Position d → Boltzmann.PhasePoint d) ⁻¹'
        affineGrazingEnvelope d epsilon) = 0 := by
    rw [Measure.measure_prod_null
      ((measurableSet_affineGrazingEnvelope d epsilon).preimage measurable_swap)]
    filter_upwards [] with u
    change volume {r : Boltzmann.Position d | (u = 0 ∧ ‖r‖ = epsilon) ∨
      (u ≠ 0 ∧ affineGrazingDiscriminant epsilon r u = 0)} = 0
    by_cases hu : u = 0
    · simpa [hu, Metric.sphere, dist_zero_right] using
        (Measure.addHaar_sphere_of_ne_zero volume (0 : Boltzmann.Position d) hepsilon.ne')
    · simpa [hu] using
        volume_affineGrazingDiscriminant_zero hepsilon u hu
  have preserving : MeasurePreserving
      (Prod.swap : Boltzmann.PhasePoint d → Boltzmann.Velocity d × Boltzmann.Position d)
      volume (volume.prod volume) := Measure.measurePreserving_swap
  have result := preserving.quasiMeasurePreserving.preimage_null hswap
  exact result

/-- Actual tangency of an affine relative trajectory forces the
discriminant equation.  The contact time is any real number. -/
theorem affineGrazingDiscriminant_eq_zero_of_contact
    {d : ℕ} {epsilon t : ℝ} (r u : Boltzmann.Position d)
    (contact : ‖r + t • u‖ = epsilon)
    (grazing : inner ℝ (r + t • u) u = 0) :
    affineGrazingDiscriminant epsilon r u = 0 := by
  have hnorm : ‖r‖ ^ 2 + 2 * t * inner ℝ r u + t ^ 2 * ‖u‖ ^ 2 - epsilon ^ 2 = 0 := by
    have h := congrArg (fun a : ℝ => a ^ 2) contact
    rw [norm_add_sq_real] at h
    simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    nlinarith
  have hinner : inner ℝ r u + t * ‖u‖ ^ 2 = 0 := by
    simpa only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] using grazing
  unfold affineGrazingDiscriminant
  linear_combination (inner ℝ r u + t * ‖u‖ ^ 2) * hinner - ‖u‖ ^ 2 * hnorm

/-- The existential-real-time grazing set lies in the explicit null
envelope.  No exchange of an uncountable time quantifier with AE is used. -/
theorem affineGrazing_initial_mem_envelope
    {d : ℕ} {epsilon : ℝ} {z : Boltzmann.PhasePoint d}
    (grazing : ∃ t : ℝ, ‖z.1 + t • z.2‖ = epsilon ∧
      inner ℝ (z.1 + t • z.2) z.2 = 0) :
    z ∈ affineGrazingEnvelope d epsilon := by
  obtain ⟨t, contact, tangent⟩ := grazing
  by_cases hv : z.2 = 0
  · exact Or.inl ⟨hv, by simpa only [hv, smul_zero, add_zero] using contact⟩
  · exact Or.inr ⟨hv, affineGrazingDiscriminant_eq_zero_of_contact z.1 z.2 contact tangent⟩

/-- Free-flight initial relative states grazing at some real time have
zero phase volume.  This is an actual geometric nullity statement. -/
theorem volume_affineGrazingInitialSet
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    volume {z : Boltzmann.PhasePoint d | ∃ t : ℝ,
      ‖z.1 + t • z.2‖ = epsilon ∧ inner ℝ (z.1 + t • z.2) z.2 = 0} = 0 :=
  measure_mono_null (fun _ hz => affineGrazing_initial_mem_envelope hz)
    (volume_affineGrazingEnvelope hepsilon)

/-- Translating by any prescribed target phase point preserves nullity of
the relative grazing envelope. -/
theorem volume_relativeAffineGrazingEnvelope
    {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (target : Boltzmann.PhasePoint d) :
    volume {first : Boltzmann.PhasePoint d |
      first - target ∈ affineGrazingEnvelope d epsilon} = 0 := by
  have preserving : MeasurePreserving
      (fun first : Boltzmann.PhasePoint d => first - target) volume volume := by
    change MeasurePreserving
      (Prod.map (fun x : Boltzmann.Position d => x - target.1)
        (fun v : Boltzmann.Velocity d => v - target.2))
      ((volume : Measure (Boltzmann.Position d)).prod volume)
      ((volume : Measure (Boltzmann.Position d)).prod volume)
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Boltzmann.Position d)) (-target.1)).prod
        (measurePreserving_add_right (volume : Measure (Boltzmann.Velocity d)) (-target.2))
  exact preserving.quasiMeasurePreserving.preimage_null (volume_affineGrazingEnvelope hepsilon)

/-- Integrating the null relative envelope over arbitrary continuously
parameterized target states preserves nullity in the full product space. -/
theorem measure_relativeAffineGrazingEnvelope
    {d : ℕ} {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [SFinite μ] {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (target : Y → Boltzmann.PhasePoint d) (htarget : Continuous target) :
    (μ.prod volume) {p : Y × Boltzmann.PhasePoint d |
      p.2 - target p.1 ∈ affineGrazingEnvelope d epsilon} = 0 := by
  have hmeas : MeasurableSet {p : Y × Boltzmann.PhasePoint d |
      p.2 - target p.1 ∈ affineGrazingEnvelope d epsilon} :=
    (measurableSet_affineGrazingEnvelope d epsilon).preimage
      (continuous_snd.sub (htarget.comp continuous_fst)).measurable
  rw [Measure.measure_prod_null hmeas]
  exact Filter.Eventually.of_forall fun y => volume_relativeAffineGrazingEnvelope hepsilon (target y)

/-- A fixed distinct pair's real-time grazing envelope is null in the
original full labeled configuration volume. -/
theorem volume_configuration_pairGrazingEnvelope
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (first second : Fin N) (distinct : first ≠ second) :
    volume {z : Boltzmann.Configuration d N |
      z first - z second ∈ affineGrazingEnvelope d epsilon} = 0 := by
  cases N with
  | zero => exact Fin.elim0 first
  | succ n =>
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq distinct.symm
    let split : Boltzmann.Configuration d (n + 1) →
        Boltzmann.Configuration d n × Boltzmann.PhasePoint d :=
      fun z => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) =>
        Boltzmann.PhasePoint d) first z).swap
    have preserving : MeasurePreserving split volume
        ((volume : Measure (Boltzmann.Configuration d n)).prod volume) :=
      Measure.measurePreserving_swap.comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Boltzmann.PhasePoint d) first)
    exact preserving.quasiMeasurePreserving.preimage_null
      (measure_relativeAffineGrazingEnvelope
        (volume : Measure (Boltzmann.Configuration d n)) hepsilon
        (fun z => z j) (continuous_apply j))

/-- Initial configurations for which some distinct physical pair has a
grazing contact at some real time during its free motion. -/
def linearGrazingInitialSet (d N : ℕ) (epsilon : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  {z | ∃ i j : Fin N, i ≠ j ∧ ∃ t : ℝ,
    ‖((z i).1 - (z j).1) + t • ((z i).2 - (z j).2)‖ = epsilon ∧
      inner ℝ (((z i).1 - (z j).1) + t • ((z i).2 - (z j).2))
        ((z i).2 - (z j).2) = 0}

/-- The actual all-particle, existential-real-time grazing bad set has
Lebesgue measure zero.  Stationary relative velocities are handled by the
initial contact sphere, rather than being discarded as an assumption. -/
theorem volume_linearGrazingInitialSet
    {d N : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    volume (linearGrazingInitialSet d N epsilon) = 0 := by
  have hpair (i j : Fin N) : volume {z : Boltzmann.Configuration d N |
      i ≠ j ∧ z i - z j ∈ affineGrazingEnvelope d epsilon} = 0 := by
    by_cases hij : i = j
    · simp only [hij, ne_eq, not_true_eq_false, false_and, Set.ofPred_false, measure_empty]
    · exact measure_mono_null (fun _ hz => hz.2)
        (volume_configuration_pairGrazingEnvelope hepsilon i j hij)
  have hunion : volume (⋃ i : Fin N, ⋃ j : Fin N,
      {z : Boltzmann.Configuration d N | i ≠ j ∧
        z i - z j ∈ affineGrazingEnvelope d epsilon}) = 0 :=
    measure_iUnion_null fun i => measure_iUnion_null fun j => hpair i j
  apply measure_mono_null _ hunion
  intro z hz
  obtain ⟨i, j, hij, t, contact, tangent⟩ := hz
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
    ⟨j, hij, affineGrazing_initial_mem_envelope ⟨t, contact, tangent⟩⟩⟩

end

end Boltzmann.HardSphere
