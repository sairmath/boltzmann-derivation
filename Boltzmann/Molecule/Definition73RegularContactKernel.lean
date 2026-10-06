module

public import Boltzmann.Molecule.Definition73RadialTimeKernel
public import Mathlib.Probability.Kernel.Composition.CompProd

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Strict-incoming regular-contact local kernel

The existing radial-time kernel is pulled back along the actual relative
incoming phase map. Its composition-product with the original flux-weighted
serial update records both time and the two outgoing virtual edge phases.
Joint measurability in the diameter is proved before composition, and both
factors are genuinely s-finite. No fallback zero branch of kernel composition
is used. At strict incoming contact the radial Jacobian cancels the actual
incoming flux; arbitrary time windows retain their literal endpoints.

This is only a strict-incoming regular-contact local kernel, with output
`time × phase`. It does not construct the complete `Delta_n` distribution or
identify equation (7.15). The zero value on fibers without strict incoming
contact is merely a totalization of this restricted local construction; it is
not a theorem that grazing configurations have zero physical measure.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem measurable_joint_serial {d : ℕ} (kind : AtomKind) :
    Measurable (fun p : (ℝ × (PhasePoint d × PhasePoint d)) × ℝ =>
      definition73SerialOutput kind p.1.1 (p.2, p.1.2)) := by
  cases kind <;> unfold definition73SerialOutput
  · unfold HardSphere.postVelocity HardSphere.postPartnerVelocity
      HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  · fun_prop

private theorem measurable_joint_flux {d : ℕ} :
    Measurable (fun p : (ℝ × (PhasePoint d × PhasePoint d)) × ℝ =>
      definition73IncomingFlux p.1.1 (p.2, p.1.2)) := by
  unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
  fun_prop

private def jointFluxKernel (d : ℕ) (kind : AtomKind) :
    Kernel ((ℝ × (PhasePoint d × PhasePoint d)) × ℝ)
      (PhasePoint d × PhasePoint d) :=
  (Kernel.deterministic (fun p => definition73SerialOutput kind p.1.1 (p.2, p.1.2))
    (measurable_joint_serial kind)).withDensity
      (fun p _ => definition73IncomingFlux p.1.1 (p.2, p.1.2))

private theorem jointFluxKernel_apply (d : ℕ) (kind : AtomKind)
    (p : ℝ × (PhasePoint d × PhasePoint d)) (t : ℝ) :
    jointFluxKernel d kind (p, t) = definition73FluxVectorKernel kind p.1 (t, p.2) := by
  have hweight : Measurable (Function.uncurry
      (fun p : (ℝ × (PhasePoint d × PhasePoint d)) × ℝ =>
        fun _ : PhasePoint d × PhasePoint d =>
          definition73IncomingFlux p.1.1 (p.2, p.1.2))) :=
    measurable_joint_flux.comp measurable_fst
  rw [jointFluxKernel, Kernel.withDensity_apply _ hweight, Kernel.deterministic_apply,
    dirac_withDensity]
  rfl

private theorem jointFluxKernel_sfinite (d : ℕ) (kind : AtomKind) :
    IsSFiniteKernel (jointFluxKernel d kind) := by
  unfold jointFluxKernel
  exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _
    (fun _ _ => ENNReal.ofReal_ne_top)

private theorem lintegral_local_regular_contact {d : ℕ} (kind : AtomKind)
    (z : PhasePoint d × PhasePoint d) {epsilon t : ℝ}
    (ht : t ∈ definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hc : ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon)
    (I : Set ℝ) (Q : (PhasePoint d × PhasePoint d) → ℝ → ℝ≥0∞) :
    ∫⁻ s in I, ∫⁻ q, Q q s ∂definition73FluxVectorKernel kind epsilon (s, z)
      ∂definition73RadialTimeMeasure (z.1.1 - z.2.1) (z.1.2 - z.2.2) epsilon =
        I.indicator (fun s => Q (definition73SerialOutput kind epsilon (s, z)) s) t := by
  classical
  have hnonzero : z.1.1 - z.2.1 + t • (z.1.2 - z.2.2) ≠ 0 := by
    intro hzero
    have hnegative := ht
    simp [definition73IncomingTimes, hzero] at hnegative
  have hflux :
      0 < definition73RadialFlux (z.1.1 - z.2.1) (z.1.2 - z.2.2) t ∧
        definition73RadialFlux (z.1.1 - z.2.1) (z.1.2 - z.2.2) t ≠ ⊤ := by
    have hnegative := div_neg_of_neg_of_pos ht (norm_pos_iff.mpr hnonzero)
    simp only [definition73RadialFlux, min_eq_left hnegative.le]
    exact ⟨ENNReal.ofReal_pos.mpr (neg_pos.mpr hnegative), ENNReal.ofReal_ne_top⟩
  rw [definition73RadialTimeMeasure_eq_invFlux_dirac ht hc,
    Measure.restrict_smul, lintegral_smul_measure, setLIntegral_dirac]
  split_ifs with hI
  · rw [lintegral_definition73FluxVectorKernel,
      ← definition73RadialFlux_eq_incomingFlux_at_contact (t, z) hc,
      smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hflux.1.ne' hflux.2,
      one_mul, Set.indicator_of_mem hI]
  · simp [Set.indicator_of_notMem hI]

/-- The strict-incoming regular-contact local kernel. The input is
`(epsilon,z)` and the output is `(time,post-collision virtual phase pair)`, in
the original serial order for C and with the literal unchanged pair for O. -/
def definition73RegularContactKernel (d : ℕ) (kind : AtomKind) :
    Kernel (ℝ × (PhasePoint d × PhasePoint d))
      (ℝ × (PhasePoint d × PhasePoint d)) :=
  ((definition73RadialTimeKernel d).comap
    (fun p : ℝ × (PhasePoint d × PhasePoint d) =>
      ((p.2.1.1 - p.2.2.1, p.2.1.2 - p.2.2.2), p.1))
    (by fun_prop)).compProd (jointFluxKernel d kind)

/-- S-finiteness belongs to the constructed kernel, not to an assumed
output measure or a uniform inverse-flux bound. -/
theorem isSFiniteKernel_definition73RegularContactKernel (d : ℕ) (kind : AtomKind) :
    IsSFiniteKernel (definition73RegularContactKernel d kind) := by
  letI : IsSFiniteKernel (definition73RadialTimeKernel d) :=
    isSFiniteKernel_definition73RadialTimeKernel d
  letI : IsSFiniteKernel (jointFluxKernel d kind) := jointFluxKernel_sfinite d kind
  unfold definition73RegularContactKernel
  infer_instance

/-- Exact fiber formula using the existing radial-time measure and original
flux-vector kernel. Both component kernels are genuinely s-finite before
the composition-product integration theorem is applied. -/
theorem lintegral_definition73RegularContactKernel {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (z : PhasePoint d × PhasePoint d)
    {Q : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ p, Q p ∂definition73RegularContactKernel d kind (epsilon, z) =
      ∫⁻ t, ∫⁻ q, Q (t, q) ∂definition73FluxVectorKernel kind epsilon (t, z)
        ∂definition73RadialTimeMeasure (z.1.1 - z.2.1) (z.1.2 - z.2.2) epsilon := by
  letI : IsSFiniteKernel (definition73RadialTimeKernel d) :=
    isSFiniteKernel_definition73RadialTimeKernel d
  letI : IsSFiniteKernel (jointFluxKernel d kind) := jointFluxKernel_sfinite d kind
  rw [definition73RegularContactKernel, Kernel.lintegral_compProd _ _ _ hQ]
  apply lintegral_congr
  intro t
  rw [jointFluxKernel_apply]

/-- At an actual strict incoming contact, the local time/vector measure is
exactly the Dirac measure at that time and the genuine C/O serial update. The
contact time is supplied as an actual event, not selected by this theorem. -/
theorem definition73RegularContactKernel_eq_dirac {d : ℕ} (kind : AtomKind)
    (z : PhasePoint d × PhasePoint d) {epsilon t : ℝ}
    (ht : t ∈ definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hc : ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon) :
    definition73RegularContactKernel d kind (epsilon, z) =
      Measure.dirac (t, definition73SerialOutput kind epsilon (t, z)) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_definition73RegularContactKernel kind epsilon z hQ, lintegral_dirac]
  simpa only [Measure.restrict_univ, Set.indicator_univ] using
    lintegral_local_regular_contact kind z ht hc univ (fun q s => Q (s, q))

/-- No strict incoming radial contact gives the zero regular-contact fiber.
This states a property of this totalized restricted local kernel, not a
physical grazing-null assertion or the absence of all other contact kinds. -/
theorem definition73RegularContactKernel_eq_zero {d : ℕ} (kind : AtomKind)
    (epsilon : ℝ) (z : PhasePoint d × PhasePoint d)
    (hn : ¬∃ t ∈ definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2),
      ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon) :
    definition73RegularContactKernel d kind (epsilon, z) = 0 := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_definition73RegularContactKernel kind epsilon z hQ,
    definition73RadialTimeMeasure_eq_zero _ _ _ hn]
  simp

/-- Exact local evaluation with an arbitrary literal time window. In
particular no open/closed endpoint is silently added or discarded. Once the
fiber is identified as a Dirac, neither the window nor the test needs an
extra measurability hypothesis. -/
theorem setLIntegral_definition73RegularContactKernel {d : ℕ} (kind : AtomKind)
    (z : PhasePoint d × PhasePoint d) {epsilon t : ℝ}
    (ht : t ∈ definition73IncomingTimes (z.1.1 - z.2.1) (z.1.2 - z.2.2))
    (hc : ‖z.1.1 - z.2.1 + t • (z.1.2 - z.2.2)‖ = epsilon)
    (I : Set ℝ) (Q : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞) :
    ∫⁻ p in Prod.fst ⁻¹' I, Q p ∂definition73RegularContactKernel d kind (epsilon, z) =
      I.indicator (fun s => Q (s, definition73SerialOutput kind epsilon (s, z))) t := by
  classical
  rw [definition73RegularContactKernel_eq_dirac kind z ht hc, setLIntegral_dirac]
  by_cases hI : t ∈ I <;> simp [hI]

end

end Boltzmann.Molecule
