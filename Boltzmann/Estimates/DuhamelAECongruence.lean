module

public import Boltzmann.Estimates.CollisionAECongruence
public import Boltzmann.Estimates.IntervalDuhamelAE

/-!
# Actual Duhamel transport under an a.e.-equal measurable representative

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, especially (A.6). A candidate representative is required to
be jointly measurable on the exact closed-time subtype. Its physical
collision-finiteness certificates remain explicit domain requirements;
they are not derived from a phase almost-everywhere equality.

The original source solution, Gaussian bound and slice-wise a.e.
equality imply actual Duhamel time integrability and the identity for
the candidate, at almost every phase point at each admitted target
time. No equation or desired Duhamel identity is assumed for the
candidate, and no common exceptional set for every target is asserted.
This is not an every-point classical/mild solution equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open MeasureTheory

noncomputable section

variable {d : ℕ} {T : ℝ} {f g : TimeDependentDensity d}

private theorem measurable_jointIntervalOperator_of_measurable
    (F : TimeDependentDensity d) (finite : IntervalCollisionIntegralsFinite T F)
    (hF : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ F p.1.1 p.2)) :
    Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      intervalCollisionOperator T F finite p.1 p.2) := by
  classical
  let domain : Set (ℝ × Boltzmann.PhasePoint d) :=
    {p | p.1 ∈ paperSolutionTimeInterval T}
  have hdomain : MeasurableSet domain := measurableSet_Icc.preimage measurable_fst
  refine measurable_of_restrict_of_restrict_compl hdomain ?_ ?_
  · have coordinates : Measurable (fun p : domain ↦
        ((⟨p.1.1, p.2⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), p.1.2)) := by
      fun_prop
    have hm := (measurable_collisionOperator_with_parameter hF
      (fun s z ↦ finite s.1 s.2 z)).comp coordinates
    convert hm using 1
    funext p
    exact intervalCollisionOperator_of_mem T F finite p.1.1 p.2 p.1.2
  · have hz : domainᶜ.domRestrict (fun p ↦ intervalCollisionOperator T F finite p.1 p.2) =
        fun _ ↦ 0 := by
      funext p
      exact intervalCollisionOperator_of_not_mem T F finite p.1.1 p.2 p.1.2
    rw [hz]
    exact measurable_const

/-- Slice-wise phase equality is transported by the actual shear and
measurable Fubini into equality for AE phase point and AE time. -/
theorem ae_ae_intervalDuhamelIntegrand_eq_of_ae_eq
    (finiteF : IntervalCollisionIntegralsFinite T f)
    (finiteG : IntervalCollisionIntegralsFinite T g)
    (hf : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ f p.1.1 p.2))
    (hg : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ g p.1.1 p.2))
    (heq : ∀ s ∈ paperSolutionTimeInterval T, f s =ᵐ[volume] g s) (t : ℝ) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      intervalDuhamelIntegrand T f finiteF t z =ᵐ[volume]
        intervalDuhamelIntegrand T g finiteG t z := by
  have coordinates : Measurable (fun p : ℝ × Boltzmann.PhasePoint d ↦
      (p.1, freeTransport (p.1 - t) p.2)) := by
    unfold freeTransport
    fun_prop
  have hF := (measurable_jointIntervalOperator_of_measurable f finiteF hf).comp coordinates
  have hG := (measurable_jointIntervalOperator_of_measurable g finiteG hg).comp coordinates
  apply (Measure.ae_ae_comm (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Boltzmann.PhasePoint d))) (measurableSet_eq_fun hF hG)).mp
  apply Filter.Eventually.of_forall
  intro s
  by_cases hs : s ∈ paperSolutionTimeInterval T
  · have hfs : Measurable (f s) := hf.comp
      (measurable_const.prodMk measurable_id : Measurable
        (fun z : Boltzmann.PhasePoint d ↦
          ((⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), z)))
    have hgs : Measurable (g s) := hg.comp
      (measurable_const.prodMk measurable_id : Measurable
        (fun z : Boltzmann.PhasePoint d ↦
          ((⟨s, hs⟩ : {s : ℝ // s ∈ paperSolutionTimeInterval T}), z)))
    have hQ := ae_collisionFinite_iff_and_operator_eq_of_ae_eq hfs hgs (heq s hs)
    have hshift := (measurePreserving_freeTransport (d := d) (s - t)).quasiMeasurePreserving.ae hQ
    filter_upwards [hshift] with z hz
    rw [intervalDuhamelIntegrand, intervalDuhamelIntegrand,
      intervalCollisionOperator_of_mem T f finiteF s hs,
      intervalCollisionOperator_of_mem T g finiteG s hs]
    exact hz.2 (finiteF s hs _) (finiteG s hs _)
  · exact Filter.Eventually.of_forall fun z ↦ by
      simp only [intervalDuhamelIntegrand,
        intervalCollisionOperator_of_not_mem T f finiteF s hs,
        intervalCollisionOperator_of_not_mem T g finiteG s hs]

/-- A jointly measurable a.e.-equal candidate inherits actual AE Duhamel
integrability and the identity from the original source solution.
Candidate collision finiteness is explicit; candidate dynamics are not assumed. -/
theorem FiniteIntervalClassicalBoltzmannSolution.ae_duhamel_congr_density_of_essSup
    {initial : NonnegativePhaseDensity d} {b A : ℝ}
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (finiteG : IntervalCollisionIntegralsFinite T g)
    (hg : Measurable (fun p : {s : ℝ // s ∈ paperSolutionTimeInterval T} ×
      Boltzmann.PhasePoint d ↦ g p.1.1 p.2))
    (heq : ∀ s ∈ paperSolutionTimeInterval T, f s =ᵐ[volume] g s)
    (hb : 0 < b)
    (bound : ∀ s ∈ paperSolutionTimeInterval T,
      essSup (fun z : Boltzmann.PhasePoint d ↦ maxwellianWeight b z * f s z)
        volume ≤ ENNReal.ofReal A)
    (t : ℝ) (ht : t ∈ paperSolutionTimeInterval T) :
    ∀ᵐ z : Boltzmann.PhasePoint d ∂volume,
      IntervalIntegrable (intervalDuhamelIntegrand T g finiteG t z) volume 0 t ∧
        (g t z).toReal = (transportDensity t initial z).toReal +
          ∫ s in (0 : ℝ)..t, intervalDuhamelIntegrand T g finiteG t z s := by
  have hcongr := ae_ae_intervalDuhamelIntegrand_eq_of_ae_eq
    solution.equation.collision_finite finiteG solution.measurable_jointDensity hg heq t
  filter_upwards [hcongr, solution.ae_intervalIntegrable_duhamel_of_essSup hb bound t,
    solution.ae_duhamel_of_essSup hb bound t ht, heq t ht] with z hz hi hd he
  constructor
  · exact hi.congr_ae (ae_restrict_of_ae hz)
  · rw [← he, hd]
    congr 1
    exact intervalIntegral.integral_congr_ae (hz.mono fun _ hx _ ↦ hx)

end

end Boltzmann.Kinetic
