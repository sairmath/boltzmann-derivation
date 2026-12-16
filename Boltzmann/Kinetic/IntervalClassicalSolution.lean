module

public import Boltzmann.Kinetic.PaperSolution
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Interval-local differential solution interface for Theorem 1

Source: locked paper 2408.07818v3, Definition 1.4 and Theorem 1, pages 5--7;
Appendix A, Proposition A.1 and its complete proof, pages 188--189.

The source displays the differential Cauchy problem (1.13), assumes a solution
on `[0,T]`, and uses its Duhamel consequence (A.6). It does not formally select
a classical, mild, strong, or weak solution notion, nor explicitly specify an
endpoint derivative convention. This file therefore records an interval-local
literal differential interpretation, not an equivalence with every possible
meaning of the source's word "solution".

`HasDerivWithinAt` on the same closed time interval expresses the derivative
along free-transport characteristics. At an interior time it is the ordinary
derivative; at the two endpoints of a nondegenerate interval it uses only the
right and left sides, respectively. No two-sided extension outside `[0,T]` is
required. At `T = 0` the derivative condition has no dynamical content; the
initial equality is retained. The theorem's time parameter is nonnegative.

The ambient total density carrier is retained for compatibility, but the
extensionality theorem below proves that the predicate depends only on its
restriction to `[0,T]`. Collision finiteness is required only there. No mild
equivalence, global time regularity, or separate spatial differentiability is
added to the predicate. The final chain-rule bridge exposes its joint
derivative hypothesis explicitly; the existence of separate partial
derivatives alone is not silently used as a chain-rule hypothesis.
-/

@[expose] public section

namespace Boltzmann.Kinetic

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The literal closed time carrier in Theorem 1. -/
def paperSolutionTimeInterval (T : ℝ) : Set ℝ := Set.Icc 0 T

/-- An interval-local differential interpretation of equation (1.13).
The header records the source's unresolved solution-notion convention. -/
structure IntervalClassicalBoltzmannSolution (T : ℝ)
    (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d) : Prop where
  collision_finite : ∀ s ∈ paperSolutionTimeInterval T,
    ∀ w : Boltzmann.PhasePoint d, CollisionIntegralsFinite (f s) w.1 w.2
  initial_eq : f 0 = initial
  characteristic_deriv : ∀ w : Boltzmann.PhasePoint d,
    ∀ s, ∀ hs : s ∈ paperSolutionTimeInterval T,
      HasDerivWithinAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
        (collisionOperator (f s) (freeTransport s w).1 (freeTransport s w).2
          (collision_finite s hs (freeTransport s w)))
        (paperSolutionTimeInterval T) s

namespace IntervalClassicalBoltzmannSolution

variable {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f g : TimeDependentDensity d}

/-- The old all-real-time/two-sided predicate implies the interval predicate.
No converse, and no extension theorem, is asserted. -/
theorem of_legacy (solution : PaperBoltzmannSolution T initial f) :
    IntervalClassicalBoltzmannSolution T initial f where
  collision_finite s _hs w := solution.collision_finite s w
  initial_eq := solution.initial_eq
  characteristic_deriv w s hs := by
    have hs' : s ∈ Set.uIcc (0 : ℝ) T :=
      ⟨(min_le_left 0 T).trans hs.1, hs.2.trans (le_max_right 0 T)⟩
    exact (solution.characteristic_deriv w s hs').hasDerivWithinAt

/-- Changing the ambient extension outside `[0,T]` cannot change this
solution predicate. This also transports the collision-integral certificates. -/
theorem congr_density (solution : IntervalClassicalBoltzmannSolution T initial f)
    (hT : 0 ≤ T) (equal : ∀ s ∈ paperSolutionTimeInterval T, f s = g s) :
    IntervalClassicalBoltzmannSolution T initial g := by
  have finite : ∀ s ∈ paperSolutionTimeInterval T,
      ∀ w : Boltzmann.PhasePoint d, CollisionIntegralsFinite (g s) w.1 w.2 := by
    intro s hs w
    rw [← equal s hs]
    exact solution.collision_finite s hs w
  refine ⟨finite, ?_, ?_⟩
  · rw [← equal 0 ⟨le_rfl, hT⟩]
    exact solution.initial_eq
  · intro w s hs
    have derivative := (solution.characteristic_deriv w s hs).congr_of_mem
      (f₁ := fun r : ℝ ↦ (g r (freeTransport r w)).toReal)
      (fun r hr ↦ by rw [← equal r hr]) hs
    simpa only [equal s hs] using derivative

/-- Exact restriction-extensionality, rather than an assertion based on the
cardinality of a time carrier. -/
theorem congr_density_iff (hT : 0 ≤ T)
    (equal : ∀ s ∈ paperSolutionTimeInterval T, f s = g s) :
    IntervalClassicalBoltzmannSolution T initial f ↔
      IntervalClassicalBoltzmannSolution T initial g :=
  ⟨fun solution ↦ solution.congr_density hT equal,
    fun solution ↦ solution.congr_density hT (fun s hs ↦ (equal s hs).symm)⟩

/-- The within-interval equation gives the ordinary characteristic derivative
at every interior time, with no endpoint or outside-interval condition. -/
theorem characteristic_derivAt_interior
    (solution : IntervalClassicalBoltzmannSolution T initial f)
    (w : Boltzmann.PhasePoint d) (s : ℝ) (hs : s ∈ Set.Ioo 0 T) :
    HasDerivAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
      (collisionOperator (f s) (freeTransport s w).1 (freeTransport s w).2
        (solution.collision_finite s ⟨hs.1.le, hs.2.le⟩
          (freeTransport s w))) s :=
  (solution.characteristic_deriv w s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

/-- Characteristic continuity on the closed interval follows from the
interval derivative; it is not a separate regularity field. -/
theorem characteristic_continuousOn
    (solution : IntervalClassicalBoltzmannSolution T initial f)
    (w : Boltzmann.PhasePoint d) :
    ContinuousOn (fun s : ℝ ↦ (f s (freeTransport s w)).toReal)
      (paperSolutionTimeInterval T) :=
  fun s hs ↦ (solution.characteristic_deriv w s hs).continuousWithinAt

end IntervalClassicalBoltzmannSolution

/-! ## Honest finite density representatives -/

/-- A nonnegative, finite-valued, spatially measurable representative on the
time interval, together with the explicitly classical differential convention.

The extra fields are visible representation requirements. They are not
deduced from the old `PaperBoltzmannSolution`, from characteristic derivatives,
or from an essential bound at exceptional phase points. Measurability is
specified separately for each time slice, not silently upgraded to joint
time-space measurability. -/
structure FiniteIntervalClassicalBoltzmannSolution (T : ℝ)
    (initial : NonnegativePhaseDensity d) (f : TimeDependentDensity d) : Prop where
  equation : IntervalClassicalBoltzmannSolution T initial f
  measurable_on_interval : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s)
  finite_on_interval : ∀ s ∈ paperSolutionTimeInterval T,
    ∀ z : Boltzmann.PhasePoint d, f s z ≠ ⊤

namespace FiniteIntervalClassicalBoltzmannSolution

variable {T : ℝ} {initial : NonnegativePhaseDensity d}
  {f g : TimeDependentDensity d}

/-- The old solution only supplies the equation core. Finite values and
measurability must be supplied explicitly to obtain the physical representative. -/
theorem of_legacy (solution : PaperBoltzmannSolution T initial f)
    (measurable : ∀ s ∈ paperSolutionTimeInterval T, Measurable (f s))
    (finite : ∀ s ∈ paperSolutionTimeInterval T,
      ∀ z : Boltzmann.PhasePoint d, f s z ≠ ⊤) :
    FiniteIntervalClassicalBoltzmannSolution T initial f :=
  ⟨IntervalClassicalBoltzmannSolution.of_legacy solution, measurable, finite⟩

/-- Even the finite-representative wrapper is unchanged by arbitrary
modifications of the density outside the stated time interval. -/
theorem congr_density
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (hT : 0 ≤ T) (equal : ∀ s ∈ paperSolutionTimeInterval T, f s = g s) :
    FiniteIntervalClassicalBoltzmannSolution T initial g where
  equation := solution.equation.congr_density hT equal
  measurable_on_interval s hs := by
    rw [← equal s hs]
    exact solution.measurable_on_interval s hs
  finite_on_interval s hs z := by
    rw [← equal s hs]
    exact solution.finite_on_interval s hs z

/-- Taking real values has an exact inverse on every admitted time slice;
there is no loss of a value `infinity` to `ENNReal.toReal infinity = 0`. -/
theorem ofReal_toReal
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (z : Boltzmann.PhasePoint d) :
    ENNReal.ofReal (f s z).toReal = f s z :=
  ENNReal.ofReal_toReal (solution.finite_on_interval s hs z)

/-- The exact real-valued phase density in a permitted time slice is
measurable. No joint time-space measurability is claimed. -/
theorem measurable_toReal
    (solution : FiniteIntervalClassicalBoltzmannSolution T initial f)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) :
    Measurable (fun z : Boltzmann.PhasePoint d ↦ (f s z).toReal) :=
  ENNReal.measurable_toReal.comp (solution.measurable_on_interval s hs)

end FiniteIntervalClassicalBoltzmannSolution

/-! ## Explicit bridge to the displayed differential expression -/

/-- The real function of time and position, with velocity held fixed, whose
joint derivative is used only by the chain-rule bridge below. -/
def paperDensityAtFixedVelocity (f : TimeDependentDensity d)
    (v : Boltzmann.Velocity d) (p : ℝ × Boltzmann.Position d) : ℝ :=
  (f p.1 (p.2, v)).toReal

/-- The literal `partial_t f + v dot gradient_x f`, only interpreted through
the bridge under an explicit joint derivative hypothesis. -/
def paperTransportDifferential (f : TimeDependentDensity d)
    (s : ℝ) (z : Boltzmann.PhasePoint d) : ℝ :=
  deriv (fun r : ℝ ↦ (f r z).toReal) s +
    inner ℝ z.2 (gradient (fun x : Boltzmann.Position d ↦ (f s (x, z.2)).toReal) z.1)

/-- Chain rule for the actual free-transport curve. The joint derivative
assumption is not part of `IntervalClassicalBoltzmannSolution`. -/
theorem paperDensity_characteristic_hasDerivAt
    (f : TimeDependentDensity d) (s : ℝ) (w : Boltzmann.PhasePoint d)
    (L : (ℝ × Boltzmann.Position d) →L[ℝ] ℝ)
    (derivative : HasFDerivAt (paperDensityAtFixedVelocity f w.2) L
      (s, (freeTransport s w).1)) :
    HasDerivAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
      (L (1, w.2)) s := by
  have positionDerivative :
      HasDerivAt (fun r : ℝ ↦ (freeTransport r w).1) w.2 s := by
    simpa only [freeTransport_position, one_smul] using
      ((hasDerivAt_id' s).smul_const w.2).const_add w.1
  have curveDerivative := (hasDerivAt_id' s).prodMk positionDerivative
  simpa only [Function.comp_def, paperDensityAtFixedVelocity,
    freeTransport] using derivative.comp_hasDerivAt s curveDerivative

/-- The joint derivative applied to `(1,v)` is precisely the sum of the time
partial and `v dot gradient_x`, with both partials obtained from that derivative. -/
theorem paperTransportDifferential_eq_jointDerivative
    (f : TimeDependentDensity d) (s : ℝ) (z : Boltzmann.PhasePoint d)
    (L : (ℝ × Boltzmann.Position d) →L[ℝ] ℝ)
    (derivative : HasFDerivAt (paperDensityAtFixedVelocity f z.2) L (s, z.1)) :
    paperTransportDifferential f s z = L (1, z.2) := by
  have timeDerivative : HasDerivAt (fun r : ℝ ↦ (f r z).toReal)
      (L (1, 0)) s := by
    simpa only [Function.comp_def, paperDensityAtFixedVelocity, Prod.eta] using
      derivative.comp_hasDerivAt s
        ((hasDerivAt_id' s).prodMk (hasDerivAt_const s z.1))
  have spaceDerivative :
      HasFDerivAt (fun x : Boltzmann.Position d ↦ (f s (x, z.2)).toReal)
        (L.comp (ContinuousLinearMap.inr ℝ ℝ (Boltzmann.Position d))) z.1 := by
    simpa only [Function.comp_def, paperDensityAtFixedVelocity] using
      derivative.comp z.1 (hasFDerivAt_prodMk_right s z.1)
  rw [paperTransportDifferential, timeDerivative.deriv,
    inner_gradient_right, spaceDerivative.fderiv]
  change L (1, 0) + L (0, z.2) = L (1, z.2)
  rw [← map_add]
  congr 1
  simp

/-- On a nondegenerate closed interval, the characteristic equation is
equivalent to the displayed differential expression when the joint derivative
exists. Its existence is a visible bridge hypothesis, not an added solution field. -/
theorem paperCharacteristicEquation_iff_transportDifferential
    (T : ℝ) (hT : 0 < T) (f : TimeDependentDensity d)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
    (w : Boltzmann.PhasePoint d) (q : ℝ)
    (L : (ℝ × Boltzmann.Position d) →L[ℝ] ℝ)
    (derivative : HasFDerivAt (paperDensityAtFixedVelocity f w.2) L
      (s, (freeTransport s w).1)) :
    HasDerivWithinAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
        q (paperSolutionTimeInterval T) s ↔
      paperTransportDifferential f s (freeTransport s w) = q := by
  have chain :
      HasDerivWithinAt (fun r : ℝ ↦ (f r (freeTransport r w)).toReal)
        (L (1, w.2)) (paperSolutionTimeInterval T) s :=
    (paperDensity_characteristic_hasDerivAt f s w L derivative).hasDerivWithinAt
  have unique : UniqueDiffWithinAt ℝ (paperSolutionTimeInterval T) s :=
    uniqueDiffOn_Icc hT s hs
  rw [paperTransportDifferential_eq_jointDerivative f s (freeTransport s w)
    L derivative]
  constructor
  · intro equation
    exact (chain.derivWithin unique).symm.trans (equation.derivWithin unique)
  · intro equation
    exact equation ▸ chain

/-- The interval solution implies equation (1.13)'s displayed differential
form wherever the explicit joint derivative required for the chain rule exists. -/
theorem IntervalClassicalBoltzmannSolution.transportDifferential_eq_collision
    {T : ℝ} {initial : NonnegativePhaseDensity d} {f : TimeDependentDensity d}
    (solution : IntervalClassicalBoltzmannSolution T initial f) (hT : 0 < T)
    (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T)
    (w : Boltzmann.PhasePoint d)
    (L : (ℝ × Boltzmann.Position d) →L[ℝ] ℝ)
    (derivative : HasFDerivAt (paperDensityAtFixedVelocity f w.2) L
      (s, (freeTransport s w).1)) :
    paperTransportDifferential f s (freeTransport s w) =
      collisionOperator (f s) (freeTransport s w).1 (freeTransport s w).2
        (solution.collision_finite s hs (freeTransport s w)) :=
  (paperCharacteristicEquation_iff_transportDifferential T hT f s hs w _
    L derivative).mp (solution.characteristic_deriv w s hs)

end

end Boltzmann.Kinetic
