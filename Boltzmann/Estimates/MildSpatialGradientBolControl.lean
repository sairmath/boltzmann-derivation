module

public import Boltzmann.Estimates.MildSpatialIncrementPropagation
public import Boltzmann.Estimates.CoordinateQuotientBolControl
public import Boltzmann.Estimates.TotalizedSpatialGradientBolBound
public import Boltzmann.Estimates.InitialLocalIncrementNorm

/-!
# Ordinary gradient Bol control for the same specified mild density

Source: locked arXiv:2408.07818v3, complete printed pages 5--7 and
188--189, the literal ordinary norm (1.15), JOINT initial bound (1.17),
and the gradient bound in (A.5). The actual spatial increment estimate
is normalized at the genuine positive coordinate radii. The proved
closed-cell/all-velocity Fatou theorem then bounds the literal gradient,
with the explicit dimension factor retained.

The first theorem is honestly totalized: it does not prove spatial
differentiability from a numerical value of mathlib's gradient. The
second theorem discharges the INITIAL increment modulus from the original
local mean-value/lattice estimate at radius one. It additionally consumes
a SPECIFIED, genuine every-point derivative field for the SAME q. This
gives actual HasGradientAt everywhere, exact Riesz/CLM and pointwise norm
identities, and finite ordinary bounds for BOTH that derivative field and
the literal gradient. No derivative-continuity premise is required.

The schedule beta0-c*t, horizon, density, original cells and Gaussian
coefficient remain unchanged. The finite ordinary DENSITY norm is still
an explicit generic input, already available for the actual constructed
solution; no constructor or new witness is introduced here. No evolving
increment/gradient norm, desired quotient bound or time-integrability
premise is added. This is not global continuation or identification with
a separately given solution class.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open Boltzmann.Estimates Boltzmann.Statistical MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Actual small-shift propagation gives uniform finite ordinary control
of the SAME q's literal TOTALIZED spatial gradient. Differentiability at
every point is not asserted by this first theorem. -/
theorem IntervalMildBoltzmannSolution.bolNorm_totalized_spatialGradient_le_of_initial_modulus
    {d : ℕ} {T b c beta0 : ℝ} {C M G : ℝ≥0∞}
    {initial : NonnegativePhaseDensity d} {q : TimeDependentDensity d}
    (mild : IntervalMildBoltzmannSolution T initial q)
    (hT : 0 < T) (hb : 0 < b) (hc : 0 < c) (hbase : b ≤ beta0-c*T)
    (hcover : LatticeBallsCover d) (hC : C ≠ ⊤) (hM : M ≠ ⊤) (hG : G ≠ ⊤)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (hspatial : ∀ s ∈ paperSolutionTimeInterval T, ∀ v : Velocity d,
      Continuous (fun x : Position d => (q s (x,v)).toReal))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      q s z ≤ C * ENNReal.ofReal (Real.exp (-(beta0-c*s)*‖z.2‖^2)))
    (hnorm : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (beta0-c*s) (q s) ≤ M)
    (initialModulus : ∀ h : Position d, ‖h‖ ≤ 1 →
      bolNorm beta0 (fun z : PhasePoint d =>
        ENNReal.ofReal |spatialDensityIncrement initial h z.1 z.2|) ≤
          ENNReal.ofReal ‖h‖ * G) :
    let F := 1 + ENNReal.ofReal (Real.exp (c/(8*T))) *
      dyadicBolLocalizationCoefficient (c/(8*T)) d
    let K := spatialIncrementBolCollisionCoefficient b c T C d
    let L := ENNReal.ofReal
      (2*(F*G).toReal*Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T))
    ∀ t ∈ Icc 0 T,
      bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≤ (d : ℝ≥0∞)*L ∧
      bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≠ ⊤ := by
  dsimp only
  let F := 1 + ENNReal.ofReal (Real.exp (c/(8*T))) *
    dyadicBolLocalizationCoefficient (c/(8*T)) d
  let K := spatialIncrementBolCollisionCoefficient b c T C d
  let L := ENNReal.ofReal
    (2*(F*G).toReal*Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T))
  have hinc := mild.bolNorm_spatialDensityIncrement_le_of_initial_modulus
    (d := d) (T := T) (b := b) (c := c) (beta0 := beta0)
    (C := C) (M := M) (G := G) (initial := initial) (q := q)
    hT hb hc hbase hcover hC hM hG hq hspatial hchar source hnorm initialModulus
  intro t ht
  have hquot (i : Fin d) (n : ℕ) :
      bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal
        |spatialCoordinateDifferenceQuotient (fun z : PhasePoint d => (q t z).toReal) i n z|) ≤ L :=
    bolNorm_spatialCoordinateDifferenceQuotient_le_of_smallShift_bound
      (d := d) (beta := beta0-c*t) (B := L)
      (fun z : PhasePoint d => (q t z).toReal) (fun h hh => (hinc h hh t ht).1) i n
  have hbound := bolNorm_totalized_spatialGradient_le_dim_mul_of_quotient_bound
    (d := d) (beta := beta0-c*t) (F := fun z : PhasePoint d => (q t z).toReal) (B := L) hquot
  have hfinite := bolNorm_totalized_spatialGradient_ne_top_of_quotient_bound
    (d := d) (beta := beta0-c*t) (F := fun z : PhasePoint d => (q t z).toReal) (B := L)
    ENNReal.ofReal_ne_top hquot
  exact ⟨hbound, hfinite⟩

/-- The ORIGINAL joint initial regularity supplies the initial modulus.
An explicit genuine same-q derivative witness upgrades the gradient bound
to EVERY point and gives exact CLM/gradient representation and norm bounds.
Spatial continuity of q is derived from that witness, not added separately. -/
theorem IntervalMildBoltzmannSolution.bolNorm_genuine_spatialGradient_le_of_initial_regularity
    {d : ℕ} {T b c beta0 beta B₀ : ℝ} {C M : ℝ≥0∞}
    (f₀ : OneParticleProbabilityDensity d) {q : TimeDependentDensity d}
    (mild : IntervalMildBoltzmannSolution T f₀ q)
    (hT : 0 < T) (hb : 0 < b) (hc : 0 < c) (hbase : b ≤ beta0-c*T)
    (hcover : LatticeBallsCover d) (hC : C ≠ ⊤) (hM : M ≠ ⊤)
    (regularity : TheoremOneClassicalInitialRegularity beta B₀ f₀)
    (hbeta0 : beta0 ≤ 2*beta)
    (hq : ∀ s ∈ paperSolutionTimeInterval T, Measurable (q s))
    (hchar : ∀ w : PhasePoint d,
      ContinuousOn (fun s : ℝ => (q s (freeTransport s w)).toReal)
        (paperSolutionTimeInterval T))
    (source : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      q s z ≤ C * ENNReal.ofReal (Real.exp (-(beta0-c*s)*‖z.2‖^2)))
    (hnorm : ∀ s ∈ paperSolutionTimeInterval T, bolNorm (beta0-c*s) (q s) ≤ M)
    (D : ℝ → PhasePoint d → Position d →L[ℝ] ℝ)
    (hD : ∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
      HasFDerivAt (fun x : Position d => (q s (x,z.2)).toReal) (D s z) z.1) :
    let F := 1 + ENNReal.ofReal (Real.exp (c/(8*T))) *
      dyadicBolLocalizationCoefficient (c/(8*T)) d
    let K := spatialIncrementBolCollisionCoefficient b c T C d
    let G := (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
      ENNReal.ofReal B₀
    let L := ENNReal.ofReal
      (2*(F*G).toReal*Real.exp ((1+2*K.toReal*Real.sqrt Real.pi)^2*T))
    ∀ t ∈ Icc 0 T,
      (bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≤ (d : ℝ≥0∞)*L ∧
       bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) ≠ ⊤) ∧
      (bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal ‖D t z‖) ≤ (d : ℝ≥0∞)*L ∧
       bolNorm (beta0-c*t) (fun z : PhasePoint d => ENNReal.ofReal ‖D t z‖) ≠ ⊤) ∧
      (∀ z : PhasePoint d,
        HasGradientAt (fun x : Position d => (q t (x,z.2)).toReal)
          (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) z.1 ∧
        (InnerProductSpace.toDual ℝ (Position d))
          (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) = D t z ∧
        ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖ = ‖D t z‖) := by
  dsimp only
  let G : ℝ≥0∞ := (Nat.card {j : Fin d → ℤ // ‖latticePosition j‖ ≤ 1 + 2 * ((d : ℝ) + 1)} : ℝ≥0∞) *
    ENNReal.ofReal B₀
  have hG : G ≠ ⊤ := ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have initialModulus (h : Position d) (hh : ‖h‖ ≤ 1) :
      bolNorm beta0 (fun z : PhasePoint d =>
        ENNReal.ofReal |spatialDensityIncrement f₀ h z.1 z.2|) ≤ ENNReal.ofReal ‖h‖ * G := by
    simpa only [G, mul_assoc] using
      regularity.bolNorm_spatialDensityIncrement_le_card_mul_norm hcover hbeta0 h hh
  have hspatial (s : ℝ) (hs : s ∈ paperSolutionTimeInterval T) (v : Velocity d) :
      Continuous (fun x : Position d => (q s (x,v)).toReal) :=
    continuous_iff_continuousAt.mpr (fun x => (hD s hs (x,v)).continuousAt)
  have htotal := mild.bolNorm_totalized_spatialGradient_le_of_initial_modulus
    (d := d) (T := T) (b := b) (c := c) (beta0 := beta0) (C := C) (M := M) (G := G)
    (initial := f₀) (q := q)
    hT hb hc hbase hcover hC hM hG hq hspatial hchar source hnorm initialModulus
  intro t ht
  have hpoint (z : PhasePoint d) :
      HasGradientAt (fun x : Position d => (q t (x,z.2)).toReal)
        (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) z.1 ∧
      (InnerProductSpace.toDual ℝ (Position d))
        (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) = D t z ∧
      ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖ = ‖D t z‖ := by
    have heq : (InnerProductSpace.toDual ℝ (Position d))
        (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1) = D t z := by
      rw [toDual_gradient, (hD t ht z).fderiv]
    refine ⟨(hD t ht z).differentiableAt.hasGradientAt, heq, ?_⟩
    simpa only [heq] using
      ((InnerProductSpace.toDual ℝ (Position d)).norm_map
        (gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1)).symm
  have heqnorm : (fun z : PhasePoint d => ENNReal.ofReal ‖D t z‖) =
      (fun z : PhasePoint d => ENNReal.ofReal
        ‖gradient (fun x : Position d => (q t (x,z.2)).toReal) z.1‖) := by
    funext z
    exact congrArg ENNReal.ofReal (hpoint z).2.2.symm
  refine ⟨htotal t ht, ?_, hpoint⟩
  simpa only [heqnorm] using htotal t ht

end

end Boltzmann.Kinetic
