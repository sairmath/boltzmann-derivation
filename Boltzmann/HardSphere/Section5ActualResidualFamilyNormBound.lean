module

public import Boltzmann.HardSphere.Section5ActualResidualSupportedBound
public import Boltzmann.HardSphere.Section5SupportedClassEpsilonCoefficient

/-!
# The actual second-error estimate with a finite residual-family norm

The common norm is the actual maximum of the original residual L1 integrals
over particle counts from zero through the paper budget. Every supported
class is proved to lie in this range. The supported literal class estimate,
the proved class counts, and the fixed-scale small-epsilon absorber then give
the coefficient in (5.46) for this finite-family norm.

No comparison with a fixed-root-count residual norm is asserted. In
particular, the residual at a class's own particle count is never replaced
by its value at the output root count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualFamilyNormBound

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Section5ActualErrorSplit Section5ActualResidualSupportedBound
open Section5SupportedClassEpsilonCoefficient
open Boltzmann.HardSphere.Section5ActualResidualSupportCount
open scoped BigOperators

noncomputable section

/-- The actual finite maximum of the original residual L1 integrals for
all particle counts `0 ≤ p ≤ P`, including the zero-particle sector. -/
def actualResidualFamilyL1Max {d : ℕ} (P : ℕ)
    (residual : ∀ N, Configuration d N → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (P + 1))).sup'
    ⟨⟨0, Nat.zero_lt_succ P⟩, Finset.mem_univ _⟩
    (fun p => ∫ initial : Configuration d p.1, |residual p.1 initial|)

private theorem integral_le_familyMax {d P p : ℕ}
    (residual : ∀ N, Configuration d N → ℝ) (bounded : p ≤ P) :
    (∫ initial : Configuration d p, |residual p initial|) ≤
      actualResidualFamilyL1Max P residual := by
  let index : Fin (P + 1) := ⟨p, Nat.lt_succ_of_le bounded⟩
  exact Finset.le_sup'
    (fun q : Fin (P + 1) => ∫ initial : Configuration d q.1, |residual q.1 initial|)
    (Finset.mem_univ index)

private theorem familyMax_nonnegative {d : ℕ} (P : ℕ)
    (residual : ∀ N, Configuration d N → ℝ) :
    0 ≤ actualResidualFamilyL1Max P residual :=
  (integral_nonneg (fun initial : Configuration d 0 => abs_nonneg (residual 0 initial))).trans
    (integral_le_familyMax residual (Nat.zero_le P))

private theorem regular_particle_bound
    {caps : Definition57Parameters} {ell s A : ℕ} (rootBound : s ≤ A)
    (cls : Definition511F caps ell s) :
    definition537Definition511FParticleCount cls ≤ caps.Lambda ^ 2 * A := by
  refine Quotient.inductionOn cls ?_
  intro representative
  change representative.1.data.incidence.particleLineNumber ≤ caps.Lambda ^ 2 * A
  have original := definition57ExactFAtRoot_particleLineNumber_le
    ((definition57ExactFAtRootIccEquiv caps ell s).symm representative)
  have strict : representative.1.data.incidence.particleLineNumber ≤
      s * (caps.Lambda - 1) * caps.Lambda := by
    simpa [definition57ExactFAtRootIccEquiv] using original
  calc
    _ ≤ s * (caps.Lambda - 1) * caps.Lambda := strict
    _ ≤ A * caps.Lambda * caps.Lambda :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul rootBound (Nat.sub_le _ _))
    _ = caps.Lambda ^ 2 * A := by ring

private theorem finite_class_sum_bound
    {d s P : ℕ} {α : Type*} [Fintype α]
    {epsilon : ℝ} (positive : 0 < epsilon) (atMostOne : epsilon ≤ 1)
    (residual : ∀ N, Configuration d N → ℝ)
    (particles : α → ℕ) (bounded : ∀ cls, particles cls ≤ P) :
    (∑ cls : α,
      epsilon ^ (-(((d - 1) * (particles cls - s) : ℕ) : ℤ)) *
        ∫ initial : Configuration d (particles cls), |residual (particles cls) initial|) ≤
      (Fintype.card α : ℝ) *
        (epsilon ^ (-(((d - 1) * P : ℕ) : ℤ)) * actualResidualFamilyL1Max P residual) := by
  have each (cls : α) :
      epsilon ^ (-(((d - 1) * (particles cls - s) : ℕ) : ℤ)) *
          (∫ initial : Configuration d (particles cls), |residual (particles cls) initial|) ≤
        epsilon ^ (-(((d - 1) * P : ℕ) : ℤ)) * actualResidualFamilyL1Max P residual := by
    have countBound : (d - 1) * (particles cls - s) ≤ (d - 1) * P :=
      Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (bounded cls))
    have exponentBound : -(((d - 1) * P : ℕ) : ℤ) ≤
        -(((d - 1) * (particles cls - s) : ℕ) : ℤ) := by
      exact neg_le_neg (by exact_mod_cast countBound)
    have weightBound := zpow_le_zpow_right_of_le_one₀ positive atMostOne exponentBound
    exact mul_le_mul weightBound (integral_le_familyMax residual (bounded cls))
      (integral_nonneg (fun _ => abs_nonneg _)) (zpow_pos positive _).le
  calc
    _ ≤ ∑ _cls : α,
        epsilon ^ (-(((d - 1) * P : ℕ) : ℤ)) * actualResidualFamilyL1Max P residual :=
      Finset.sum_le_sum (fun cls _ => each cls)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Fix dimension, layer count and recollision cap before the threshold.
For every matching later parameter block, the unchanged second error obeys
the exact doubled epsilon exponent against the actual finite-family L1
maximum. The existing operator's `two` premise is retained; no residual
norm, class-count bound or target coefficient is supplied by the caller. -/
theorem exists_pos_actualNextErrorTwo_familyL1_bound
    (d L Gamma : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ ell : ℕ, ell ≤ parameters.L → ∀ s : ℕ, s ≤ parameters.A ell →
        ∀ (two : 2 ≤ parameters.Lambda ell) (f0 : OneParticleProbabilityDensity d),
          (∀ point, f0 point ≠ ⊤) →
          ∀ residual : (∀ N, Configuration d N → ℝ),
            (∀ N, Integrable (residual N)) →
            let caps : Definition57Parameters := ⟨parameters.Lambda ell, parameters.Gamma⟩
            let P := parameters.Lambda ell ^ 2 * parameters.A ell
            Integrable (actualNextErrorTwo (parameters := caps) (ell := ell) (s := s)
              two hd parameters.epsilon_positive parameters.tau residual) ∧
              (∫ head : Configuration d s,
                |actualNextErrorTwo (parameters := caps) (ell := ell)
                  two hd parameters.epsilon_positive parameters.tau residual head|) ≤
                parameters.epsilon ^ (-((2 * (d - 1) * P : ℕ) : ℤ)) *
                  actualResidualFamilyL1Max P residual := by
  obtain ⟨epsilon0, thresholdPositive, absorb⟩ :=
    exists_pos_supportedClassEpsilonCoefficient d L Gamma hd
  refine ⟨epsilon0, thresholdPositive, ?_⟩
  intro parameters dimension layers gamma small ell layerBound s rootBound
    two f0 finite residual inputL1
  let caps : Definition57Parameters := ⟨parameters.Lambda ell, parameters.Gamma⟩
  let P := parameters.Lambda ell ^ 2 * parameters.A ell
  let B := 5 * (parameters.Gamma + 2) * (P + 1)
  let C := (P + 1) * (B + 1) ^ (8 * B + 4)
  let W := parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ))
  let R := actualResidualFamilyL1Max P residual
  have regularCount := actualRegularResidualSupport_card_le
    (parameters := caps) (ell := ell) (parameters.A ell) rootBound
  have errorCount := actualErrorResidualSupport_card_le
    (parameters := caps) (ell := ell) (parameters.A ell) rootBound
  letI : Finite (ActualRegularResidualSupport caps ell s) := regularCount.1
  letI : Finite (ActualErrorResidualSupport caps ell s) := errorCount.1
  letI : Fintype (ActualRegularResidualSupport caps ell s) := Fintype.ofFinite _
  letI : Fintype (ActualErrorResidualSupport caps ell s) := Fintype.ofFinite _
  have regularCard : Nat.card (ActualRegularResidualSupport caps ell s) ≤ C := regularCount.2
  have errorCard : Nat.card (ActualErrorResidualSupport caps ell s) ≤ C := errorCount.2
  have regularCardReal : (Fintype.card (ActualRegularResidualSupport caps ell s) : ℝ) ≤ (C : ℝ) := by
    rw [Nat.card_eq_fintype_card] at regularCard
    exact_mod_cast regularCard
  have errorCardReal : (Fintype.card (ActualErrorResidualSupport caps ell s) : ℝ) ≤ (C : ℝ) := by
    rw [Nat.card_eq_fintype_card] at errorCard
    exact_mod_cast errorCard
  have bothCards : (Fintype.card (ActualRegularResidualSupport caps ell s) : ℝ) +
      (Fintype.card (ActualErrorResidualSupport caps ell s) : ℝ) ≤ ((2 * C : ℕ) : ℝ) := by
    push_cast
    linarith
  have regularParticles (cls : ActualRegularResidualSupport caps ell s) :
      definition537Definition511FParticleCount cls.1 ≤ P :=
    regular_particle_bound rootBound cls.1
  have errorParticles (cls : ActualErrorResidualSupport caps ell s) :
      definition537Definition511FErrorParticleCount cls.1 ≤ P := by
    have original := definition537Definition511FErrorParticleCount_le cls.1
    calc
      _ ≤ s * caps.Lambda * caps.Lambda := original
      _ ≤ parameters.A ell * caps.Lambda * caps.Lambda :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rootBound)
      _ = P := by dsimp [P, caps]; ring
  have regularSum := finite_class_sum_bound (s := s) (P := P)
    parameters.epsilon_positive parameters.epsilon_lt_one.le residual
    (fun cls : ActualRegularResidualSupport caps ell s => definition537Definition511FParticleCount cls.1)
    regularParticles
  have errorSum := finite_class_sum_bound (s := s) (P := P)
    parameters.epsilon_positive parameters.epsilon_lt_one.le residual
    (fun cls : ActualErrorResidualSupport caps ell s => definition537Definition511FErrorParticleCount cls.1)
    errorParticles
  have scalar : ((2 * C : ℕ) : ℝ) ≤ W := by
    have bound := absorb parameters dimension layers gamma small ell layerBound
    have powerRead : parameters.epsilon ^ (-(((d - 1 : ℕ) : ℝ) * (P : ℝ))) = W := by
      dsimp [W]
      rw [← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    change ((2 * (P + 1) * (B + 1) ^ (8 * B + 4) : ℕ) : ℝ) ≤
      parameters.epsilon ^ (-(((d - 1 : ℕ) : ℝ) * (P : ℝ))) at bound
    rw [powerRead] at bound
    simpa only [C, Nat.mul_assoc] using bound
  have weightNonnegative : 0 ≤ W := (zpow_pos parameters.epsilon_positive _).le
  have normNonnegative : 0 ≤ R := familyMax_nonnegative P residual
  have weightSquare : W * W = parameters.epsilon ^ (-((2 * (d - 1) * P : ℕ) : ℤ)) := by
    dsimp [W]
    rw [← zpow_add₀ parameters.epsilon_positive.ne']
    congr 1
    ring
  have supported := actualNextErrorTwo_supported_L1_bound
    (parameters := caps) (ell := ell) (s := s) two hd
    parameters.epsilon_positive parameters.tau f0 finite residual inputL1
  refine ⟨supported.1, supported.2.trans ?_⟩
  simp only [tsum_fintype]
  calc
    _ ≤ (Fintype.card (ActualRegularResidualSupport caps ell s) : ℝ) * (W * R) +
        (Fintype.card (ActualErrorResidualSupport caps ell s) : ℝ) * (W * R) :=
      add_le_add regularSum errorSum
    _ = ((Fintype.card (ActualRegularResidualSupport caps ell s) : ℝ) +
        (Fintype.card (ActualErrorResidualSupport caps ell s) : ℝ)) * (W * R) := by ring
    _ ≤ ((2 * C : ℕ) : ℝ) * (W * R) :=
      mul_le_mul_of_nonneg_right bothCards (mul_nonneg weightNonnegative normNonnegative)
    _ ≤ W * (W * R) :=
      mul_le_mul_of_nonneg_right scalar (mul_nonneg weightNonnegative normNonnegative)
    _ = parameters.epsilon ^ (-((2 * (d - 1) * P : ℕ) : ℤ)) * R := by
      rw [← mul_assoc, weightSquare]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualResidualFamilyNormBound
