module

public import Boltzmann.Main.Section14FixedTopNoTwoZeroClasses
public import Boltzmann.Main.Proposition61ClassRateHeads
public import Boltzmann.Estimates.Section14TErrorZeroClassRate

/-!
# The per-representative (14.28) core for `rho > 0`

Locked arXiv:2408.07818v3, Section 14.3 (printed pp. 175--177): Points 1--5, the
sub-leading bound (14.28), the cutting property (14.30) and the error case
"If `rho(M') > 0` ...".

`Section14ExactTClassRateCore` states (14.28) for ANY exact `T` representative
`M` of a physical layer's `T` parameters with NoTwo and `rho(M) > 0`: its
single-root class mass (`Section14TErrorZeroClassRate.singleRootClassMass`, with
the exact-`T` root certificates) has Bol^{beta_ell} norm at most
`|log eps|^{K(1+rho)} (C Delta^{1/9})^n eps^{upsilon g}` at the fixed layer width
`Delta = T / L`, for an integer good count `g ≥ 1` with `rho ≤ 10 Gamma g`.

The core is stated per representative, not per class, so that one proof serves
two consumers:
* the covered sub-leading classes: their supported representatives are exact `T`
  representatives (`coveredSubleadingClass_exactT`);
* the sources of the `T^err` generations: every generation carries its exact `T`
  source (`ExactDefinition320TErrorGeneration.source_isExactT`), so the
  positive-`rho` error classes reach the core through the deletion comparison
  without any isomorphism invariance of class masses.

## What is proved

* `coveredSubleadingClassMass_eq_singleRootClassMass`: for a supported
  representative, the single-root class mass with the exact-`T` certificates is
  the covered class mass.
* `coveredSubleadingClassRate_of_exactTCore`: the core gives the frozen head
  `CoveredSubleadingClassRate` (a NoTwo violation has zero mass at every root
  phase, `coveredSubleadingClass_rate_of_not_noTwo`).

## Nonclaims

`Section14ExactTClassRateCore` is NOT proved here; it is the open producer
obligation of node B5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main

open Classical MeasureTheory
open Boltzmann.Kinetic Boltzmann.Estimates Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Section14ActualCompletePointwiseCoveredNativeRecursion
open Boltzmann.Estimates.BlueprintActualCoveredNativeLayerRecursion
open Boltzmann.Estimates.Section14TErrorZeroClassRate
open RetainedFixedTopDisintegration MixedFixedRootCompositionTopFixed
open scoped ENNReal NNReal

noncomputable section

/-- **The per-representative (14.28) core for `rho > 0`.** Under the contextual
hypotheses of the frozen heads, every exact `T` representative `M` of the layer
`ell` `T` parameters with NoTwo and `rho(M) > 0` has an integer good count
`g ≥ 1` with `rho ≤ 10 Gamma g` such that the Bol^{beta_ell} norm of its
single-root class mass (exact-`T` root certificates) is at most
`|log eps|^{K(1+rho)} (C Delta^{1/9})^n eps^{upsilon g}`, `Delta = T / L`. -/
def Section14ExactTClassRateCore (d Gamma : ℕ) (hd : 2 ≤ d) (T beta A B0 : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
      ∀ (two : ∀ ell, 1 ≤ ell → ell ≤ p.L → 2 ≤ p.Lambda ell)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (q : TimeDependentDensity d),
        TheoremOneClassicalInitialRegularity beta B0 f0 →
        FiniteIntervalClassicalBoltzmannSolution T f0 q →
        (∀ t ∈ paperSolutionTimeInterval T, BolNormBounded beta (q t)
          (theoremOneSpatialEssentialDensityCoefficient beta T A B0 d).toReal) →
        ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L),
          ActualCoveredProposition61Before p hd two f0 finite beta q ell →
          ∀ (M : LabeledMolecule)
            (member : MoleculeData.ExactIsTRepresentative
              (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) M)
            (hasAtom : Nonempty M.data.incidence.Atom),
            M.data.incidence.NoTwoOvSegments →
            0 < coveredMoleculeRho M →
            ∃ good : ℕ, 1 ≤ good ∧ coveredMoleculeRho M ≤ 10 * Gamma * good ∧
              Kinetic.bolNorm (Boltzmann.layerBeta p.L beta ell)
                (singleRootClassMass M member.2.2.2.1 (section14_exact_T_connected member) hasAtom
                  p.epsilon p.tau
                  (actualCompletePointwiseCoveredNativeLayerFactors p hd two f0 finite (ell - 1)).1) ≤
                ENNReal.ofReal (coveredClassRate d C (K L) p.epsilon (T / (L.1 : ℝ))
                  M.data.incidence.atomCount (coveredMoleculeRho M) good)

/-- For a supported representative of a covered `T` class, the single-root
class mass with the exact-`T` certificates is the covered class mass: the root
certificates are proofs, and the exact `T` layer bound `ellHi = ell` identifies
the two root charts. -/
theorem coveredSubleadingClassMass_eq_singleRootClassMass {d : ℕ} (p : Proposition325Parameters)
    (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L)
    (cls : Definition511T ⟨p.Lambda ell, p.Gamma⟩ ell)
    (supported : (Quotient.out cls).1.data.IsFull ∧
      (Quotient.out cls).1.data.incidence.linkCount = 0)
    (hasAtom : Nonempty (Quotient.out cls).1.data.incidence.Atom)
    (member : MoleculeData.ExactIsTRepresentative
      (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩) (Quotient.out cls).1)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) :
    coveredSubleadingClassMass ⟨p.Lambda ell, p.Gamma⟩ ell cls supported hasAtom epsilon tau g =
      singleRootClassMass (Quotient.out cls).1 member.2.2.2.1 (section14_exact_T_connected member)
        hasAtom epsilon tau g := by
  funext phase
  have top : (Quotient.out cls).1.data.layers.bounds.ellHi = ell := member.2.1
  have topCast : (((Quotient.out cls).1.data.layers.bounds.ellHi : ℕ) : ℝ) = (ell : ℝ) := by
    exact_mod_cast top
  rw [coveredSubleadingClassMass_eq_exactT ⟨p.Lambda ell, p.Gamma⟩ ell cls supported hasAtom member
    epsilon tau g phase]
  unfold singleRootClassMass
  simp only [topCast]

/-- **The core gives the frozen sub-leading head.** A NoTwo violation has zero
mass at every root phase; otherwise the supported representative is an exact
`T` representative and the core applies to it. -/
theorem coveredSubleadingClassRate_of_exactTCore {d Gamma : ℕ} {hd : 2 ≤ d} {T beta A B0 : ℝ}
    (positiveGamma : 1 ≤ Gamma) (core : Section14ExactTClassRateCore d Gamma hd T beta A B0) :
    CoveredSubleadingClassRate d Gamma hd T beta A B0 := by
  obtain ⟨C, positiveC, L1, positiveL1, K, nonnegativeK, epsilon1, positiveEpsilon1, rate⟩ := core
  refine ⟨C, positiveC, L1, positiveL1, K, nonnegativeK, epsilon1, positiveEpsilon1, ?_⟩
  intro L p compatible layers sameGamma small horizon two f0 finite q regular solution standing
    ell positive bounded before cls supported hasAtom positiveRho
  by_cases noTwo : (Quotient.out cls).1.data.incidence.NoTwoOvSegments
  · have member := coveredSubleadingClass_exactT p ell positive bounded cls supported
    obtain ⟨good, goodOne, rhoBound, bound⟩ := rate L p compatible layers sameGamma small horizon
      two f0 finite q regular solution standing ell positive bounded before (Quotient.out cls).1
      member hasAtom noTwo positiveRho
    refine ⟨good, goodOne, rhoBound, ?_⟩
    rw [coveredSubleadingClassMass_eq_singleRootClassMass p ell positive bounded cls supported
      hasAtom member]
    exact bound
  · exact coveredSubleadingClass_rate_of_not_noTwo hd Gamma positiveGamma _ ell cls supported
      hasAtom p.epsilon_positive p.tau _ noTwo positiveRho _ _ _ _

end

end Boltzmann.Main
