module

public import Boltzmann.HardSphere.Section5ActualRetainedComplementIntegral

/-!
# Original complete regular quotient terms after complementary integration

The full retained-class representative has exactly the original complementary
particle set. Specialize the proved actual Penrose marginal without changing
its placement, chronological weight, AL-prime factors or input density.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section
local instance fullRegularIntegralComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

/-- Every complete original regular term has precisely its native retained
Penrose operator of the original marginal after integrating out the complement. -/
theorem ae_fullRegularRetainedTerm_complementIntegral
    {d N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
    (density : Definition51FullConfiguration d N → ℝ) (inputL1 : Integrable density volume) :
    let split := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained)
    let M := retainedCanonicalOneLayer split
    let chart := canonicalProductCoordinates M (retainedCanonical_labelBounds split) d
    ∀ᵐ output : Configuration d M.molecule.data.incidence.lineCount ∂volume,
      (∫ complement : Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule),
        fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
          (chart.symm (output, complement))) =
      phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split)
        Identity.equivFin hd positive tau initial tau.1)
        (fun initial => retainedNativePenroseWeight hd positive tau split
          (fullRegularRetainedPair_regular (s_le_N := fits) two retained) initial *
          ∫ complement : Definition51ComplementConfiguration d
            (definition510Equation517LabeledMoleculeParticleSubset N M.molecule),
            density (chart.symm (initial, complement))) output := by
  dsimp only
  have result := ae_retainedComplementOperator_integral hd positive tau
    (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained))
    (fullRegularRetainedPair_regular (s_le_N := fits) two retained) density inputL1
  simpa only [fullRegularRetainedComplementTerm_eq, discardedCanonical_particleSet_eq_complement] using result

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
