module

public import Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
public import Boltzmann.HardSphere.Section5ActualResidualFamilyNormBound

/-!
# The previous-layer part of the actual equation-(3.20) source

The original orbit sum reads the previous residual at each top molecule's
own particle number. The top clause places every such number below
`3 * Lambda_ell`, exactly the finite family range in corrected (3.20).
The genuine orbit and epsilon coefficient are left explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualTruncationPreviousResidualFamilyBound

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualResidualFamilyIteration (actualLayerResidualFamily)
open Section5ActualResidualFamilyNormBound (actualResidualFamilyL1Max)
open Section6ActualPositiveLayerTruncationPhysicalCover (actualSourceTopClass)
open Section6ActualPositiveLayerTruncationClassReadback (topLineAutomorphismGroup)
open Section6ActualFullTruncationClassReadback (actualFullTruncationPreviousResidualLayerMass)
open scoped NNReal ENNReal BigOperators

noncomputable section

def nextLayer (parameters : Proposition325Parameters)
    (prior : Fin parameters.L) : PositiveCumulantLayerIndex parameters.L :=
  ⟨prior.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- The exact orbit/epsilon coefficient left by the original top-class
readback. The first layer has no previous residual. -/
def actualPreviousResidualOrbitCoefficient
    {d : ℕ} (parameters : Proposition325Parameters) (s : ℕ)
    (prior : Fin parameters.L) : ℝ≥0∞ :=
  if prior.1 = 0 then 0 else
    ∑' fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextLayer parameters prior)) s,
      (Nat.card (topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule) : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (associatedIntegralEpsilonFactor d
          (Quotient.out fiber.1).1.molecule.data parameters.epsilon)

theorem fiber_particleCount_le_threeLambda
    {d : ℕ} (parameters : Proposition325Parameters)
    (s : ℕ) (prior : Fin parameters.L)
    (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextLayer parameters prior)) s) :
    (Quotient.out fiber.1).1.molecule.data.incidence.lineCount ≤
      3 * parameters.Lambda (prior.1 + 1) := by
  let M : Definition57OneLayerMolecule (prior.1 + 1) := (Quotient.out fiber.1).1
  have topClause : Definition320TruncationTopClause
      (parameters.fParameters (nextLayer parameters prior))
      M.molecule.data M.molecule.wellFormed := (Quotient.out fiber.1).2.2.2.1
  have lines := topClause.2.2.1
  have topLines : M.molecule.data.layers.linesOccurringAt
      M.molecule.data.layers.bounds.top = Finset.univ := by
    ext line
    simp only [Finset.mem_univ, iff_true]
    exact definition57320_line_mem_top M.isSingleLayerAt line
  rw [topLines] at lines
  simp only [Finset.card_univ, Identity.card] at lines
  change M.molecule.data.incidence.lineCount ≤
    3 * parameters.Lambda (prior.1 + 1) at lines
  exact lines

/-- Every genuine previous residual orbit is controlled by the finite-sector
L1 maximum over exactly `q ≤ 3 * Lambda_ell`. The coefficient
contains exactly the published inverse automorphism cardinal and associated
epsilon prefactor. -/
theorem actualPreviousResidualLayerMass_le_orbitCoefficient_mul_familyMax
    {d : ℕ} (parameters : Proposition325Parameters)
    (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (s : ℕ) (prior : Fin parameters.L) :
    actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior ≤
      actualPreviousResidualOrbitCoefficient (d := d) parameters s prior *
        ENNReal.ofReal (actualResidualFamilyL1Max
          (3 * parameters.Lambda (prior.1 + 1))
          (actualLayerResidualFamily parameters hd two f0 prior.1)) := by
  by_cases initial : prior.1 = 0
  · simp [actualFullTruncationPreviousResidualLayerMass,
      actualPreviousResidualOrbitCoefficient, initial]
  · simp only [actualFullTruncationPreviousResidualLayerMass,
      actualPreviousResidualOrbitCoefficient, ite_eq_right initial]
    have each (fiber : actualSourceTopClass d parameters.epsilon parameters.tau
        (parameters.fParameters (nextLayer parameters prior)) s) :
        (∫ current : Configuration d
            (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
          |actualLayerResidualFamily parameters hd two f0 prior.1
            (Quotient.out fiber.1).1.molecule.data.incidence.lineCount current|) ≤
          actualResidualFamilyL1Max (3 * parameters.Lambda (prior.1 + 1))
            (actualLayerResidualFamily parameters hd two f0 prior.1) := by
      let index : Fin (3 * parameters.Lambda (prior.1 + 1) + 1) :=
        ⟨(Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
          Nat.lt_succ_of_le (fiber_particleCount_le_threeLambda
            parameters s prior fiber)⟩
      exact Finset.le_sup'
        (fun q : Fin (3 * parameters.Lambda (prior.1 + 1) + 1) =>
          ∫ current : Configuration d q.1,
            |actualLayerResidualFamily parameters hd two f0 prior.1 q.1 current|)
        (Finset.mem_univ index)
    calc
      _ ≤ ∑' fiber : actualSourceTopClass d parameters.epsilon parameters.tau
            (parameters.fParameters (nextLayer parameters prior)) s,
          ((Nat.card (topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule) : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal (associatedIntegralEpsilonFactor d
              (Quotient.out fiber.1).1.molecule.data parameters.epsilon)) *
            ENNReal.ofReal (actualResidualFamilyL1Max
              (3 * parameters.Lambda (prior.1 + 1))
              (actualLayerResidualFamily parameters hd two f0 prior.1)) := by
        apply ENNReal.tsum_le_tsum
        intro fiber
        rw [mul_assoc]
        apply mul_le_mul_right
        apply mul_le_mul_right
        exact ENNReal.ofReal_le_ofReal (each fiber)
      _ = _ := ENNReal.tsum_mul_right

end
end Boltzmann.Estimates.Section6ActualTruncationPreviousResidualFamilyBound
