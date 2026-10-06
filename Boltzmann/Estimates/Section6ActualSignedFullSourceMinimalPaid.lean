module

public import Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
public import Boltzmann.Estimates.Section6ActualTruncationPreviousResidualOrbitBound

/-!
# The minimal actual corrected truncation source with paid residual orbit

This uses only the already proved full-layer source and the actual previous
residual payment.  The whole-class PLUS is the original gain-preserving
`tsum`; no finite class enumeration or Section 15 counting bridge is needed.
The class term retains the factor `2` from the physical `E − T` estimate,
so this is a corrected source inequality, not the literal printed (3.20).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualSignedFullSourceMinimalPaid

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualResidualFamilyIteration (actualLayerResidualFamily)
open Section5ActualResidualFamilyNormBound (actualResidualFamilyL1Max)
open Section6ActualFullTruncationClassReadback
open Section6ActualTruncationPreviousResidualFamilyBound (nextLayer)
open Section6ActualTruncationPreviousResidualOrbitBound
open scoped NNReal ENNReal BigOperators

noncomputable section

/-- Actual E−T truncation-error L¹, bounded by doubled full whole-class
PLUS at every layer and the genuine previous residual with the paper's
epsilon prefactor.  This does not assert the associated-integral class norm
or same-root `Err` of literal equation (3.20). -/
theorem exists_pos_actualErrorCorrelation_le_two_wholeClassPLUS_add_paperResidualFactor
    (d L Gamma : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ s : ℕ, 1 ≤ s → s ≤ parameters.A parameters.L →
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
                (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
                  parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
              ∑ prior : Fin parameters.L,
                (2 * actualFullTruncationWholeClassPLUSLayerMass
                    parameters hd two f0 finite s prior +
                  parameters.equation320Factor d (nextLayer parameters prior) *
                    ENNReal.ofReal (actualResidualFamilyL1Max
                      (3 * parameters.Lambda (prior.1 + 1))
                      (actualLayerResidualFamily parameters hd two f0 prior.1))) := by
  obtain ⟨source0, sourcePositive, source⟩ :=
    exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_fixedScales
      d L rho hd rhoFinite
  obtain ⟨paid0, paidPositive, paid⟩ :=
    exists_pos_two_mul_actualPreviousResidualLayerMass_le_familyMax d L Gamma hd
  refine ⟨min source0 paid0, lt_min sourcePositive paidPositive, ?_⟩
  intro parameters compatible sameL sameGamma epsilonSmall two f0 finite spatial s
    _positiveS sBound
  have sourceSmall : parameters.epsilon ≤ source0 :=
    epsilonSmall.trans (min_le_left _ _)
  have paidSmall : parameters.epsilon ≤ paid0 :=
    epsilonSmall.trans (min_le_right _ _)
  have rootRange : (s : ℝ) ≤ |Real.log parameters.epsilon| :=
    (parameters.A_terminal_spec s).mp sBound
  have sourceBound := source parameters compatible sameL sourceSmall two f0 finite
    spatial s rootRange
  have paidBound (prior : Fin parameters.L) :
      2 * actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior ≤
        parameters.equation320Factor d (nextLayer parameters prior) *
          ENNReal.ofReal (actualResidualFamilyL1Max
            (3 * parameters.Lambda (prior.1 + 1))
            (actualLayerResidualFamily parameters hd two f0 prior.1)) := by
    exact paid parameters compatible sameL sameGamma paidSmall two f0 s prior
  have each (prior : Fin parameters.L) :
      2 * (actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
        actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) ≤
        2 * actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
          parameters.equation320Factor d (nextLayer parameters prior) *
            ENNReal.ofReal (actualResidualFamilyL1Max
              (3 * parameters.Lambda (prior.1 + 1))
              (actualLayerResidualFamily parameters hd two f0 prior.1)) := by
    calc
      _ = 2 * actualFullTruncationWholeClassPLUSLayerMass
            parameters hd two f0 finite s prior +
          2 * actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior := by
        rw [mul_add]
      _ ≤ _ := add_le_add le_rfl (paidBound prior)
  calc
    _ ≤ 2 * ∑ prior : Fin parameters.L,
          (actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
            actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) :=
      sourceBound
    _ = ∑ prior : Fin parameters.L,
          2 * (actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
            actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ prior : Fin parameters.L,
          (2 * actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
            parameters.equation320Factor d (nextLayer parameters prior) *
              ENNReal.ofReal (actualResidualFamilyL1Max
                (3 * parameters.Lambda (prior.1 + 1))
                (actualLayerResidualFamily parameters hd two f0 prior.1))) := by
      exact Finset.sum_le_sum (fun prior _ => each prior)

end
end Boltzmann.Estimates.Section6ActualSignedFullSourceMinimalPaid
