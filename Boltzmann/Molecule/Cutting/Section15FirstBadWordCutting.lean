module

public import Boltzmann.Molecule.Cutting.Section15FirstBadWordCuttingData

/-!
# Actual literal-Q cutting at the first bad original event

Source: (5.96)--(5.97), Proposition 15.1 and equation (7.8). The event is
selected from the SAME finite certified E history. The previous module
identifies its actual after-event component with the original including-
event prefix molecule, preserving complete molecule data and clocks.

The rank branch receives the original literal-Q finite cutting theorem.
The alternative particle-large branch is retained, not silently replaced
by a rank lower bound. Original Gamma, doubled upper bounds, layer width,
profile budget and weighted native counts are unchanged. No exact-root
(3.20), spectator-padding or time-splicing conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.HardSphere.Section15
noncomputable section
open Classical Boltzmann.Molecule RawIncidence ComponentRestrictionConstruction
open scoped NNReal

variable {d N : ℕ} (parameters : Proposition325Parameters)
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ExtendedDynamicsCertificate parameters.epsilon initial)
  (regular : RegularTrajectoryOn parameters.epsilon certificate.trajectory query)
  (ell : ℕ) (ellPositive : 1 ≤ ell)
  (queryBound : query ≤ (ell : ℝ≥0) * parameters.tau.1)
  (input : SubintervalSubsystemBFKInput)

include parameters certificate regular ell ellPositive queryBound input

/-- Cut the exact including-event component on the original literal Q.
The selected endpoint is genuinely collision-free by construction. -/
theorem section15FirstBadWordCutting_literal
    (index : Fin regular.strictPastCollisionCount)
    (lineLabels : NormalizedLineLabeling
      (regular.section15FirstBadWordCuttingData ell ellPositive parameters.tau queryBound index).incidence)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d)
      (regular.section15FirstBadWordCuttingData_wellFormed ell ellPositive parameters.tau queryBound index)
      lineLabels parameters.epsilon)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < parameters.Gamma)
    (rankWindow : (parameters.Gamma : ℤ) <
        (regular.section15FirstBadWordCuttingData ell ellPositive parameters.tau queryBound index).incidence.recollisionNumber
          (regular.section15FirstBadWordCuttingData_wellFormed ell ellPositive parameters.tau queryBound index).bondOrientation
          Finset.univ ∧
      (regular.section15FirstBadWordCuttingData ell ellPositive parameters.tau queryBound index).incidence.recollisionNumber
          (regular.section15FirstBadWordCuttingData_wellFormed ell ellPositive parameters.tau queryBound index).bondOrientation
          Finset.univ ≤ 2 * (parameters.Gamma : ℤ)) :
    Section15NativeInputCutting
      (regular.section15FirstBadWordCuttingData ell ellPositive parameters.tau queryBound index)
      d parameters.epsilon
      (regular.section15FirstBadWordCuttingData_full ell ellPositive parameters.tau queryBound index)
      (regular.section15FirstBadWordCuttingData_wellFormed ell ellPositive parameters.tau queryBound index).bondOrientation
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input
          (regular.section15FirstBadWordCuttingData_full ell ellPositive parameters.tau queryBound index)
          (by rw [regular.section15FirstBadWordCuttingData_lowestLayer])
          lineLabels parameters.tau fA initialLinks)) parameters.Cstar := by
  exact section15WordComponent_literal_input_cutting parameters certificate
    (regular.section15AfterEventRegular index) ell ellPositive
    ((regular.section15AfterEventQuery_lt_query index).le.trans queryBound)
    (regular.section15AfterEventQuery_noCollision index) input
    (regular.section15FirstBadWordCuttingComponent ell ellPositive parameters.tau queryBound index)
    lineLabels fA initialLinks gammaLarge rankWindow

/-- Genuine first-bad selection with BOTH original alternatives. Whenever
the selected component is rank-large, its literal input has actual cutting;
the upper rank bound is proved from first-badness rather than assumed. -/
theorem section15FirstBadWordCutting_exists
    (Lambda : ℕ) (lambdaPositive : 1 ≤ Lambda)
    (bad : ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda parameters.Gamma)
    (gammaLarge : section15FinalD d * section15FinalScale d (section15FinalD d - 1) < parameters.Gamma) :
    ∃ index : Fin regular.strictPastCollisionCount,
      let data := regular.section15FirstBadWordCuttingData ell ellPositive parameters.tau queryBound index
      let wf := regular.section15FirstBadWordCuttingData_wellFormed ell ellPositive parameters.tau queryBound index
      let full := regular.section15FirstBadWordCuttingData_full ell ellPositive parameters.tau queryBound index
      let positive : 1 ≤ data.layers.bounds.ellLo := by
        rw [regular.section15FirstBadWordCuttingData_lowestLayer]
      (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps Lambda parameters.Gamma) ∧
      data.incidence.particleLineNumber ≤ 2 * Lambda ∧
      data.incidence.recollisionNumber wf.bondOrientation Finset.univ ≤ 2 * (parameters.Gamma : ℤ) ∧
      (Lambda < data.incidence.particleLineNumber ∨
        (parameters.Gamma : ℤ) < data.incidence.recollisionNumber wf.bondOrientation Finset.univ) ∧
      ((parameters.Gamma : ℤ) < data.incidence.recollisionNumber wf.bondOrientation Finset.univ →
        ∀ (lineLabels : NormalizedLineLabeling data.incidence) (fA : ApproximateOneParticleDensity d)
          (initialLinks : AdmissibleInitialLinkFactor (d := d) wf lineLabels parameters.epsilon),
          Section15NativeInputCutting data d parameters.epsilon full wf.bondOrientation
            (definition73RealTimeZeroExtension
              (definition73FullLiteralEquation78Input full positive lineLabels parameters.tau fA initialLinks))
            parameters.Cstar) := by
  obtain ⟨index, _, _, earlier, bounds⟩ := section15ExtendedHistory_first_bad_prefix certificate regular
    Lambda parameters.Gamma lambdaPositive parameters.Gamma_positive bad
  have particleCount := regular.section15FirstBadWordCuttingData_particle_count
    ell ellPositive parameters.tau queryBound index
  have rank := regular.section15FirstBadWordCuttingData_recollision
    ell ellPositive parameters.tau queryBound index
  dsimp only at bounds
  rw [← particleCount, ← rank] at bounds
  refine ⟨index, earlier, bounds.1, bounds.2.1, bounds.2.2, ?_⟩
  intro large lineLabels fA initialLinks
  exact section15FirstBadWordCutting_literal parameters certificate regular ell ellPositive queryBound
    input index lineLabels fA initialLinks gammaLarge ⟨large, bounds.2.1⟩

end
end Boltzmann.HardSphere.Section15
