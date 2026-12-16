module

public import Boltzmann.Molecule.ActualFourComponentFullCarriers
public import Boltzmann.Molecule.OriginalSharpAssociatedAmbientNorm
public import Boltzmann.Estimates.ActualFullOriginalSupportLogBound

/-!
# Event-free sharp-input bound for an actual whole-{4} component


Locked Definition 8.11(3) and Proposition 9.1(3), equations (9.6)--(9.7),
printed pages 71 and 75--77. The literal whole-{4} predicate on the SAME
canonical complete component derives fullness, singleton atom count, a
genuine presentation family and both original end carriers. These choices
precede dimension, layer width, epsilon, the original centers and the test.

The SAME continuous compact original associated test is restricted to its
inherited strict time domain D. Its OWN native ambient infinity norm bounds
that sharp test at every input, including the zero-norm case. The existing
actual full-source support estimate then derives unscaled-source L1 and
the coefficient-one signed logarithmic bound with exactly one inverse
epsilon power. The real position and velocity exponents are unchanged.

Original phase-box support is required only where Q is nonzero inside D.
No numerical bound, fullness, supplied family, end carrier, source law,
integrability or ambient-AE trace is assumed. There is no weak-event,
legal-pair or extra smallness hypothesis. Unselected source components,
including isolated empty edges, remain untouched. This is the event-free
continuous-compact sharp subclass, not unrestricted Delta, arbitrary
measurable-test trace, a profile limit, or whole Proposition 9.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFourComponentSharpLogBound

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Genuine whole-{4} component data gives the SAME sharp input's own
native norm bound for the actual normalized integral, with source L1 derived. -/
theorem exists_full_family_memLp_integrable_and_abs_associatedIntegral_le_log
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsFour
      Finset.univ Finset.univ) :
    let target := componentRestrictionData sourceData wellFormed {component}
    let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
    ∃ hfull : target.incidence.IsFull,
      ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (tau : PositiveLayerWidth) (epsilon : ℝ),
          0 < epsilon →
          epsilon ≤ Real.exp (-(max 1
            (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
              (Estimates.euclideanBallVolumeConstant d).toReal ^ 3))) →
          ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
            (Q : Definition73RealAssociatedVariables d target.incidence → ℝ),
            Continuous Q → HasCompactSupport Q →
            (∀ input, Q input ≠ 0 →
              input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
              ∀ edge : target.incidence.Edge,
                ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).1 -
                    centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).2‖ ≤
                  |Real.log epsilon| ^ Cv) →
            let ambient := definition73RealAssociatedLebesgueVolume d target.incidence
            let sharpQ := {input : Definition73RealAssociatedVariables d target.incidence |
              input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
            MemLp sharpQ ∞ ambient ∧
              Integrable sharpQ (schedule.definition73FullRegularAssociatedMeasure
                hfull hpath presentations epsilon) ∧
              |schedule.definition73FullRegularAssociatedIntegral
                  hfull hpath presentations epsilon sharpQ| ≤
                (epsilon ^ (d - 1))⁻¹ * lpNorm sharpQ ∞ ambient *
                  |Real.log epsilon| ^ ((d : ℝ) * Cx + (2 * (d : ℝ) + 1) * Cv + 1) := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
  obtain ⟨hfull, one, presentations, bottom_shape, _top_shape⟩ :=
    ActualFourComponentFullCarriers.exists_full_family_and_original_carriers
      sourceData wellFormed component schedule shape
  refine ⟨hfull, presentations, ?_⟩
  intro d hd tau epsilon he hsmall Cx Cv centers Q continuousQ compactQ support
  let domain : Set (Definition73RealAssociatedVariables d target.incidence) :=
    {input | input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}
  let sharpQ := domain.indicator Q
  have normBound := OriginalSharpAssociatedAmbientNorm.memLp_and_pointwise_bound
    d target.incidence target.layers tau Q continuousQ compactQ
  have domainMeasurable : MeasurableSet domain :=
    (isOpen_definition73RealAssociatedTimeDomain target.layers tau).measurableSet.preimage
      measurable_snd
  have sharpMeasurable : Measurable sharpQ :=
    continuousQ.measurable.indicator domainMeasurable
  have sharpSupport (input : Definition73RealAssociatedVariables d target.incidence)
      (nonzero : sharpQ input ≠ 0) :
      input.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
      ∀ edge : target.incidence.Edge,
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).1 - centers edge‖ ≤
          |Real.log epsilon| ^ Cx ∧
        ‖(input.1 ((definition73FullStarEdgeEquiv hfull).symm edge)).2‖ ≤
          |Real.log epsilon| ^ Cv := by
    have inside : input ∈ domain := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside Q)
    have baseNonzero : Q input ≠ 0 := by
      simpa only [sharpQ, Set.indicator_of_mem inside] using nonzero
    exact ⟨inside, support input baseNonzero inside⟩
  exact ⟨normBound.1,
    ActualFullOriginalSupportLogBound.integrable_and_abs_associatedIntegral_le_log
      hd schedule hpath hfull presentations one bottom_shape target.layers tau he hsmall
      Cx Cv centers sharpQ sharpMeasurable
      (lpNorm sharpQ ∞ (definition73RealAssociatedLebesgueVolume d target.incidence))
      lpNorm_nonneg normBound.2 sharpSupport⟩

end

end Boltzmann.Molecule.ActualFourComponentSharpLogBound
