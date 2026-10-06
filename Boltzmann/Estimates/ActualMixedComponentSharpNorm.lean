module

public import Boltzmann.Molecule.ActualMixedSingleComponentPresentation
public import Boltzmann.Estimates.ActualMixedOFixedSharpAmbientNorm

/-!
# A genuine mixed elementary component has the sharp coefficient-one bound


Locked Definition7.3/Remark7.4, printed64--65, Remark8.7, printed70,
Definition8.11(1), printed71, and Proposition9.1(1)/Proposition9.3,
printed75--82. The target is the SAME canonical complete singleton
component of the original well-formed source. Its literal whole-{2}
predicate and actual fixed top/bottom ports supply the genuine family,
O kind, mixed fixed carrier and exhaustive bottom carrier through C1578.
These witnesses are chosen before dimension, epsilon, layer width or Q.
This is the exact mixed O extension of the explicit evaluation underlying
Proposition9.1, not its depicted same-side case or a full-proposition claim.

The source below is C1573's explicit ORIGINAL raw atom kernel comapped by
the scalar-one TOP0/BOTTOM1 chart. Its arbitrary measurable ALL-fixed/state
joint identity is included, so the output is tied to the actual scheduled
joint source, not defined merely to satisfy a bound. C1575 then gives the
SAME sharp test's own raw ambient norm, every-fixed integrability and
pointwise control, plus measurable output and the native essential bound.
The sharp domain uses the target's original inherited layers.

All natural dimensions and real epsilon values are retained. No supplied
presentation, O kind, bottom/fixed shape, no-empty, acyclicity, source law,
source integrability, bound B, support or epsilon-positivity premise is needed.
Unselected source components, including isolated empty edges, are not
changed. No conditional uniqueness or physical Delta identification is
asserted, and no ambient AE bound is traced onto a singular source.

SOURCE DEPENDENCY: The presentation construction reuses the canonical
bottom-carrier theorem and the visibility-only exported original
OrientedTwoAtomCutCarriers.single_atom_bottom_shape, with unchanged proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedComponentSharpNorm

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- Original mixed fixed ports of a whole singleton component choose a
genuine family uniformly before all analytic parameters. Its actual joint
disintegration and sharp coefficient-one native bound need no supplied
presentation or carrier geometry. -/
theorem exists_family_joint_law_and_sharp_norm
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (one : (componentRestrictionData sourceData wellFormed {component}).incidence.atomCount = 1)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsTwoAt
      Finset.univ Finset.univ (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))))
    (upper lower : (componentRestrictionData sourceData wellFormed {component}).incidence.Port)
    (upperAtom : (componentRestrictionData sourceData wellFormed {component}).incidence.portAtom upper =
      schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    (lowerAtom : (componentRestrictionData sourceData wellFormed {component}).incidence.portAtom lower =
      schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))
    (upperSide : (componentRestrictionData sourceData wellFormed {component}).incidence.portSide upper = .top)
    (lowerSide : (componentRestrictionData sourceData wellFormed {component}).incidence.portSide lower = .bottom)
    (upperFixed : (componentRestrictionData sourceData wellFormed {component}).incidence.edgeForm
      ((componentRestrictionData sourceData wellFormed {component}).incidence.portEdge upper) =
        .nonemptyEnd .fixed)
    (lowerFixed : (componentRestrictionData sourceData wellFormed {component}).incidence.edgeForm
      ((componentRestrictionData sourceData wellFormed {component}).incidence.portEdge lower) =
        .nonemptyEnd .fixed) :
    let target := componentRestrictionData sourceData wellFormed {component}
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∃ bottom_shape : ∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
        edge = (presentations atom).bottomEdgeAtSlot 0 ∨
        edge = (presentations atom).bottomEdgeAtSlot 1,
      ∃ fixed_shape : ∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
        edge = (presentations atom).topEdgeAtSlot 0 ∨
        edge = (presentations atom).bottomEdgeAtSlot 1,
      target.incidence.atomKind atom = .O ∧
        (presentations atom).topPortAtSlot 0 = upper ∧
        (presentations atom).bottomPortAtSlot 1 = lower ∧
        ∀ (d : ℕ) (epsilon : ℝ),
          let source := ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel (d := d)
            schedule hpath presentations one bottom_shape fixed_shape epsilon
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed
                    ∂(volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))) ∧
          ∀ (tau : PositiveLayerWidth)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
            Continuous Q → HasCompactSupport Q →
            let rawAmbient :=
              (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
                (volume : Measure (Definition73RealAtomTimes target.incidence))
            let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
            let output := fun fixed : Definition73FixedPhaseConfiguration d target.incidence =>
              definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, sharpQ state ∂source fixed
            MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
              (∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                Integrable sharpQ (source fixed) ∧
                  |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient) ∧
              eLpNorm output ∞
                  (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ≤
                eLpNorm sharpQ ∞ rawAmbient := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    wellFormed {component}).linePathWellFormed
  obtain ⟨presentations, hO, upperRead, lowerRead, fixed_shape, bottom_shape⟩ :=
    ActualMixedSingleComponentPresentation.exists_original_mixed_family_and_carriers
      sourceData wellFormed component schedule one shape upper lower
      upperAtom lowerAtom upperSide lowerSide upperFixed lowerFixed
  refine ⟨presentations, bottom_shape, fixed_shape, hO, upperRead, lowerRead, ?_⟩
  intro d epsilon
  constructor
  · intro T hT
    exact ActualOneAtomMixedOFixedEvaluation.lintegral_joint_allFixed_test_eq_mixedFixedKernel
      schedule hpath presentations one bottom_shape fixed_shape hO epsilon hT
  · intro tau Q continuousQ compactQ
    exact ActualMixedOFixedSharpAmbientNorm.measurable_output_and_ambient_norm_le
      schedule hpath presentations one bottom_shape fixed_shape hO target.layers tau epsilon
      Q continuousQ compactQ

end

end Boltzmann.Molecule.ActualMixedComponentSharpNorm
