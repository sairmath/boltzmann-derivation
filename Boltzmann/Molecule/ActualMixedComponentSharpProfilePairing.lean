module

public import Boltzmann.Molecule.ActualMixedSingleComponentPresentation
public import Boltzmann.Molecule.ActualMixedOFixedSharpProfilePairing

/-!
# Actual mixed elementary component sharp-profile pairing


Locked Definition7.3/Remark7.4, printed64--65, Remark8.7, printed70,
Definition8.11(1), printed71, and Proposition9.1(1)/Proposition9.3,
printed75--82. The target is the SAME canonical complete singleton
component, with its inherited layers and actual fixed top/bottom ports.
C1578 derives a genuine presentation family, O kind and the exact
TOP0/BOTTOM1 fixed and exhaustive bottom carriers before any analytic
parameter. No original edge, fixed flag, side, clock or layer is retagged.
This is the mixed O extension of the explicit evaluation underlying
Proposition9.1, not its depicted same-side case or a full-proposition claim.

C1576 supplies the actual joint disintegration, integrability and ordinary
common-real-scale profile pairing for this derived geometry. The SAME
continuous compact base Q is cut by the target's strict-time domain;
phi reads the entire original fixed tuple and need only be continuous.
Every source, source-product, kernel-product, native-pairing and positive-
scale ordinary integrability conclusion is derived, not supplied. The
original epsilon normalization and ordinary star/time/fixed volume remain
literal, with no pointwise fixed-fiber convergence assertion.

Only the positive dimension/epsilon hypotheses of the existing profile
limit are retained. Profiles are nonnegative, compact and unit-mass,
without a continuity premise. No supplied presentation, O kind, carrier
shape, no-empty, acyclicity, null frontier or source identity is needed.
Other complete source components, including isolated empty edges, are
untouched. No physical Delta or conditional-uniqueness claim is made.

SOURCE DEPENDENCY: The presentation construction reuses the canonical
bottom-carrier theorem and the visibility-only exported original
OrientedTwoAtomCutCarriers.single_atom_bottom_shape, with unchanged proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedComponentSharpProfilePairing

open Classical MeasureTheory Filter ProbabilityTheory
open scoped Topology ProbabilityTheory

noncomputable section

/-- Genuine geometry of the original mixed elementary component yields
the SAME sharp-D ordinary profile limit and actual native boundary pairing,
with all required integrability and carrier facts derived internally. -/
theorem exists_family_sharp_profile_pairing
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
        ∀ (d : ℕ) (_hd : 0 < d) (tau : PositiveLayerWidth)
          (epsilon : ℝ) (_he : 0 < epsilon)
          (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
          (_continuousQ : Continuous Q) (_compactQ : HasCompactSupport Q)
          (phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ)
          (_continuousPhi : Continuous phi)
          (profiles : target.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ)
          (_nonnegative : ∀ atom point, 0 ≤ profiles atom point)
          (_compactProfiles : ∀ atom, HasCompactSupport (profiles atom))
          (_unitMass : ∀ atom, ∫ point, profiles atom point = 1),
        let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
          state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
        let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
          definition73RestrictFixedPhase d target.incidence state.1
        let source := ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel (d := d)
          schedule hpath presentations one bottom_shape fixed_shape epsilon
        let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
        let output := fun fixed : Definition73FixedPhaseConfiguration d target.incidence =>
          factor * ∫ state, sharpQ state ∂source fixed
        let ordinary := (definition73RealAssociatedLebesgueVolume d target.incidence).prod
          (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
        let approximant := fun (scale : ℝ)
            (input : Definition73RealAssociatedVariables d target.incidence ×
              Definition73FixedPhaseConfiguration d target.incidence) =>
          let state := (definition73GlueFixedPhase d target.incidence input.2 input.1.1, input.1.2)
          (sharpQ state * phi (reader state)) *
            (definition73AllEdgeProfileFluxProduct presentations epsilon
              (definition73ScaledLocalResidualProfiles profiles scale) state).toReal
        Measurable output ∧
          (∀ fixed, Integrable sharpQ (source fixed)) ∧
          Integrable sharpQ (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
          Integrable (fun state => sharpQ state * phi (reader state))
            (schedule.definition73ScheduledRegularJointMeasure presentations epsilon) ∧
          Integrable (fun pair : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            sharpQ pair.2 * phi pair.1)
            ((volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ⊗ₘ source) ∧
          Integrable (fun fixed => phi fixed * output fixed)
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ∧
          (∀ scale : ℝ, 0 < scale → Integrable (approximant scale) ordinary) ∧
          factor * (∫ state, sharpQ state * phi (reader state)
            ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
            ∫ fixed, phi fixed * output fixed
              ∂(volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ∧
          Tendsto (fun scale : ℝ => factor * ∫ input, approximant scale input ∂ordinary)
            atTop (𝓝 (∫ fixed, phi fixed * output fixed
              ∂(volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)))) := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    wellFormed {component}).linePathWellFormed
  obtain ⟨presentations, hO, upperRead, lowerRead, fixed_shape, bottom_shape⟩ :=
    ActualMixedSingleComponentPresentation.exists_original_mixed_family_and_carriers
      sourceData wellFormed component schedule one shape upper lower
      upperAtom lowerAtom upperSide lowerSide upperFixed lowerFixed
  refine ⟨presentations, bottom_shape, fixed_shape, hO, upperRead, lowerRead, ?_⟩
  intro d hd tau epsilon he Q continuousQ compactQ phi continuousPhi
    profiles nonnegative compactProfiles unitMass
  exact ActualMixedOFixedSharpProfilePairing.measurable_integrable_and_tendsto_sharp_profile_pairing
    schedule hpath presentations one bottom_shape fixed_shape hO target.layers tau hd he
    Q continuousQ compactQ phi continuousPhi profiles nonnegative compactProfiles unitMass

end

end Boltzmann.Molecule.ActualMixedComponentSharpProfilePairing
