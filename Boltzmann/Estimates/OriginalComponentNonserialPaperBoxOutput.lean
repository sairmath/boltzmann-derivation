module

public import Boltzmann.Molecule.Definition93OriginalComponentNonserialGeometry
public import Boltzmann.Estimates.OriginalNonserialCCPaperBoxProfileOutput

/-!
# Paper-box profile output for the actual nonserial complete {33B} component


The original component geometry reuses the existing fixed-port anchoring
proof through its visibility-only public export.

Locked Definition7.3/Remark7.4 and Definition8.11, printed64--65/71,
and Proposition9.3(2), Case3, printed78--82. The only supplied geometry
is source well-formedness and the SAME canonical complete component's
whole {33B}, C-only, seven-edge and intrinsic nonserial fixed-port facts.
Actual parent/child atoms, the unique bond, genuine branch presentations,
literal bond slots1/0, original fixed top0/bottom1 carrier and no-empty
condition are derived. The presentations are chosen before the schedule,
box centers and input; no measure transport or source covariance is used.

The original uniform scale, actual upsilon, real logarithmic exponent,
sharp test and its OWN ambient norm, normalized positive/negative source
laws, native-L1 pairings and common-profile limits are unchanged. The base
is continuous, not assumed compact. Arbitrary discontinuous base inputs,
general upsilon, every-fixed physical traces and unrestricted Delta remain
outside the conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentNonserialPaperBoxOutput

open MeasureTheory Filter HardSphere Set
open scoped ENNReal Topology

noncomputable section

/-- The genuine intrinsic Case3 component geometry supplies every geometric
input to the original paper-box output. The chosen presentations work for
every valid schedule and every supported continuous original base test. -/
theorem exists_positive_scale_component_paper_box_profile_output
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
        (component : sourceData.incidence.MoleculeComponent)
        (_shape : (componentRestrictionData
          sourceData wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
        (_allC : (componentRestrictionData sourceData wellFormed {component}).IsCMolecule)
        (_seven : (componentRestrictionData sourceData wellFormed {component}).incidence.edgeCount = 7)
        (_nonserial : let target := componentRestrictionData sourceData wellFormed {component}
          ∀ fixed bondPort : target.incidence.Port,
            target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
            target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
            ¬ target.incidence.SerialPortsAt fixed bondPort),
      let target := componentRestrictionData sourceData wellFormed {component}
      ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
          F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
          target.incidence.ParentVia bond F G ∧
          (∀ edge : target.incidence.Edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
          (presentations F).bottomEdgeAtSlot 1 = bond ∧
          (presentations G).topEdgeAtSlot 0 = bond ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot 1) ∧
          ∀ (schedule : target.incidence.Definition73AtomLinearization)
            (Cstar : ℝ) (centers : target.incidence.Edge → Position d)
            (baseQ : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_continuousQ : Continuous baseQ)
            (_support : ∀ state,
              ({state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ)
                  state ≠ 0 →
              (∀ edge : target.incidence.Edge,
                ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
              (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖)),
          let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ
          let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
          let nativeVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          let rawAmbient :=
            (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
              (volume : Measure (Definition73RealAtomTimes target.incidence))
          let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            definition73RestrictFixedPhase d target.incidence state.1
          let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
          let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
          MemLp sharpQ ∞ rawAmbient ∧
          ∃ rhoPlus rhoMinus : Definition73FixedPhaseConfiguration d target.incidence → ℝ≥0∞,
            Measurable rhoPlus ∧ Measurable rhoMinus ∧
            ENNReal.ofReal factor •
              (source.withDensity (fun state => ENNReal.ofReal (sharpQ state))).map reader =
                nativeVolume.withDensity rhoPlus ∧
            ENNReal.ofReal factor •
              (source.withDensity (fun state => ENNReal.ofReal (-sharpQ state))).map reader =
                nativeVolume.withDensity rhoMinus ∧
            let representative := fun fixed => (rhoPlus fixed).toReal - (rhoMinus fixed).toReal
            Measurable representative ∧
            (∀ fixed, |representative fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
            eLpNorm representative ∞ nativeVolume ≤
              ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient ∧
            (∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => sharpQ state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
                (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
                  factor * ∫ state, sharpQ state * phi (reader state) ∂source) ∧
            (∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Continuous phi → HasCompactSupport phi →
              ∀ profiles : target.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ,
                (∀ atom point, 0 ≤ profiles atom point) →
                (∀ atom, HasCompactSupport (profiles atom)) →
                (∀ atom, ∫ point, profiles atom point = 1) →
              Tendsto (fun scale : ℝ => factor *
                ∫ input : Definition73RealAssociatedVariables d target.incidence ×
                    Definition73FixedPhaseConfiguration d target.incidence,
                  (sharpQ (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                      input.1.2) * phi input.2) *
                    (definition73AllEdgeProfileFluxProduct presentations epsilon
                      (definition73ScaledLocalResidualProfiles profiles scale)
                      (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                        input.1.2)).toReal
                  ∂((definition73RealAssociatedLebesgueVolume d target.incidence).prod nativeVolume))
                atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))) := by
  obtain ⟨epsilon0, positive, atMostOne, output⟩ :=
    OriginalNonserialCCPaperBoxProfileOutput.exists_positive_scale_paper_box_profile_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven nonserial
  let target := componentRestrictionData sourceData wellFormed {component}
  obtain ⟨targetWellFormed, noEmpty, F, G, bond, presentations, _fixedF, _fixedG,
      different, exhaustive, parent, bondForm, uniqueBond, hCF, hCG,
      _fixedFAtom, _fixedGAtom, _fixedFSide, _fixedGSide, _fixedFForm, _fixedGForm,
      _firstRead, _secondRead, firstBond, secondBond, _fixedDifferent, fixedCarrier⟩ :=
    OriginalComponentNonserialGeometry.exists_original_nonserial_geometry
      sourceData wellFormed component shape allC seven nonserial
  refine ⟨F, G, bond, presentations, different, exhaustive, parent, uniqueBond,
    firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule Cstar centers baseQ continuousQ support
  exact output epsilon he small target targetWellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixedCarrier noEmpty schedule hCF hCG
    Cstar centers baseQ continuousQ support

end

end Boltzmann.Molecule.OriginalComponentNonserialPaperBoxOutput
