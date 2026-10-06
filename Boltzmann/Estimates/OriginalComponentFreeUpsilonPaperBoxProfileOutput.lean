module

public import Boltzmann.Estimates.OriginalComponentFreeUpsilonSharpNormProfileOutput
public import Boltzmann.Molecule.OriginalSharpCompactExtension

/-!
# Original component paper-box output at every printed exponent


Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.3(2),
printed78--82. Original position/velocity boxes and the strict-time
domain supply a compact continuous replacement base. Its sharp test is
equal at EVERY original raw point to the original sharp test. The SAME
source, OWN sharp ambient norm, native-L1 pairings and common-profile
limit are therefore retained, without an ambient-AE restriction.

The scale is chosen before epsilon and all component data. Genuine
original geometry and presentations precede the schedule, every real
0 < upsilon < 1/(6*d), real Cstar, centers and continuous base. Only the
compact-base premise is removed; continuity and original support remain.
No positivity premise on the phase-box radius is added.

All four intrinsic serial cases retain their actual signed clocks,
full fixed carrier and the maximum of the three FULL real logarithmic
exponents. This is a measurable essential output representative and
weak common-profile statement, not an arbitrary discontinuous-input
profile law, every-fixed physical trace, unrestricted Delta or full
Proposition9.3 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentFreeUpsilonPaperBoxProfileOutput

open MeasureTheory Filter HardSphere Set
open scoped ENNReal Topology

noncomputable section

/-- The actual printed phase boxes remove compactness of the continuous
base in the original case-free component profile-output theorem. -/
theorem exists_positive_scale_component_paper_box_profile_output
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
        (component : sourceData.incidence.MoleculeComponent)
        (_shape : (componentRestrictionData
          sourceData wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
        (_allC : (componentRestrictionData sourceData wellFormed {component}).IsCMolecule)
        (_seven : (componentRestrictionData
          sourceData wellFormed {component}).incidence.edgeCount = 7),
      let target := componentRestrictionData sourceData wellFormed {component}
      ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∃ firstSlot secondSlot fixedBottomSlot : Fin 2,
          F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
          target.incidence.ParentVia bond F G ∧
          (∀ edge : target.incidence.Edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
          (presentations F).bottomEdgeAtSlot firstSlot = bond ∧
          (presentations G).topEdgeAtSlot secondSlot = bond ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot fixedBottomSlot) ∧
          ∀ (schedule : target.incidence.Definition73AtomLinearization)
            (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
            (Cstar : ℝ)
            (centers : target.incidence.Edge → Position d)
            (baseQ : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_continuousQ : Continuous baseQ)
            (_support : ∀ state,
              ({state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ)
                  state ≠ 0 →
              (∀ edge : target.incidence.Edge,
                ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              epsilon ^ upsilon ≤ |state.2 F - state.2 G| ∧
              (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ upsilon ≤ ‖(state.1 edge).2 - (state.1 edge').2‖)),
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
          let gain := epsilon ^ upsilon * |Real.log epsilon| ^
            (max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
              (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1)))
          MemLp sharpQ ∞ rawAmbient ∧
          ∃ representative : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
            Measurable representative ∧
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
    OriginalComponentFreeUpsilonSharpNormProfileOutput.exists_positive_scale_component_sharp_norm_profile_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven
  let target := componentRestrictionData sourceData wellFormed {component}
  obtain ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
      different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier,
      sharpOutput⟩ := output epsilon he small sourceData wellFormed component shape allC seven
  refine ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
    different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule upsilon hupsilon Cstar centers baseQ continuousQ support
  obtain ⟨compactBase, continuousBase, compactBaseSupport, sharpEq⟩ :=
    OriginalSharpCompactExtension.exists_compact_continuous_extension_of_original_phase_box
      d target.incidence target.layers tau centers (|Real.log epsilon| ^ Cstar) baseQ continuousQ
      (fun state nonzero => ⟨(support state nonzero).1, (support state nonzero).2.1⟩)
  dsimp only [target] at sharpEq
  have facts := sharpOutput schedule upsilon hupsilon Cstar compactBase continuousBase compactBaseSupport
    (fun state nonzero => (support state (by simpa only [sharpEq] using nonzero)).2)
  simpa only [sharpEq] using facts

end

end Boltzmann.Molecule.OriginalComponentFreeUpsilonPaperBoxProfileOutput
