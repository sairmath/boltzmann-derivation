module

public import Boltzmann.Estimates.OriginalNonserialCCSharpNormProfileOutput
public import Boltzmann.Molecule.OriginalSharpCompactExtension

/-!
# Original paper-box sharp profile output with its own input norm


Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.3(2),
Case3, printed78--82. The printed original position/velocity boxes and
literal layer domain make the SAME sharp-time test compactly supported.
A compact continuous replacement base has exactly that sharp test at
EVERY raw state. Applying the sharp-norm output theorem to this base
therefore preserves its actual normalized positive/negative marginal laws,
all-point and essential output bounds, native-L1 pairing and arbitrary
valid common-profile limits, all with the sharp test's OWN ambient norm.

The scale is the unchanged sharp-norm scale, chosen before original
geometry, real Cstar, box centers and the input. The uncut original base
is continuous but need not be compactly supported. No radius positivity,
source law, global input L1 or physical conditional trace is supplied.
Only the strict-time indicator may be discontinuous; arbitrary physical
input/profile limits, every-fixed fibers and unrestricted Delta remain
outside this theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCPaperBoxProfileOutput

open MeasureTheory Filter HardSphere Set
open scoped ENNReal Topology

noncomputable section

/-- Printed original phase boxes remove compactness of the base without
changing the sharp test, its norm, its source or its profile distribution. -/
theorem exists_positive_scale_paper_box_profile_output
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (data : MoleculeData) (_wellFormed : data.WellFormed)
        (F G : data.incidence.Atom) (_different : F ≠ G)
        (_exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (bond : data.incidence.Edge)
        (_bondForm : data.incidence.edgeForm bond = .bond)
        (_uniqueBond : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge = .bond → edge = bond)
        (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
        (_secondBond : (presentations G).topEdgeAtSlot 0 = bond)
        (_fixed_shape : ∀ edge : data.incidence.Edge,
          edge ∈ data.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1)
        (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hCF : data.incidence.atomKind F = .C) (_hCG : data.incidence.atomKind G = .C)
        (Cstar : ℝ)
        (centers : data.incidence.Edge → Position d)
        (baseQ : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (_continuousQ : Continuous baseQ)
        (_support : ∀ state,
          ({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator baseQ) state ≠ 0 →
          (∀ edge : data.incidence.Edge,
            ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖)),
        let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator baseQ
        let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
        let nativeVolume :=
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
        let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d data.incidence)).prod
          (volume : Measure (Definition73RealAtomTimes data.incidence))
        let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          definition73RestrictFixedPhase d data.incidence state.1
        let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
        let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
        MemLp sharpQ ∞ rawAmbient ∧
        ∃ rhoPlus rhoMinus : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞,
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
          (∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
            Measurable phi → Integrable phi nativeVolume →
            Integrable (fun state => sharpQ state * phi (reader state)) source ∧
              Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
              (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
                factor * ∫ state, sharpQ state * phi (reader state) ∂source) ∧
          (∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
            Continuous phi → HasCompactSupport phi →
            ∀ profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ,
              (∀ atom point, 0 ≤ profiles atom point) →
              (∀ atom, HasCompactSupport (profiles atom)) →
              (∀ atom, ∫ point, profiles atom point = 1) →
            Tendsto (fun scale : ℝ => factor *
              ∫ input : Definition73RealAssociatedVariables d data.incidence ×
                  Definition73FixedPhaseConfiguration d data.incidence,
                (sharpQ (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
                    input.1.2) * phi input.2) *
                  (definition73AllEdgeProfileFluxProduct presentations epsilon
                    (definition73ScaledLocalResidualProfiles profiles scale)
                    (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
                      input.1.2)).toReal
                ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod nativeVolume))
              atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))) := by
  obtain ⟨epsilon0, positive, atMostOne, output⟩ :=
    OriginalNonserialCCSharpNormProfileOutput.exists_positive_scale_sharp_norm_profile_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations bond bondForm
    uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG Cstar centers baseQ
    continuousQ support
  obtain ⟨compactBase, continuousBase, compactBaseSupport, sharpEq⟩ :=
    OriginalSharpCompactExtension.exists_compact_continuous_extension_of_original_phase_box
      d data.incidence data.layers tau centers (|Real.log epsilon| ^ Cstar) baseQ continuousQ
      (fun state nonzero => ⟨(support state nonzero).1, (support state nonzero).2.1⟩)
  have facts := output epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG Cstar
    compactBase continuousBase compactBaseSupport
    (fun state nonzero => (support state (by simpa only [sharpEq] using nonzero)).2)
  simpa only [sharpEq] using facts

end

end Boltzmann.Molecule.OriginalNonserialCCPaperBoxProfileOutput
