module

public import Boltzmann.Molecule.ActualThirtyThreeAComponentEdgeCount
public import Boltzmann.Estimates.Definition93ActualThirtyThreeASharpAmbientGain
public import Boltzmann.Molecule.Definition93ActualThirtyThreeAProfileLimitRNOutput

/-!
# Actual complete {33A} component sharp gain and common-profile pairing


Locked Definition7.3/Remark7.4 printed64--65 and Proposition9.3(1),
complete printed78--79. The existing canonical restriction to ONE complete
original component inherits its layers and well-formedness. Its literal
whole-{33A} predicate and explicit regularity derive seven original edges
by the actual component theorem, without a supplied edge count or no-empty
condition. The generic original-geometry gain then chooses its genuine
two fixed ports BEFORE every analytic parameter and presentation choice.

The SAME strict-D compact joint input, its own all-edge/time ambient norm,
the original scheduled regular source and ALL-fixed signed RN output are
retained. For every continuous compact boundary test the output product
is integrable and equals the normalized original sharp-source pairing.
The existing single real-scale profile limit converges to precisely this
pairing, for nonnegative compact unit-mass profiles; profile continuity is
not added. No source-law, absolute-continuity, numerical bound, source L1,
boundary-nullity, geometric-family or profile-limit premise is supplied.

Regularity, positive dimension/epsilon, the original common threshold,
velocity support and the original layer/separation alternatives remain
explicit. Unselected original components, including isolated empty edges,
are untouched. This is the continuous compact sharp-input regular-source
distributional endpoint, not an arbitrary Borel trace, every-fixed physical
fiber, unrestricted Delta or complete Proposition9.3/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeAComponentSharpGain

open Classical MeasureTheory Filter Set NonfullFixedCoordinateTransfer
open scoped Topology ENNReal

noncomputable section

/-- An actual canonical complete regular whole-{33A} component supplies its
original fixed ports, sharp own-norm gain and SAME compact profile pairing. -/
theorem exists_original_fixed_ports_sharp_gain_and_profile_pairing
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsThirtyThreeA
      Finset.univ Finset.univ)
    (regular : (componentRestrictionData sourceData wellFormed {component}).incidence.IsRegular) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∃ (F G : target.incidence.Atom) (firstPort secondPort : target.incidence.Port),
      F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
      target.incidence.portAtom firstPort = F ∧ target.incidence.portAtom secondPort = G ∧
      target.incidence.edgeForm (target.incidence.portEdge firstPort) = .nonemptyEnd .fixed ∧
      target.incidence.edgeForm (target.incidence.portEdge secondPort) = .nonemptyEnd .fixed ∧
      target.incidence.portEdge firstPort ≠ target.incidence.portEdge secondPort ∧
      (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
        edge = target.incidence.portEdge firstPort ∨ edge = target.incidence.portEdge secondPort) ∧
      ∀ (d : ℕ)
        (originalPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
        (schedule : target.incidence.Definition73AtomLinearization)
        (_hd2 : 2 ≤ d) (epsilon : ℝ) (_he : 0 < epsilon) (tau : PositiveLayerWidth)
        (_hsmall : epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d target.layers.bounds.ellHi (tau.1 : ℝ))
        (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
        (Cstar : ℝ)
        (Q : Definition73RealAssociatedVariables d target.incidence ×
          Definition73FixedPhaseConfiguration d target.incidence → ℝ)
        (_continuousQ : Continuous Q) (_compactQ : HasCompactSupport Q),
      let event := {input : Definition73RealAssociatedVariables d target.incidence ×
          Definition73FixedPhaseConfiguration d target.incidence |
        input.1.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}
      let q := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
        event.indicator Q (nonfullFixedCoordinateMeasurableEquiv state)
      (∀ state, q state ≠ 0 →
        ∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) →
      (target.layers.atomLayer F ≠ target.layers.atomLayer G ∨
        ∀ state, q state ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 (target.incidence.portEdge firstPort)).1 -
                (state.1 (target.incidence.portEdge secondPort)).1‖
              ‖(state.1 (target.incidence.portEdge firstPort)).2 -
                (state.1 (target.incidence.portEdge secondPort)).2‖ ∨
            epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
      let source := schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon
      let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d target.incidence) := volume
      let rawVolume := (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
        (volume : Measure (Definition73RealAtomTimes target.incidence))
      let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
        definition73RestrictFixedPhase d target.incidence state.1
      let positive := (source.withDensity (fun state => ENNReal.ofReal (q state))).map reader
      let negative := (source.withDensity (fun state => ENNReal.ofReal (-q state))).map reader
      let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
      let RQ := fun fixed => factor *
        ((positive.rnDeriv boundaryVolume fixed).toReal -
          (negative.rnDeriv boundaryVolume fixed).toReal)
      Measurable RQ ∧
        eLpNorm RQ ∞ boundaryVolume ≤
          ENNReal.ofReal (lpNorm q ∞ rawVolume * epsilon ^ upsilon *
            |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) ∧
        ∀ (W : Definition73FixedPhaseConfiguration d target.incidence → ℝ),
          Continuous W → HasCompactSupport W →
          Integrable (fun fixed => W fixed * RQ fixed) boundaryVolume ∧
            (∫ fixed, W fixed * RQ fixed ∂boundaryVolume) =
              factor * ∫ input, event.indicator Q input * W input.2
                ∂nonfullFixedRegularJointMeasure schedule originalPresentations epsilon ∧
            ∀ (profiles : target.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ),
              (∀ atom point, 0 ≤ profiles atom point) →
              (∀ atom, HasCompactSupport (profiles atom)) →
              (∀ atom, ∫ point, profiles atom point = 1) →
              Tendsto (fun scale : ℝ => factor * ∫ input,
                (event.indicator Q input * W input.2) *
                  (definition73AllEdgeProfileFluxProduct originalPresentations epsilon
                    (definition73ScaledLocalResidualProfiles profiles scale)
                    (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                      input.1.2)).toReal
                ∂((definition73RealAssociatedLebesgueVolume d target.incidence).prod
                  (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))))
                atTop (𝓝 (∫ fixed, W fixed * RQ fixed ∂boundaryVolume)) := by
  let target := componentRestrictionData sourceData wellFormed {component}
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have seven : target.incidence.edgeCount = 7 :=
    ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
      sourceData wellFormed component shape regular
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom,
      secondAtom, firstFixed, secondFixed, fixedDifferent, fixedShape, estimate⟩ :=
    ActualThirtyThreeASharpAmbientGain.exists_original_fixed_ports_sharp_ambient_norm_gain
      target targetWellFormed regular shape seven
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom,
    secondAtom, firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d originalPresentations schedule hd2 epsilon he tau hsmall
    upsilon hupsilon Cstar Q continuousQ compactQ
  dsimp only
  intro velocitySupport paperCases
  have gain := estimate d originalPresentations schedule hd2 epsilon he tau hsmall
    upsilon hupsilon Cstar Q continuousQ compactQ velocitySupport paperCases
  dsimp only at gain
  refine ⟨gain.1, gain.2, ?_⟩
  intro W continuousW compactW
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) hd2
  have pairing := ActualThirtyThreeASharpDomainRNPairing.integrable_and_integral_compact_sharp_domain
    target targetWellFormed regular shape seven originalPresentations schedule tau hd he
    Q continuousQ compactQ W continuousW compactW
  dsimp only at pairing
  refine ⟨pairing.1, pairing.2, ?_⟩
  intro profiles nonnegative compactProfiles unitMass
  exact ActualThirtyThreeAProfileLimitRNOutput.tendsto_compact_sharp_domain_native_output
    target targetWellFormed regular shape seven originalPresentations schedule tau hd he
    Q continuousQ compactQ W continuousW compactW profiles nonnegative compactProfiles unitMass

end

end Boltzmann.Molecule.ActualThirtyThreeAComponentSharpGain
