module

public import Boltzmann.Molecule.Definition93OriginalComponentCrossBottomGeometry
public import Boltzmann.Estimates.OriginalCrossBottomSignedRNPairing

/-!
# Original complete-component Case 2 signed boundary output


Locked Definition7.3/(7.6), printed64--65, and Proposition9.3(2),
Case2, printed80--81, (9.23), (9.35)--(9.40). The SAME canonical complete
component is assumed whole {33B}, C-only and seven-edge, with the original
top-fixed/serial and bottom-fixed/nonserial port relation. Its parent,
child, unique bond, genuine presentations, bond slots0/0, complete fixed
top0/bottom1 carrier and no-empty condition are derived, not supplied.
The presentations are chosen before every schedule, exponent and test.

The scale is the literal minimum of 1/64 and the native ball/sphere
logarithmic threshold, chosen before epsilon and all component geometry.
The input is merely measurable and unit bounded, with the unchanged
original speed, time-domain, clock-gap and distinct-incident-velocity-gap
support. Both signed clocks, the actual source, its associated factor,
native ALL-fixed RN function and all native-L1 pairings are retained.

This is the literal top-serial Case2 consumer, not its reflected fourth
orientation, a physical prescribed fiber, or an unrestricted Delta law.
The imported pairing proof reuses the existing generic pairing lemma;
this file adds no further analytic premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentCrossBottomSignedOutput

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- Genuine original component geometry supplies the actual Case2 signed
RN representative and every measurable native-L1 boundary pairing. -/
theorem exists_positive_scale_component_signed_output
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
        (component : sourceData.incidence.MoleculeComponent)
        (_shape : (componentRestrictionData
          sourceData wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
        (_allC : (componentRestrictionData sourceData wellFormed {component}).IsCMolecule)
        (_seven : (componentRestrictionData
          sourceData wellFormed {component}).incidence.edgeCount = 7)
        (_serialCase : let target := componentRestrictionData sourceData wellFormed {component}
          ∀ fixed bondPort : target.incidence.Port,
            target.incidence.edgeForm (target.incidence.portEdge fixed) = .nonemptyEnd .fixed →
            target.incidence.edgeForm (target.incidence.portEdge bondPort) = .bond →
            target.incidence.portAtom fixed = target.incidence.portAtom bondPort →
            (target.incidence.SerialPortsAt fixed bondPort ↔
              target.incidence.portSide fixed = .top)),
      let target := componentRestrictionData sourceData wellFormed {component}
      ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
          F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
          target.incidence.ParentVia bond F G ∧
          (∀ edge : target.incidence.Edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
          (presentations F).bottomEdgeAtSlot 0 = bond ∧
          (presentations G).topEdgeAtSlot 0 = bond ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot 1) ∧
          ∀ (schedule : target.incidence.Definition73AtomLinearization)
            (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
            (Cstar : ℝ)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_hQ : Measurable Q) (_bound : ∀ originalState, |Q originalState| ≤ 1)
            (_support : ∀ originalState, Q originalState ≠ 0 →
              (∀ edge : target.incidence.Edge,
                ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              originalState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
              (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)),
          let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
          let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            definition73RestrictFixedPhase d target.incidence state.1
          let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
          let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
          let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
          let RQ := fun fixed => factor *
            ((plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal)
          Measurable RQ ∧
            eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal (epsilon ^ upsilon *
              |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1)) ∧
            ∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => Q state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
                (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
                  factor * ∫ state, Q state * phi (reader state) ∂source := by
  let unitVolume :=
    (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ) (Metric.closedBall 0 1)
  let S := (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ).toSphere Set.univ
  let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
  let epsilon0 : ℝ := min (1 / 64) (Real.exp (-(max 1 K)))
  have positive : 0 < epsilon0 :=
    lt_min (by norm_num) (Real.exp_pos _)
  have atMostOne : epsilon0 ≤ 1 :=
    (min_le_left _ _).trans (by norm_num)
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven serialCase
  let target := componentRestrictionData sourceData wellFormed {component}
  obtain ⟨targetWellFormed, noEmpty, F, G, bond, presentations, _fixedF, _fixedG,
      different, exhaustive, parent, bondForm, uniqueBond, hCF, hCG,
      _fixedFAtom, _fixedGAtom, _fixedFSide, _fixedGSide, _fixedFForm, _fixedGForm,
      _firstRead, _secondRead, firstBond, secondBond, _fixedDifferent, fixedCarrier⟩ :=
    OriginalComponentCrossBottomGeometry.exists_original_cross_bottom_geometry
      sourceData wellFormed component shape allC seven serialCase
  refine ⟨F, G, bond, presentations, different, exhaustive, parent, uniqueBond,
    firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule upsilon hupsilon Cstar Q hQ bound support
  exact OriginalCrossBottomSignedRNPairing.measurable_eLpNorm_and_pairing
    target targetWellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixedCarrier noEmpty schedule hCF hCG hd he n0 tau small
    upsilon hupsilon Cstar Q hQ bound support

end

end Boltzmann.Molecule.OriginalComponentCrossBottomSignedOutput
