module

public import Boltzmann.Molecule.Definition93OriginalComponentSerialGeometry
public import Boltzmann.Estimates.OriginalSerialSignedRNPairing

/-!
# Original complete-component Case 1 signed boundary output


Locked Definition7.3/(7.6), printed64--65, and Proposition9.3(2),
Case1, printed79--80, (9.23), (9.30)--(9.34). The SAME canonical complete
component is whole {33B}, C-only and seven-edge, with both original
fixed ends serial with the common edge. Actual parent/child, unique
bond, no-empty condition and genuine presentations are derived. BOTH
original fixed ports are placed at slot0; seriality forces bond slots0/0.
The complete fixed carrier is retained before every schedule and test.

The positive scale depends only on dimension, a native reference normal
and layer width, before epsilon or component geometry. The input is
measurable and unit bounded, with unchanged original speed, strict time
domain, signed-clock gap and all distinct incident velocity gaps. The
actual scheduled source, epsilon factor, native ALL-fixed RN function,
coefficient-one logarithmic gain and every native-L1 pairing are retained.

No reflected-time law, prescribed physical fiber or unrestricted Delta
identity is supplied. The existing Case1 analytic theorem and generic
positive-weight pairing are reused without another analytic premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentSerialSignedOutput

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- Genuine original component geometry supplies the actual Case1 signed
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
            target.incidence.SerialPortsAt fixed bondPort),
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
              edge = (presentations G).bottomEdgeAtSlot 0) ∧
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
              |Real.log epsilon| ^ (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)) ∧
            ∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => Q state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
                (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
                  factor * ∫ state, Q state * phi (reader state) ∂source := by
  let unitVolume :=
    (volume : Measure (Submodule.span ℝ {(n0 : Velocity d)})ᗮ) (Metric.closedBall 0 1)
  let K : ℝ := ((2 : ℝ) ^ (d - 1) * unitVolume.toReal) ^ 2 * (tau.1 : ℝ) ^ 2
  let epsilon0 : ℝ := Real.exp (-(max 1 K))
  have positive : 0 < epsilon0 := Real.exp_pos _
  have atMostOne : epsilon0 ≤ 1 := by
    change Real.exp (-(max 1 K)) ≤ 1
    exact Real.exp_le_one_iff.mpr (by linarith only [le_max_left (1 : ℝ) K])
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven serialCase
  let target := componentRestrictionData sourceData wellFormed {component}
  obtain ⟨targetWellFormed, noEmpty, F, G, bond, presentations, _fixedF, _fixedG,
      different, exhaustive, parent, bondForm, uniqueBond, hCF, hCG,
      _fixedFAtom, _fixedGAtom, _fixedFSide, _fixedGSide, _fixedFForm, _fixedGForm,
      _firstRead, _secondRead, firstBond, secondBond, _fixedDifferent, fixedCarrier⟩ :=
    OriginalComponentSerialGeometry.exists_original_serial_geometry
      sourceData wellFormed component shape allC seven serialCase
  refine ⟨F, G, bond, presentations, different, exhaustive, parent, uniqueBond,
    firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule upsilon hupsilon Cstar Q hQ bound support
  exact OriginalSerialSignedRNPairing.measurable_eLpNorm_and_pairing
    target targetWellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixedCarrier noEmpty schedule hCF hCG hd he n0 tau small
    upsilon hupsilon Cstar Q hQ bound support

end

end Boltzmann.Molecule.OriginalComponentSerialSignedOutput
