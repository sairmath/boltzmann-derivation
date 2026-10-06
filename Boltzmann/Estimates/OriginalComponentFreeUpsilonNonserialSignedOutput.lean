module

public import Boltzmann.Molecule.Definition93OriginalComponentNonserialGeometry
public import Boltzmann.Estimates.OriginalFreeUpsilonActualSignedRNPairing

/-!
# Original complete-component nonserial output at every printed exponent


Locked Definition7.3/(7.6), printed64--65, and Proposition9.3(2),
Case3, printed78--82, (9.23),(9.44)--(9.45). The SAME canonical whole
{33B}, all-C, seven-edge component and intrinsic original nonseriality
supply its genuine parent, child, unique bond, no-empty condition,
presentations and fixed carrier. Bond slots remain1/0; fixed slots
remain parent-top0/child-bottom1. No geometric provider is assumed.

The positive scale is chosen before epsilon and all component data.
The genuine presentations are chosen before the schedule, every real
0 < upsilon < 1/(6*d), real Cstar and the measurable unit-bounded test.
The free exponent is retained in both original gap hypotheses and the
literal coefficient-one logarithmic essential bound.

C1430 supplies the actual signed RN function and all native-L1 pairings.
The scheduled source, complete raw Q, ALL-fixed reader, original
normalization and signed clocks are unchanged. Both integrability facts
are conclusions, without finite source mass or global Q-L1 assumptions.
No profile convergence, arbitrary physical trace, unrestricted Delta,
four-case dispatcher or full Proposition9.3 closure is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentFreeUpsilonNonserialSignedOutput

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- Intrinsic original Case3 geometry supplies all geometric inputs of
the actual signed RN and native-L1 pairing theorem. The uniform scale
precedes the component and the genuine presentations precede the schedule,
free printed exponent and every test. -/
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
            (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
            (Cstar : ℝ)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_hQ : Measurable Q) (_bound : ∀ originalState, |Q originalState| ≤ 1)
            (_support : ∀ originalState, Q originalState ≠ 0 →
              originalState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              (∀ edge : target.incidence.Edge,
                ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
              (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ upsilon ≤
                  ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)),
          let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
          let nativeVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            definition73RestrictFixedPhase d target.incidence state.1
          let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
          let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
          let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
          let RQ := fun fixed => factor *
            ((plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal)
          Measurable RQ ∧
            eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal (epsilon ^ upsilon *
              |Real.log epsilon| ^ (4 * Cstar + 1)) ∧
            ∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => Q state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
                (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
                  factor * ∫ state, Q state * phi (reader state) ∂source := by
  obtain ⟨epsilon0, positive, atMostOne, actualOutput⟩ :=
    OriginalFreeUpsilonActualSignedRNPairing.exists_positive_scale_measurable_eLpNorm_and_pairing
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
  intro schedule upsilon hupsilon Cstar Q hQ bound support
  exact actualOutput epsilon he small upsilon hupsilon target targetWellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixedCarrier noEmpty
    schedule hCF hCG Cstar Q hQ bound support

end

end Boltzmann.Molecule.OriginalComponentFreeUpsilonNonserialSignedOutput
