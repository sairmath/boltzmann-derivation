module

public import Boltzmann.Molecule.Definition93OriginalComponentNonserialGeometry
public import Boltzmann.Estimates.OriginalNonserialCCActualSignedRNPairing

/-!
# Original complete-component Case 3 signed native boundary output


Locked Definition7.3/(7.6), printed64--65, and Proposition9.3(2),
Case3, printed81--82. On the SAME canonical whole {33B}, all-C,
seven-edge component, intrinsic nonseriality supplies the actual parent,
child, unique bond, no-empty condition, presentations and fixed carrier.
The original bond slots are1/0 and fixed slots are top0/bottom1.

The existing actual measurable unit-test RN theorem, not a continuous
paper-box/profile theorem, supplies the signed essential estimate and
every measurable native-L1 pairing. Its original canonical upsilon,
real logarithmic exponent, signed clocks and complete raw test are kept.
No actual source law, Jacobian, finite source mass or global Q-L1 is
assumed. This weaker native marginal endpoint makes no common-profile
limit or every-prescribed physical conditional-fiber assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentNonserialSignedOutput

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- Intrinsic original Case3 geometry supplies all geometric inputs of
the actual signed RN and native-L1 pairing theorem. The uniform scale
precedes the component and the genuine presentations precede every test. -/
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
            (Cstar : ℝ)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_hQ : Measurable Q) (_bound : ∀ originalState, |Q originalState| ≤ 1)
            (_support : ∀ originalState, Q originalState ≠ 0 →
              originalState.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
              (∀ edge : target.incidence.Edge,
                ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
              (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ RawIncidence.upsilon d ≤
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
            eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
              |Real.log epsilon| ^ (4 * Cstar + 1)) ∧
            ∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => Q state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
                (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
                  factor * ∫ state, Q state * phi (reader state) ∂source := by
  obtain ⟨epsilon0, positive, atMostOne, actualOutput⟩ :=
    OriginalNonserialCCActualSignedRNPairing.exists_positive_scale_measurable_eLpNorm_and_pairing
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
  intro schedule Cstar Q hQ bound support
  exact actualOutput epsilon he small target targetWellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixedCarrier noEmpty
    schedule hCF hCG Cstar Q hQ bound support

end

end Boltzmann.Molecule.OriginalComponentNonserialSignedOutput
