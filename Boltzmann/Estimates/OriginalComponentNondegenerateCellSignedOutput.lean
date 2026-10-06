module

public import Boltzmann.Molecule.PointwiseNondegenerateSerialSupport
public import Boltzmann.Estimates.OriginalComponentAllSerialCasesSignedOutput

/-!
# Original complete-component signed output on a nondegenerate cell


Locked Definition 7.3/(7.6), printed 64--65, Proposition 9.3(2) and (9.23),
printed 78--82, and Definition 9.4, printed 83--84.  The existing four-case
theorem chooses its positive scale before epsilon and component geometry,
then chooses actual atoms, bond and presentations before the cell or test.
This consumer retains those witnesses and the original normalized signed
native RN output for the SAME `cell.indicator Q`.

Measurability and the unit bound of the indicator are derived.  Its strict
time domain and speed cap come from the original Q; its clock gap and ALL
incident-edge gaps follow from the actual pointwise nondegeneracy predicates
and explicitly matching scale, velocity and signed-time readers.  Both
C-kinds are derived from the existing all-C component hypothesis.

The exponent is the maximum of the three full real logarithmic exponents,
including when Cstar is negative.  The native-L1 test pairing and both
product-integrability conclusions are unchanged.  No gap-support or output
premise is supplied; the pointwise cell invariant remains explicit.  There
is no assertion that an algorithm selects such cells, no replacement by
legacy existential goodness, and no prescribed physical-fiber/profile law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentNondegenerateCellSignedOutput

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- The actual four-case native signed output for a measurable nondegenerate
cell of the original complete component, with its unchanged original test. -/
theorem exists_positive_scale_component_cell_signed_output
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
            (Cstar : ℝ)
            (cell : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence))
            (_hcell : MeasurableSet cell)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_hQ : Measurable Q) (_bound : ∀ originalState, |Q originalState| ≤ 1)
            (data : Definition73AllEdgeRealAssociatedVariables d target.incidence →
              target.incidence.SplittingData d)
            (_sameScale : ∀ state ∈ cell, (data state).eps = epsilon)
            (_sameVelocity : ∀ state ∈ cell, ∀ edge : target.incidence.Edge,
              (data state).v edge = (state.1 edge).2)
            (_sameSignedTime : ∀ state ∈ cell, ∀ atom : target.incidence.Atom,
              (data state).t atom = state.2 atom)
            (_cellNondegenerate : ∀ state ∈ cell,
              ¬ target.incidence.definition1216WeaklyDegenerateAtom (data state) F ∧
              ¬ target.incidence.definition1216WeaklyDegenerateAtom (data state) G ∧
              ¬ target.incidence.definition1216WeaklyDegeneratePair (data state) F G)
            (_support : ∀ state, Q state ≠ 0 →
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar),
          let selected := cell.indicator Q
          let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
          let nativeVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            definition73RestrictFixedPhase d target.incidence state.1
          let plus := (source.withDensity (fun state => ENNReal.ofReal (selected state))).map reader
          let minus := (source.withDensity (fun state => ENNReal.ofReal (-selected state))).map reader
          let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
          let RQ := fun fixed => factor *
            ((plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal)
          Measurable RQ ∧
            eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
              |Real.log epsilon| ^
                (max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
                  (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1)))) ∧
            ∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => selected state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
                (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
                  factor * ∫ state, selected state * phi (reader state) ∂source := by
  classical
  obtain ⟨epsilon0, positive, atMostOne, originalOutput⟩ :=
    OriginalComponentAllSerialCasesSignedOutput.exists_positive_scale_component_signed_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven
  let target := componentRestrictionData sourceData wellFormed {component}
  obtain ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
      different, exhaustive, parent, uniqueBond, firstBond, secondBond,
      fixedCarrier, output⟩ :=
    originalOutput epsilon he small sourceData wellFormed component shape allC seven
  refine ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
    different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule Cstar cell hcell Q hQ bound data sameScale sameVelocity
    sameSignedTime cellNondegenerate support
  have selectedMeasurable : Measurable (cell.indicator Q) := hQ.indicator hcell
  have selectedBound : ∀ state, |cell.indicator Q state| ≤ 1 := by
    intro state
    by_cases member : state ∈ cell
    · simpa only [Set.indicator_of_mem member] using bound state
    · simp only [Set.indicator_of_notMem member, abs_zero, zero_le_one]
  exact output schedule Cstar (cell.indicator Q) selectedMeasurable selectedBound
    (PointwiseNondegenerateSerialSupport.indicator_support_of_pointwise_nondegenerate
      F G different exhaustive (allC F) (allC G) bond parent epsilon
      (|Real.log epsilon| ^ Cstar) target.layers tau cell Q data
      sameScale sameVelocity sameSignedTime cellNondegenerate support)

end

end Boltzmann.Molecule.OriginalComponentNondegenerateCellSignedOutput
