module

public import Boltzmann.Molecule.OriginalPointwiseNondegenerateCell
public import Boltzmann.Estimates.OriginalComponentAllSerialCasesSignedOutput

/-!
# Actual component signed output restricted to the literal nondegenerate event


Locked Definition7.3/(7.6), Proposition9.3(2)/(9.23), Definition8.9 and
Definition9.4. The existing four-case theorem chooses its scale before
epsilon and geometry, and its genuine original presentations before Q.
The selected test is exactly the original Q times the strict-gap event
on the SAME all-edge/signed-clock carrier. Its measurability and all lower
gap bounds are derived, with no splitting-data or cell-invariant premise.

The original normalized signed RN representative, maximum of the three
full REAL logarithmic exponents, and every native-L1 pairing are retained.
No continuity, compactness or global source-finiteness premise is added.
This estimates only the explicitly restricted test. It does not assert
that an algorithm selects the event, discard its complementary branch,
or provide a profile or prescribed physical-fiber identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNondegenerateEventSignedOutput

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- The literal original nondegenerate event supplies all required gap
support for the genuine four-case component signed native output. -/
theorem exists_positive_scale_component_event_signed_output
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
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_hQ : Measurable Q) (_bound : ∀ originalState, |Q originalState| ≤ 1)
            (_support : ∀ state, Q state ≠ 0 →
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                ∀ edge : target.incidence.Edge,
                  ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar),
          let selected := (OriginalPointwiseNondegenerateCell.cell F G epsilon).indicator Q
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
  obtain ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
      different, exhaustive, parent, uniqueBond, firstBond, secondBond,
      fixedCarrier, output⟩ :=
    originalOutput epsilon he small sourceData wellFormed component shape allC seven
  refine ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
    different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule Cstar Q hQ bound support
  let event := OriginalPointwiseNondegenerateCell.cell (d := d) F G epsilon
  have selectedMeasurable : Measurable (event.indicator Q) :=
    hQ.indicator (OriginalPointwiseNondegenerateCell.measurableSet_cell F G epsilon)
  have selectedBound : ∀ state, |event.indicator Q state| ≤ 1 := by
    intro state
    by_cases member : state ∈ event
    · simpa only [Set.indicator_of_mem member] using bound state
    · simp only [Set.indicator_of_notMem member, abs_zero, zero_le_one]
  apply output schedule Cstar (event.indicator Q) selectedMeasurable selectedBound
  intro state nonzero
  have member : state ∈ event := by
    by_contra outside
    exact nonzero (Set.indicator_of_notMem outside Q)
  have originalNonzero : Q state ≠ 0 := by
    simpa only [Set.indicator_of_mem member] using nonzero
  obtain ⟨inDomain, speedCap⟩ := support state originalNonzero
  refine ⟨inDomain, speedCap, member.1.le, ?_⟩
  intro atom edge edge' differentEdges incident incident'
  exact (member.2 atom edge edge' differentEdges incident incident').le

end

end Boltzmann.Molecule.OriginalNondegenerateEventSignedOutput
