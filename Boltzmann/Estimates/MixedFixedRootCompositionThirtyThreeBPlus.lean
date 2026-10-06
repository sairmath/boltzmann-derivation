module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBOutputLedger

/-!
# The same-Q law at the actual qualified PLUS observable

Locked arXiv:2408.07818v3, Definition 7.1 and (7.8) (printed pp. 63–64), the
PLUS magnitude with the corrected initial gain of Section 5 ((5.82)), Proposition
9.7 and (9.51) (p. 79), and Proposition 8.18 with (8.9) (p. 74).

The test is the ACTUAL qualified PLUS observable of GAIN's
`Proposition97Qualified.QualifiedSourceInput`, not a replacement:
`plusTest input = ENNReal.ofReal (input.originalPlusQ ·)`, i.e. the gain factor
`source.gain.factor d ε` exactly once, times the indicator of the physical
τ time domain, times the published bottom weight (the family's initial-link
value and the absolute original one-particle densities at the bottom ends'
start times).

* `measurable_originalPlusQ`: the observable is measurable for both families
  (the regular family's relaxed link factors are Borel in the link distances,
  the error family's link value is measurable by its admissibility field);
* `output_plus_eq_sum_coSpineB`: for a produced `Output` of a source without
  two atoms joined by two ov-segments, the normalized original integral of the
  PLUS observable equals the double sum over the word's leaves of the extended
  refined co-spine integrals (every `{33B}` component one node) of the SAME
  observable restricted to the leaf's two cells and read through the leaf's
  own deletion prefix, below the dimension's Case 3 threshold and under (9.23)
  on the leaf cell for the `{33B}` components of the word
  (`ThirtyThreeBSeparatedOnCell`; only the Case 3 leaves use it);
* the frozen output fields transported to the leaf blocks of the SAME refined
  spine: the once-gain equation (`output_spine_paidOnce`, from
  `output_refined_paidOnce` and the readback `blocks_outputCoSpineB`) and the
  classification (`output_spine_classified`, from `output_refined_classified`);
  the leaf cells are the word's own two cells (`wordCellTest`).

## Nonclaims

No (9.51) estimate is used or produced, no F^err assumption is added, and no
signed statement is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualNativeFreeSpine
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818
open ThirtyThreeB
open scoped ENNReal

noncomputable section

/-! ## Measurability of the actual PLUS observable -/

/-- The relaxed initial-link factor is Borel in the separation. -/
theorem measurable_initialLinkRelaxedFactor (convention : InitialLinkBoundaryConvention)
    (d : ℕ) (epsilon : ℝ) :
    Measurable (Boltzmann.Molecule.Section10.initialLinkRelaxedFactor convention d epsilon) := by
  unfold Boltzmann.Molecule.Section10.initialLinkRelaxedFactor
  apply Measurable.ite measurableSet_Iio measurable_const
  apply Measurable.ite measurableSet_Ioi measurable_const
  cases convention <;> exact measurable_const

section Plus

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

theorem measurable_linkValue (input : QualifiedSourceInput source family d epsilon) :
    Measurable input.linkValue := by
  cases family with
  | regular =>
      unfold QualifiedSourceInput.linkValue
      exact Finset.measurable_prod _ fun link _ =>
        (measurable_initialLinkRelaxedFactor _ d epsilon).comp
          (measurable_initialLinkDistance source.molecule.wellFormed input.labels link)
  | error => exact input.initialLinks.measurable_value

theorem measurable_bottomWeight (input : QualifiedSourceInput source family d epsilon) :
    Measurable input.bottomWeight := by
  unfold QualifiedSourceInput.bottomWeight
  refine ((measurable_linkValue input).comp
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      source.molecule.wellFormed.lineEndWellFormed input.labels d).measurable).mul ?_
  refine Finset.measurable_prod _ fun endEdge _ => ?_
  have phase : Measurable (fun bottom : Definition73BottomEndPhaseConfiguration d
      source.molecule.data.incidence =>
      ((bottom endEdge).1 + (definition73BottomEndStartTime input.lowest input.tau endEdge : ℝ) •
          (bottom endEdge).2, (bottom endEdge).2)) := by
    have point := measurable_pi_apply (X := fun _ : source.molecule.data.incidence.BottomEnd =>
      PhasePoint d) endEdge
    exact (point.fst.add (point.snd.const_smul
      (definition73BottomEndStartTime input.lowest input.tau endEdge : ℝ))).prodMk point.snd
  exact ((input.fA.measurable_phase _).comp phase).abs

/-- **The actual qualified PLUS observable is measurable.** -/
theorem measurable_originalPlusQ (input : QualifiedSourceInput source family d epsilon) :
    Measurable input.originalPlusQ := by
  unfold QualifiedSourceInput.originalPlusQ
  refine measurable_const.mul (Measurable.ite ?_ ?_ measurable_const)
  · exact (measurableSet_definition73RealAssociatedTimeDomain _ input.tau).preimage measurable_snd
  · exact (measurable_bottomWeight input).comp
      ((measurable_definition73BottomEndPhaseRestriction).comp
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).measurable.fst))

/-- The actual qualified PLUS observable, as a nonnegative test on the full
real variables. -/
def plusTest (input : QualifiedSourceInput source family d epsilon) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  fun state => ENNReal.ofReal (input.originalPlusQ state)

theorem measurable_plusTest (input : QualifiedSourceInput source family d epsilon) :
    Measurable (plusTest input) :=
  ENNReal.measurable_ofReal.comp (measurable_originalPlusQ input)

end Plus

/-! ## The same-Q law at the PLUS observable -/

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **(b) The qualified PLUS integral as a sum of extended refined co-spine
integrals of the SAME observable**, under (9.23) on the leaf cell for the
`{33B}` components of the word (an explicit hypothesis only there). -/
theorem output_plus_eq_sum_coSpineB (output : Output constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
          noTwo).2,
        IncomingWitnessB _ (geometry β b) orientations) ∧
      (0 < epsilon → epsilon ≤ nonserialThreshold d →
      ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (sourcePresentations :
          source.molecule.data.incidence.Definition73AtomBranchPresentationFamily),
        ThirtyThreeBSeparatedOnCell output sourceSchedule sourcePresentations (plusTest input)
          Set.univ →
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed sourcePresentations epsilon
            (plusTest input) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule sourcePresentations epsilon
                  (plusTest input) Set.univ β b)
              ∂selectedAngleMeasureB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := output_eq_sum_coSpineB_of_thirtyThreeB output select noTwo
  refine ⟨geometry, incoming, fun hepsilon small sourceSchedule sourcePresentations
    separated => ?_⟩
  have identity := law hepsilon small (plusTest input) (measurable_plusTest input) sourceSchedule
    sourcePresentations Set.univ MeasurableSet.univ separated
  rwa [Set.indicator_univ] at identity

/-- **The once-gain equation on the leaf blocks of the refined spine.** -/
theorem output_spine_paidOnce (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    source.gain.factor d epsilon =
      InitialGainAllocation.weight d epsilon
          (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)) *
        ((blocks (outputCoSpineB output leaf select noTwo).1).map fun atoms =>
          InitialGainAllocation.weight d epsilon
            (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) atoms)).prod := by
  rw [blocks_outputCoSpineB output leaf select noTwo, List.map_map]
  exact output_refined_paidOnce output leaf select

/-- **Every leaf block of the refined spine lies in a classified component**
of the leaf output, at that component's own position. -/
theorem output_spine_classified (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (atoms : Finset (output.word.target leaf.1).incidence.Atom)
    (member : atoms ∈ blocks (outputCoSpineB output leaf select noTwo).1) :
    ∃ block ∈ refinePlanB select (outputMolecule output.word leaf), block.atoms = atoms ∧
      ∃ X, (outputMolecule output.word leaf)[block.source]? = some X ∧ atoms ⊆ X.atoms ∧
        (InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take block.source) X ∨
          InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf)
            ((outputMolecule output.word leaf).take block.source) X ∨
          GoodnessContext.IsBad X) := by
  rw [blocks_outputCoSpineB output leaf select noTwo] at member
  obtain ⟨block, inPlan, same⟩ := List.mem_map.mp member
  obtain ⟨X, hX, inside, classified⟩ := output_refined_classified output leaf select block inPlan
  exact ⟨block, inPlan, same, X, hX, same ▸ inside, classified⟩

end Output

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
