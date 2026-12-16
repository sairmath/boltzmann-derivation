module

public import Boltzmann.Estimates.Section14SelectedCausalGainFamily

/-!
# The actual product majorant for the SAME Section 14 subcase

Choose the causal envelope family at the same q before any fixed input.
Every factor is an actual binary near/far event; therefore q nonzero forces
ALL factors to equal one. Their product really dominates |q| pointwise.
The entire strictly earlier product is unchanged during later integration,
and every factor retains its genuine native gain. Consumer: the ordered
integral step of (14.28)/P6.1. No coupled-integral product identity is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition ActualTerminalLocalLaws
open scoped ENNReal
noncomputable section

/-- One actual binary envelope product dominates the SAME original q,
retains all earlier events and has genuine uniform native factor gains. -/
theorem exists_distinct_causal_envelope_product
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (record : T.steps = (List.ofFn fun i => (blocks i).steps).flatten)
    (shapes : ∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
    {I : Type*} [Fintype I] (index : I ↪ Fin n)
    (first second : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps)
    (notSame : ∀ i, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first i).port)
      (data.incidence.portEdge (second i).port))
    (pairs : (i : I) → Section14FirstPairWitness data.incidence (blocks (index i)).steps
      (first i).port (second i).port)
    (original : data.incidence.Definition73AtomBranchPresentationFamily) :
    let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
    ∃ refs : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps,
    ∀ branch : I → Fin 2,
      let chosen := fun i => terminalOfOriginalAtom tree
        (if branch i = 0 then (refs i).creator else (pairs i).firstAtom)
      Function.Injective chosen ∧ (Finset.univ.image chosen).card = Fintype.card I ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∃ (presentations : (i : I) → (terminalData tree (chosen i)).incidence.Definition73AtomBranchPresentationFamily)
        (source : (i : I) → Kernel
          (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence)),
      (∀ i : I,
        let target := terminalData tree (chosen i)
        let schedule := (terminalWellFormed tree (chosen i)).parentAcyclic.definition73AtomLinearization
        IsSFiniteKernel (source i) ∧
        (∀ test : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable test →
          (∫⁻ state, test (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure (presentations i) epsilon) =
            ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂source i fixed ∂volume) ∧
        (∀ fixed, ∀ᵐ state ∂source i fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed)) ∧
      ∀ (tau : PositiveLayerWidth), epsilon ≤ Real.exp (-1) →
        epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
          (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
        (∀ i, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d (terminalData tree (chosen i)).layers.bounds.ellHi (tau.1 : ℝ)) →
      ∀ (Cx Cv : ℝ) (centers : (i : I) → (terminalData tree (chosen i)).incidence.Edge → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
        Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
        (∀ i state, q state ≠ 0 →
          let value := Section14CausalNearEnvelope.originalRead tree d (chosen i) state
          value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree (chosen i)).layers tau ∧
            ∀ edge, ‖(value.1 edge).1 - centers i edge‖ ≤ |Real.log epsilon| ^ Cx ∧
              ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
        (∀ state, q state ≠ 0 → ∀ atom,
          state ∈ (original atom).definition73RegularContactStateSet epsilon) →
        (∀ i state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
          (data.incidence.portEdge (first i).port) (data.incidence.portEdge (second i).port) (branch i)) →
      ∃ envelope : I → Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ,
        (∀ i, Measurable (envelope i) ∧ (∀ state, envelope i state = 0 ∨ envelope i state = 1)) ∧
        (∀ state, |q state| ≤ ∏ i, envelope i state) ∧
        (∀ (later : TerminalComponent tree)
          (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (inputs : ∀ part : TerminalComponent tree,
            Definition73RealAssociatedVariables d (terminalData tree part).incidence)
          (one two : Definition73AllEdgeRealAssociatedVariables d (terminalData tree later).incidence),
          (∏ i ∈ Finset.univ.filter (fun i => terminalEquivFin tree (chosen i) < terminalEquivFin tree later),
            envelope i (reassemble tree d fixed inputs later one)) =
          ∏ i ∈ Finset.univ.filter (fun i => terminalEquivFin tree (chosen i) < terminalEquivFin tree later),
            envelope i (reassemble tree d fixed inputs later two)) ∧
        ∀ (i : I) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (inputs : ∀ part : TerminalComponent tree,
            Definition73RealAssociatedVariables d (terminalData tree part).incidence),
          let target := terminalData tree (chosen i)
          let localQ := fun state => envelope i (reassemble tree d fixed inputs (chosen i) state)
          let native := source i (terminalFixedParameters tree d fixed inputs (chosen i))
          let bound := epsilon ^ initialLinkUpsilon d *
            |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
          Integrable localQ native ∧
            |definition73AssociatedEpsilonFactor d target.incidence epsilon *
              ∫ state, localQ state ∂native| ≤ bound ∧
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
              (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro tree
  obtain ⟨refs, factory⟩ := exists_distinct_reference_causal_gain_family data wf regular blocks T start
    record shapes index first second notSame pairs original
  refine ⟨refs, ?_⟩
  intro branch chosen
  have branchFactory := factory branch
  refine ⟨branchFactory.1, branchFactory.2.1, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨presentations, source, law⟩ := branchFactory.2.2 d dimension epsilon positive
  refine ⟨presentations, source, fun i => ⟨(law i).1, (law i).2.1, (law i).2.2.1⟩, ?_⟩
  intro tau smallLog smallNear smallFar Cx Cv centers q measurableQ bounded support contacts cases
  choose envelope measurable binary dominates causal gain using fun i =>
    (law i).2.2.2 tau smallLog smallNear (smallFar i) Cx Cv (centers i) q measurableQ bounded
      (fun state nonzero => by
        simpa only [Section14CausalNearEnvelope.originalRead] using support i state nonzero)
      contacts (cases i)
  refine ⟨envelope, fun i => ⟨measurable i, binary i⟩, ?_, ?_, gain⟩
  · intro state
    by_cases zero : q state = 0
    · rw [zero, abs_zero]
      apply Finset.prod_nonneg
      intro i _member
      rcases binary i state with h | h <;> simp only [h, le_refl, zero_le_one]
    · have ones : ∀ i, envelope i state = 1 := by
        intro i
        rcases binary i state with h | h
        · have vanished : |q state| ≤ 0 := (dominates i state).trans_eq h
          exact False.elim (zero (abs_eq_zero.mp (le_antisymm vanished (abs_nonneg _))))
        · exact h
      rw [Finset.prod_eq_one (fun i _member => ones i)]
      exact (bounded state).2
  · intro later fixed inputs one two
    apply Finset.prod_congr rfl
    intro i member
    exact causal i later (Finset.mem_filter.mp member).2 fixed inputs one two

end
end Boltzmann.Molecule.Section14TerminalTest
