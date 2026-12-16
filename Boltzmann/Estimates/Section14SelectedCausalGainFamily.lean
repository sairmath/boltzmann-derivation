module

public import Boltzmann.Estimates.Section14ReferenceCausalNearGain
public import Boltzmann.Estimates.Section14ReferenceCausalFarGain
public import Boltzmann.Estimates.Section14DistinctGainTerminals

/-!
# One actual distinct terminal family with causal gain indicators

The SAME recorded blocks and near/far case select a distinct actual family.
Its genuine native sources are chosen before q. Each case supplies an
explicit measurable binary envelope dominating that SAME q, unchanged by
every later-terminal substitution, with the proved every-boundary native
gain. The envelopes are chosen before fixed parameters and other terminal
inputs. Consumer: retaining earlier events in reverse integration for
(14.28)/P6.1. No whole-source identity is assumed or asserted here.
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

/-- The actual distinct near/far family has causal indicator envelopes,
with genuine uniform native gains of the envelopes themselves. -/
theorem exists_distinct_reference_causal_gain_family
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
      ∀ i : I,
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
          definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
        ∀ (tau : PositiveLayerWidth), epsilon ≤ Real.exp (-1) →
          epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
            (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
          epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold d target.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
          (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
          Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
          (∀ state, q state ≠ 0 →
            let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) (chosen i)
            value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
            ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
              ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
          (∀ state, q state ≠ 0 → ∀ atom,
            state ∈ (original atom).definition73RegularContactStateSet epsilon) →
          (∀ state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge (first i).port) (data.incidence.portEdge (second i).port) (branch i)) →
          ∃ envelope : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ,
            Measurable envelope ∧
            (∀ state, envelope state = 0 ∨ envelope state = 1) ∧
            (∀ state, |q state| ≤ envelope state) ∧
            (∀ (later : TerminalComponent tree),
              terminalEquivFin tree (chosen i) < terminalEquivFin tree later →
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                (inputs : ∀ part : TerminalComponent tree,
                  Definition73RealAssociatedVariables d (terminalData tree part).incidence)
                (one two : Definition73AllEdgeRealAssociatedVariables d (terminalData tree later).incidence),
                envelope (reassemble tree d fixed inputs later one) =
                  envelope (reassemble tree d fixed inputs later two)) ∧
          ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : ∀ part : TerminalComponent tree,
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            let localQ := fun state => envelope (reassemble tree d fixed inputs (chosen i) state)
            let native := source i (terminalFixedParameters tree d fixed inputs (chosen i))
            let bound := epsilon ^ initialLinkUpsilon d *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
            Integrable localQ native ∧
              |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, localQ state ∂native| ≤ bound ∧
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro tree
  choose refs nearFactory using fun i => exists_reference_causal_near_gain data wf regular blocks T start
    record shapes (index i) (first i) (second i) (notSame i) original
  refine ⟨refs, ?_⟩
  intro branch chosen
  have distinct := section14_distinct_gain_terminals data wf regular blocks T start record shapes
    index refs (fun i => (first i).port) (fun i => (second i).port) pairs branch
  refine ⟨distinct.1, distinct.2, ?_⟩
  intro d dimension epsilon positive
  suffices localFactory : ∀ i : I, ∃ (p : (terminalData tree (chosen i)).incidence.Definition73AtomBranchPresentationFamily)
      (K : Kernel (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
        (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence)),
      let target := terminalData tree (chosen i)
      let schedule := (terminalWellFormed tree (chosen i)).parentAcyclic.definition73AtomLinearization
      IsSFiniteKernel K ∧
        (∀ test : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable test →
          (∫⁻ state, test (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
            ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂K fixed ∂volume) ∧
        (∀ fixed, ∀ᵐ state ∂K fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
        ∀ (tau : PositiveLayerWidth), epsilon ≤ Real.exp (-1) →
          epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
            (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
          epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold d target.layers.bounds.ellHi (tau.1 : ℝ) →
        ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
          (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
          Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
          (∀ state, q state ≠ 0 →
            let value := terminalState tree d (definition73RestrictFixedPhase d data.incidence state.1)
              (definition73RestrictStarPhase d data.incidence state.1, state.2) (chosen i)
            value.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
            ∀ edge, ‖(value.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
              ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
          (∀ state, q state ≠ 0 → ∀ atom,
            state ∈ (original atom).definition73RegularContactStateSet epsilon) →
          (∀ state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
            (data.incidence.portEdge (first i).port) (data.incidence.portEdge (second i).port) (branch i)) →
          ∃ envelope : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ,
            Measurable envelope ∧
            (∀ state, envelope state = 0 ∨ envelope state = 1) ∧
            (∀ state, |q state| ≤ envelope state) ∧
            (∀ (later : TerminalComponent tree),
              terminalEquivFin tree (chosen i) < terminalEquivFin tree later →
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
                (inputs : ∀ part : TerminalComponent tree,
                  Definition73RealAssociatedVariables d (terminalData tree part).incidence)
                (one two : Definition73AllEdgeRealAssociatedVariables d (terminalData tree later).incidence),
                envelope (reassemble tree d fixed inputs later one) =
                  envelope (reassemble tree d fixed inputs later two)) ∧
          ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : ∀ part : TerminalComponent tree,
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            let localQ := fun state => envelope (reassemble tree d fixed inputs (chosen i) state)
            let native := K (terminalFixedParameters tree d fixed inputs (chosen i))
            let bound := epsilon ^ initialLinkUpsilon d *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
            Integrable localQ native ∧
              |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, localQ state ∂native| ≤ bound ∧
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound by
    choose p K law using localFactory
    exact ⟨p, K, law⟩
  intro i
  by_cases near : branch i = 0
  · have chosen_eq : chosen i = terminalOfOriginalAtom tree (refs i).creator := by
      simp only [chosen, ite_eq_left near]
    rw [chosen_eq]
    obtain ⟨_one, _port, p, _owner, _fixedPort, _fixedShape, _bottom, _top, factory⟩ := nearFactory i
    obtain ⟨K, sfinite, joint, readback, gain⟩ := factory d dimension epsilon positive
    refine ⟨p, K, sfinite, joint, readback, ?_⟩
    intro tau smallLog small _smallFar Cx Cv centers q measurableQ bounded support contacts cases
    have nearEvent : (GoodnessContext.mk epsilon (Function.support q) data.links data.layers).PositionsNear
        (data.incidence.portEdge (first i).port) (data.incidence.portEdge (second i).port) := by
      intro state nonzero
      have event := cases state nonzero
      simpa only [nearFarCases, near, Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq] using event
    obtain ⟨selected, location, dominates, envelopeGain⟩ :=
      gain tau smallLog small Cx Cv centers q measurableQ bounded support contacts nearEvent
    let envelope := Section14CausalNearEnvelope.envelope tree d
      (terminalOfOriginalAtom tree (refs i).creator) tau centers (|Real.log epsilon| ^ Cx)
      (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location
    refine ⟨envelope, Section14CausalNearEnvelope.measurable_envelope tree d _ tau centers _ _ _ selected location,
      ?_, dominates, ?_, envelopeGain⟩
    · intro state
      dsimp only [envelope, Section14CausalNearEnvelope.envelope]
      split_ifs <;> simp only [or_true, true_or, eq_self]
    · intro later before fixed inputs one two
      exact Section14CausalNearEnvelope.envelope_reassemble_later tree d _ later before tau centers
        _ _ _ selected location fixed inputs one two
  · have far : branch i = 1 := by omega
    have chosen_eq : chosen i = terminalOfOriginalAtom tree (pairs i).firstAtom := by
      simp only [chosen, ite_eq_right near]
    rw [chosen_eq]
    let terminal := terminalOfOriginalAtom tree (pairs i).firstAtom
    let p := terminalPresentations tree original terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    obtain ⟨F, G, firstPort, secondPort, _different, _exhaustive, _firstAtom, _secondAtom,
        _firstFixed, _secondFixed, _fixedDifferent, _fixedShape, factory⟩ :=
      exists_reference_causal_far_gain data wf regular blocks T start record shapes (index i)
        (first i).port (second i).port (pairs i) original
    obtain ⟨K, sfinite, joint, contact, gain⟩ := factory d dimension epsilon positive p schedule
    refine ⟨p, K, sfinite, joint, fun fixed => (contact fixed).mono (fun _ h => h.1), ?_⟩
    intro tau smallLog _smallNear small Cx Cv centers q measurableQ bounded support contacts cases
    have farEvent : ∀ state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
        (data.incidence.portEdge (first i).port) (data.incidence.portEdge (second i).port) 1 := by
      intro state nonzero
      simpa only [far] using cases state nonzero
    have result := gain tau smallLog small Cv (|Real.log epsilon| ^ Cx) centers q measurableQ bounded
      (fun state nonzero => by simpa only [Section14CausalNearEnvelope.originalRead] using support state nonzero)
      contacts farEvent
    let envelope := Section14CausalFarEnvelope.envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
      (|Real.log epsilon| ^ Cv) epsilon (initialLinkUpsilon d) F G firstPort secondPort
    refine ⟨envelope, Section14CausalFarEnvelope.measurable_envelope tree d terminal tau centers _ _
      epsilon _ F G firstPort secondPort, ?_, result.1, ?_, result.2⟩
    · intro state
      dsimp only [envelope, Section14CausalFarEnvelope.envelope]
      split_ifs <;> simp only [or_true, true_or, eq_self]
    · intro later before fixed inputs one two
      exact Section14CausalFarEnvelope.envelope_reassemble_later tree d terminal tau centers _ _
        epsilon _ F G firstPort secondPort later before fixed inputs one two

end
end Boltzmann.Molecule.Section14TerminalTest
