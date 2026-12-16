module

public import Boltzmann.Estimates.Section14ReferenceNearCommonGain
public import Boltzmann.Estimates.Section14ReferenceFarCommonGain
public import Boltzmann.Estimates.Section14DistinctGainTerminals

/-!
# One actual distinct near/far terminal family with genuine native gains

Choose each near reference once from its actual block, before analytical
parameters. In each literal near/far subcase select that Three or the
recorded 33A pair from the SAME block. The existing disjoint-row theorem
proves injectivity and exact cardinality of this very family. Its native
kernels are independently supplied by the existing C/O/33A factories and
chosen before the full original q. Every kernel retains its joint source
law and every-boundary readback. The SAME q receives a uniform paper
upsilon gain with one common logarithmic power at every actual boundary.
Consumer: the reserved gain terminals and their product in (14.28)/P6.1.
No whole-source composition or integral-product estimate is assumed.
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

/-- A single distinct actual terminal family simultaneously carries the
near/far case gains for the SAME q, with exact source and readback laws. -/
theorem exists_distinct_reference_gain_family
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
          ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : ∀ part : TerminalComponent tree,
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            let localQ := fun state => q (reassemble tree d fixed inputs (chosen i) state)
            let native := source i (terminalFixedParameters tree d fixed inputs (chosen i))
            let bound := epsilon ^ initialLinkUpsilon d *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)
            Integrable localQ native ∧
              |definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, localQ state ∂native| ≤ bound ∧
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                (∫⁻ state, ENNReal.ofReal |localQ state| ∂native) ≤ ENNReal.ofReal bound := by
  intro tree
  choose refs nearFactory using fun i => exists_reference_near_common_gain data wf regular blocks T start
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
          ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (inputs : ∀ part : TerminalComponent tree,
              Definition73RealAssociatedVariables d (terminalData tree part).incidence),
            let localQ := fun state => q (reassemble tree d fixed inputs (chosen i) state)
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
    intro tau smallLog small _smallFar Cx Cv centers q measurableQ bounded support contacts cases fixed inputs
    apply gain tau smallLog small Cx Cv centers q measurableQ bounded support contacts _ fixed inputs
    intro state nonzero
    have event := cases state nonzero
    simpa only [nearFarCases, near, Fin.isValue, ↓reduceIte, Set.mem_ofPred_eq] using event
  · have far : branch i = 1 := by omega
    have chosen_eq : chosen i = terminalOfOriginalAtom tree (pairs i).firstAtom := by
      simp only [chosen, ite_eq_right near]
    rw [chosen_eq]
    let terminal := terminalOfOriginalAtom tree (pairs i).firstAtom
    let p := terminalPresentations tree original terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    obtain ⟨K, sfinite, joint, contact, gain⟩ := exists_reference_far_common_gain data wf regular blocks T
      start record shapes (index i) (first i).port (second i).port (pairs i) d dimension epsilon positive
      original p schedule
    refine ⟨p, K, sfinite, joint, fun fixed => (contact fixed).mono (fun _ h => h.1), ?_⟩
    intro tau smallLog _smallNear small Cx Cv centers q measurableQ bounded support contacts cases fixed inputs
    apply gain tau smallLog small Cv (|Real.log epsilon| ^ Cx) centers q measurableQ bounded support contacts
      _ fixed inputs
    intro state nonzero
    simpa only [far] using cases state nonzero

end
end Boltzmann.Molecule.Section14TerminalTest
