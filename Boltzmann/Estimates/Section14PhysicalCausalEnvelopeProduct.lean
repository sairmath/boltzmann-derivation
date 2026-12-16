module

public import Boltzmann.Estimates.Section14CausalEnvelopeProduct
public import Boltzmann.Estimates.Section14PhysicalTerminalGainCount

/-!
# Physical Choice 2 has the SAME causal envelope product and original count

The causal near references are chosen once by their actual geometry. The
original exact-T cyclic-cluster count is then proved for this very chosen
family using the theorem that applies to arbitrary recorded references.
No identification with independently chosen earlier witness families is
used. The resulting envelope product dominates the original q, retains all
earlier events under later reassembly and keeps every genuine native gain.
Consumer: ordered integration for (14.28)/P6.1 and Theorem 1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition ActualTerminalLocalLaws
open Section14TerminalTest
open scoped ENNReal BigOperators
noncomputable section

/-- The actual physical Choice 2 causal envelope family retains the
original rho count, exact injectivity and all pointwise/native laws. -/
theorem physical_choice_two_causal_envelope_product
    {parameters : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative parameters M)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    let data := M.section14RegularizedData member.2.2.2.1
      (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1
      (section14_exact_T_connected member) hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let I := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    ∀ {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
      (T : data.incidence.proposition1217Tally), T.start = Finset.univ →
      T.steps = (List.ofFn fun i => (blocks i).steps).flatten →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ (index : I ↪ Fin n)
        (first second : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps),
        (∀ i, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first i).port)
          (data.incidence.portEdge (second i).port)) →
      ∀ (pairs : (i : I) → Section14FirstPairWitness data.incidence (blocks (index i)).steps
          (first i).port (second i).port)
        (original : data.incidence.Definition73AtomBranchPresentationFamily),
      let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
      let rho := (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ)
      ∃ refs : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps,
      ∀ branch : I → Fin 2,
        let chosen := fun i => terminalOfOriginalAtom tree
          (if branch i = 0 then (refs i).creator else (pairs i).firstAtom)
        Function.Injective chosen ∧ (Finset.univ.image chosen).card = Fintype.card I ∧
          rho / (10 * (parameters.recollisionCap : ℝ)) ≤ ((Finset.univ.image chosen).card : ℝ) ∧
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
  intro data wf I n blocks T start record shapes index first second notSame pairs original tree rho
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  obtain ⟨refs, family⟩ := exists_distinct_causal_envelope_product data wf regular blocks T start record
    shapes index first second notSame pairs original
  refine ⟨refs, ?_⟩
  intro branch chosen
  have actual := family branch
  have counted := physical_choice_two_terminal_gain_count M member hasAtom blocks T start record shapes
    index refs (fun i => (first i).port) (fun i => (second i).port) pairs branch
  exact ⟨actual.1, actual.2.1, counted.2.2.1, actual.2.2⟩

end
end Boltzmann.Molecule.Section14ClusterPieces
