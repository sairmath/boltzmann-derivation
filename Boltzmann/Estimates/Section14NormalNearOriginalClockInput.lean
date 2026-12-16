module

public import Boltzmann.Estimates.Section14AllNormalOriginalInput
public import Boltzmann.Estimates.Section14NormalNearProjectedClockWord
public import Boltzmann.Molecule.Section14NativeBinaryClockDomain

/-!
# The SAME original supported input retains its selected near factors

The original1192 B is chosen before the tree, presentations and native
sources. The supported literal mixed Q is multiplied by the actual
causal near envelopes, then integrated on the SAME normal/near source
word. Its original clock budget is retained with Two and selected-near
atom labels omitted. Consumer: reserved near gains in14.28/P6.1/Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14NormalNearOriginalClockInput
open Classical MeasureTheory ProbabilityTheory HardSphere Kinetic
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open Section14TerminalTest Section14CausalNearEnvelope Section14SelectedNativeIntegration
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private theorem factor_nonnegative (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ Section14SupportedTerminalAmplitude.factor data p tau epsilon weight state := by
  unfold Section14SupportedTerminalAmplitude.factor
  split_ifs
  · change 0 ≤ Real.exp _ / (∏ atom : data.incidence.Atom,
      ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 - (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖))
    exact div_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)
  · exact le_refl 0

private theorem gaussians_le_one (a b c e x y z v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : 0 ≤ v) :
    Real.exp (-a * x) * Real.exp (-b * y) * Real.exp (-c * z) * Real.exp (-e * v) ≤ 1 := by
  simp only [← Real.exp_add]
  apply Real.exp_le_one_iff.mpr
  exact add_nonpos (add_nonpos (add_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hx)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hy))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hz))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) hv)

private theorem ordered_mono_scaled {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) {I : Type*} (chosen : I → TerminalComponent tree)
    (epsilon : ℝ) (source : (i : I) → Kernel
      (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
      (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence))
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (order : List I) (F G : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (C : ℝ≥0∞) (finite : C ≠ ⊤) (bound : ∀ state, F state ≤ C * G state) :
    ∀ inputs : Inputs tree d,
      orderedIntegral tree d chosen epsilon source fixed order F inputs ≤
        C * orderedIntegral tree d chosen epsilon source fixed order G inputs := by
  induction order with
  | nil => intro inputs; exact bound (originalState tree d fixed inputs)
  | cons i rest ih =>
    intro inputs
    change normalizedStep tree d chosen epsilon source fixed i
      (rest.foldr (normalizedStep tree d chosen epsilon source fixed)
        (fun value => F (originalState tree d fixed value))) inputs ≤ _
    unfold normalizedStep
    calc
      _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree (chosen i)).incidence epsilon) *
          (∫⁻ state, C * orderedIntegral tree d chosen epsilon source fixed rest G
            (update tree d inputs (chosen i) state)
            ∂source i (terminalFixedParameters tree d fixed inputs (chosen i))) :=
        mul_le_mul_right (lintegral_mono fun state => ih (update tree d inputs (chosen i) state)) _
      _ = _ := by
        rw [lintegral_const_mul' _ _ finite]
        change _ = C * (ENNReal.ofReal _ * _)
        ac_rfl

private theorem factor_product {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (order : List (TerminalComponent tree))
    (nodup : order.Nodup) (covers : ∀ i, i ∈ order)
    (p : (terminal : TerminalComponent tree) →
      (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon beta : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (order.map (fun i => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
      tree d i (p i) tau epsilon beta state|)).prod =
      ENNReal.ofReal (∏ terminal : TerminalComponent tree,
        Section14SupportedTerminalAmplitude.factor (terminalData tree terminal) (p terminal)
          tau epsilon (beta / 8) (originalRead tree d terminal state)) := by
  have orderUniv : order.toFinset = Finset.univ := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact covers i
  rw [← List.prod_toFinset _ nodup, orderUniv]
  unfold Section14SupportedCausalNormal.envelope
  have nonnegative (terminal) := factor_nonnegative (terminalData tree terminal) (p terminal)
    tau epsilon (beta / 8) (originalRead tree d terminal state)
  simp only [abs_of_nonneg (nonnegative _)]
  exact (ENNReal.ofReal_prod_of_nonneg (fun terminal _ => nonnegative terminal)).symm

private def port_admissible {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom)
    (fixedPort selected : (terminalData tree terminal).incidence.Port)
    (location : NearLocation tree terminal) : Prop :=
  match location with
  | .inl other => (terminalData tree terminal).incidence.portAtom other = atom ∧
      selected ≠ other ∧
      ((terminalData tree terminal).incidence.atomKind atom = .O →
        ¬ (terminalData tree terminal).incidence.SerialPortsAt selected other)
  | .inr _ => selected ≠ fixedPort ∧
      ((terminalData tree terminal).incidence.atomKind atom = .O →
        ¬ (terminalData tree terminal).incidence.SerialPortsAt selected fixedPort)

end
end Boltzmann.Molecule.Section14NormalNearOriginalClockInput

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory ProbabilityTheory HardSphere Kinetic
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open Section14TerminalTest Section14CausalNearEnvelope Section14SelectedNativeIntegration
open Section14AllNormalOriginalInput Section14NormalNearOriginalClockInput ActualTerminalAtomPartition
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

/-- SAME B, literal original supported Q and actual causal near factors. -/
theorem section14_exactT_normal_near_original_clock_input
    (parameters : MoleculeData.Definition320TParameters) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative parameters M)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (tau : PositiveLayerWidth) {beta T : ℝ} (betaPositive : 0 < beta)
    (betaUpper : beta ≤ 100000 * (parameters.L : ℝ))
    (timeBudget : (parameters.L : ℝ) * (tau.1 : ℝ) ≤ T)
    (speed : ℝ) (nonnegativeSpeed : 0 ≤ speed) :
    let uniqueRoot := member.2.2.2.1
    let connected := section14_exact_T_connected member
    let data := (M.section14RootBoundary uniqueRoot connected hasAtom).data
    let wf := (M.section14RootBoundary uniqueRoot connected hasAtom).wellFormed
    let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
    let _gamma := beta / (100000 * parameters.L)
    let terminalWeight := beta / 8
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (parameters.recollisionCap : ℝ))
    let clockConstant := Real.exp (64 * A ^ 3) * c
    ∃ B : ℝ, 1 ≤ B ∧ 0 < terminalWeight ∧
        beta / 4 ≤ section14IntermediateBeta parameters.L beta (parameters.ell - 1) - terminalWeight ∧
        (∀ (scale K : ℝ), 1 ≤ scale → 0 ≤ K →
          (M.data.incidence.atomCount : ℝ) ≤ scale ^ K → (tau.1 : ℝ)⁻¹ ≤ scale →
          ∀ omitted : Finset M.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              M.data.layers tau omitted) ≤
              ENNReal.ofReal ((1 + 2 * speed) ^ M.definition71Rho *
                (Real.exp (32 * A ^ 3)) ^ M.definition71Rho *
                (clockConstant * Real.sqrt (100000 * T / beta) * Real.sqrt (tau.1 : ℝ)) ^
                  M.data.incidence.atomCount * scale ^ ((K + 1) * (omitted.card : ℝ)))) ∧
        ∀ (tree : CutTree data wf) (two : Finset (TerminalComponent tree)),
          (∀ terminal, terminal ∈ two → (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ) →
          (∀ terminal, terminal ∉ two → (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) →
    ∃ (order : List (TerminalComponent tree)), order.Nodup ∧ (∀ i, i ∈ order) ∧
      order.Pairwise (fun i j => terminalEquivFin tree i < terminalEquivFin tree j) ∧
      order.length = Fintype.card (TerminalComponent tree) ∧
    ∃ terminalOne : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1,
      let atom := fun terminal => (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
        (Fin.cast (terminalOne terminal).symm (0 : Fin 1))
      let originalAtom := fun terminal => terminalAtomSigmaEquiv tree ⟨terminal, atom terminal⟩
      ∃ (p : (terminal : TerminalComponent tree) →
        (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
        (port : (terminal : TerminalComponent tree) → terminal ∉ two →
          (terminalData tree terminal).incidence.Port),
        (∀ terminal (outside : terminal ∉ two),
          (terminalData tree terminal).incidence.portAtom (port terminal outside) = atom terminal ∧
          ∀ other : (terminalData tree terminal).incidence.Port,
            (terminalData tree terminal).incidence.edgeForm
              ((terminalData tree terminal).incidence.portEdge other) = .nonemptyEnd .fixed ↔
                other = port terminal outside) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : (terminal : TerminalComponent tree) → Kernel
            (Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence)
            (Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence),
            (∀ terminal, IsSFiniteKernel (source terminal)) ∧
            (∀ terminal, ∀ T : Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence ×
                Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1, state)
                  ∂((terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure
                    (p terminal) epsilon) = ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source terminal fixed ∂volume) ∧
            (∀ terminal fixed, ∀ᵐ state ∂source terminal fixed,
              definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 = fixed) ∧
            ∀ (_smallLog : epsilon ≤ Real.exp (-1)),
            epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
              (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
              ∀ (Cx Cv : ℝ)
                (centers : (terminal : TerminalComponent tree) → (terminalData tree terminal).incidence.Edge → Position d)
                (near : Finset (TerminalComponent tree)), Disjoint two near →
              ∀ (selected : (terminal : TerminalComponent tree) → (terminalData tree terminal).incidence.Port)
                (location : (terminal : TerminalComponent tree) → NearLocation tree terminal),
                (∀ terminal ∈ near, (terminalData tree terminal).incidence.portAtom (selected terminal) = atom terminal) →
                (∀ terminal ∈ near, ∀ outside : terminal ∉ two,
                  port_admissible tree terminal (atom terminal) (port terminal outside)
                    (selected terminal) (location terminal)) →
              let omitted := (two ∪ near).image originalAtom
              ∀ (R : ℝ), 0 ≤ R → ∀ (f remainder : PhasePoint d → ℝ),
                bolNormReal beta f ≤ ENNReal.ofReal R →
                bolNormReal (Boltzmann.layerBeta parameters.L beta (parameters.ell - 1)) remainder ≤
                  ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta parameters.L d (parameters.ell - 1)) →
                ∀ (V : Finset data.incidence.Edge), V ⊆ data.incidence.bottomEndEdges →
                let Q := fun state => supportedInput tree d p tau epsilon speed
                  (Boltzmann.layerBeta parameters.L beta parameters.ell) root.1.1 f remainder V state *
                  (order.map (fun terminal => if terminal ∈ near then
                    ENNReal.ofReal |envelope tree d terminal tau (centers terminal)
                      (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)
                      (epsilon ^ (1 - initialLinkUpsilon d)) (selected terminal) (location terminal) state|
                    else 1)).prod
                let nearMass := ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
                  |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) ^ near.card
                let normalMass := Estimates.collisionLocalizationMass (beta / 8) d ^
                  ((Finset.univ : Finset (TerminalComponent tree)) \ (two ∪ near)).card
                let clockMass := volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted)
                let normalOnlyMass := Estimates.collisionLocalizationMass (beta / 8) d ^
                  ((Finset.univ : Finset (TerminalComponent tree)) \ two).card *
                  volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau (two.image originalAtom))
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                  (orderedIntegral tree d id epsilon source fixed order Q inputs ≤
                    ENNReal.ofReal (B * (epsilon ^ (Boltzmann.layerTheta parameters.L d (parameters.ell - 1) * (V.card : ℝ)) *
                      R ^ (data.incidence.bottomEndEdges \ V).card)) * normalOnlyMass) ∧
                  orderedIntegral tree d id epsilon source fixed order Q inputs ≤
                    ENNReal.ofReal (B * (epsilon ^ (Boltzmann.layerTheta parameters.L d (parameters.ell - 1) * (V.card : ℝ)) *
                      R ^ (data.incidence.bottomEndEdges \ V).card)) * (nearMass * (normalMass * clockMass)) := by
  intro uniqueRoot connected data wf root gamma terminalWeight c A clockConstant
  obtain ⟨B, one, positiveWeight, remaining, clockBound, allocation⟩ :=
    section14_exactT_supported_terminal_input_uniform parameters M member hasAtom tau
      betaPositive betaUpper timeBudget speed nonnegativeSpeed
  refine ⟨B, one, positiveWeight, remaining, clockBound, ?_⟩
  intro tree two twoShape threeShape
  obtain ⟨order, nodup, covers, ordered, length, terminalOne, p, port, geometry, factory⟩ :=
    Section14NormalNearProjectedClockWord.terminal_supported_normal_near_original_projected_clock_word
      tree two (fun terminal member => twoShape terminal member) threeShape
  let atom := fun terminal => (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast (terminalOne terminal).symm (0 : Fin 1))
  let originalAtom := fun terminal => terminalAtomSigmaEquiv tree ⟨terminal, atom terminal⟩
  refine ⟨order, nodup, covers, ordered, length, terminalOne, p, port, geometry, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro smallLog small Cx Cv centers near disjoint selected location selectedOwner admissible
    omitted R nonnegativeR f remainder solutionBound remainderBound V subset Q nearMass normalMass clockMass normalOnlyMass fixed inputs
  let baseQ := supportedInput tree d p tau epsilon speed
    (Boltzmann.layerBeta parameters.L beta parameters.ell) root.1.1 f remainder V
  let reference : data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty data.incidence
      wf.linePathWellFormed wf.atomsHaveTwoBottomPorts atom).some
  let scalar := B * (epsilon ^ (Boltzmann.layerTheta parameters.L d (parameters.ell - 1) * (V.card : ℝ)) *
    R ^ (data.incidence.bottomEndEdges \ V).card)
  have scalarNonnegative : 0 ≤ scalar := mul_nonneg (zero_le_one.trans one)
    (mul_nonneg (Real.rpow_nonneg positive.le _) (pow_nonneg nonnegativeR _))
  let clockMask := fun (omitted : Finset data.incidence.Atom) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) =>
    (ActualProjectedClockDomain.projectedDomain data.layers tau omitted).indicator
      (fun _ => (1 : ℝ≥0∞)) (fun atom => state.2 atom.val)
  let baseProductQ := fun (omitted : Finset data.incidence.Atom) state => (order.map (fun i => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
    tree d i (p i) tau epsilon beta state|)).prod * clockMask omitted state
  have basePointwise (omitted : Finset data.incidence.Atom) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      baseQ state ≤ ENNReal.ofReal scalar * baseProductQ omitted state := by
    unfold baseQ supportedInput
    split_ifs with event
    · by_cases zero : data.section14SubleadingInputQ tau f remainder V state = 0
      · rw [zero, abs_zero, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
      · have originalClocks : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
          by_contra outside
          exact zero (by rw [MoleculeData.section14SubleadingInputQ, ite_eq_right outside])
        have maskOne : clockMask omitted state = 1 := Set.indicator_of_mem
          (show (fun atom : ↥((Finset.univ : Finset data.incidence.Atom) \ omitted) => state.2 atom.val) ∈
            ActualProjectedClockDomain.projectedDomain data.layers tau omitted from
              ⟨state.2, originalClocks, rfl⟩) _
        let originalFixed := definition73RestrictFixedPhase d data.incidence state.1
        let originalInput := (definition73RestrictStarPhase d data.incidence state.1, state.2)
        have phaseEq : definition73GlueFixedPhase d data.incidence originalFixed originalInput.1 = state.1 :=
          congrArg Subtype.val ((definition73StarPhaseFixedFiberMeasurableEquiv d data.incidence originalFixed).apply_symm_apply
            ⟨state.1, fun _ => rfl⟩)
        have contacts : ∀ (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom),
            terminalState tree d originalFixed originalInput terminal ∈
              (terminalPresentations tree reference terminal atom).definition73RegularContactStateSet epsilon := by
          intro terminal atom
          change originalRead tree d terminal state ∈ _
          rw [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
            (terminalWellFormed tree terminal).linePathWellFormed
            (terminalPresentations tree reference terminal atom) (p terminal atom) epsilon]
          exact event.2 terminal atom
        have given := allocation reference d epsilon positive R nonnegativeR f remainder solutionBound remainderBound
          tree originalFixed originalInput V subset contacts (by
            change ∀ edge : data.incidence.Edge,
              ‖(definition73GlueFixedPhase d data.incidence originalFixed originalInput.1 edge).2‖ ≤ speed
            rw [phaseEq]
            exact event.1)
        dsimp only at given
        rw [phaseEq] at given
        have products : (∏ terminal : TerminalComponent tree,
            Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
              (terminalPresentations tree reference terminal) tau epsilon (beta / 8)
              (terminalState tree d originalFixed originalInput terminal)) =
            (∏ terminal : TerminalComponent tree,
              Section14SupportedTerminalAmplitude.factor (terminalData tree terminal) (p terminal)
                tau epsilon (beta / 8) (originalRead tree d terminal state)) := by
          apply Finset.prod_congr rfl
          intro terminal _
          exact Section14SupportedTerminalAmplitude.factor_eq_of_presentation (terminalData tree terminal)
            (terminalWellFormed tree terminal).linePathWellFormed (terminalPresentations tree reference terminal)
            (p terminal) tau epsilon (beta / 8) (originalRead tree d terminal state)
        rw [products] at given
        have restNonnegative : 0 ≤ section14IntermediateBeta parameters.L beta (parameters.ell - 1) - beta / 8 :=
          (div_nonneg betaPositive.le (by norm_num)).trans remaining
        have gaussian := gaussians_le_one (beta / (40 * parameters.L)) (beta / (80 * parameters.L)) (beta / 4)
          (section14IntermediateBeta parameters.L beta (parameters.ell - 1) - beta / 8)
          (‖(state.1 root.1.1).2‖ ^ 2) (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)
          (∑ edge ∈ data.incidence.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)
          (∑ edge ∈ data.incidence.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2)
          (by positivity) (by positivity) (by positivity) restNonnegative (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have productNonnegative : 0 ≤ (∏ terminal : TerminalComponent tree,
            Section14SupportedTerminalAmplitude.factor (terminalData tree terminal) (p terminal)
              tau epsilon (beta / 8) (originalRead tree d terminal state)) :=
          Finset.prod_nonneg fun terminal _ => factor_nonnegative (terminalData tree terminal) (p terminal)
            tau epsilon (beta / 8) (originalRead tree d terminal state)
        have realBound := given.trans (mul_le_mul_of_nonneg_right
          (by simpa only [scalar, originalFixed, definition73RestrictFixedPhase, mul_one]
            using mul_le_mul_of_nonneg_left gaussian scalarNonnegative) productNonnegative)
        have result := ENNReal.ofReal_le_ofReal realBound
        rw [ENNReal.ofReal_mul scalarNonnegative] at result
        dsimp only [baseProductQ]
        rw [maskOne, mul_one, factor_product tree d order nodup covers p tau epsilon beta state]
        simpa only [originalFixed, definition73RestrictFixedPhase, originalInput] using result
    · exact bot_le
  let nearProduct := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    (order.map (fun terminal => if terminal ∈ near then ENNReal.ofReal |envelope tree d terminal tau (centers terminal)
      (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
      (selected terminal) (location terminal) state| else 1)).prod
  let productQ := fun state =>
    (order.map (fun terminal =>
      ENNReal.ofReal |Section14SupportedCausalNormal.envelope tree d terminal (p terminal) tau epsilon beta state| *
      (if terminal ∈ near then ENNReal.ofReal |envelope tree d terminal tau (centers terminal)
        (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
        (selected terminal) (location terminal) state| else 1))).prod * clockMask omitted state
  have productIdentity (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      baseProductQ omitted state * nearProduct state = productQ state := by
    dsimp only [baseProductQ, nearProduct, productQ]
    rw [List.prod_map_mul]
    ac_rfl
  have pointwise (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      Q state ≤ ENNReal.ofReal scalar * productQ state := by
    change baseQ state * nearProduct state ≤ _
    calc
      _ ≤ (ENNReal.ofReal scalar * baseProductQ omitted state) * nearProduct state :=
        mul_le_mul_left (basePointwise omitted state) _
      _ = _ := by rw [mul_assoc, productIdentity]
  have normalBound := bound tau beta betaPositive smallLog small Cx Cv centers near disjoint
    selected location selectedOwner admissible fixed inputs
  have originalDomain : definition73RealAssociatedTimeDomain data.layers tau =
      definition73RealAssociatedTimeDomain M.data.layers tau := by
    ext clocks
    exact M.section14RootBoundary_timeDomain_iff uniqueRoot connected hasAtom tau clocks
  have projectedDomain (omitted : Finset data.incidence.Atom) :
      ActualProjectedClockDomain.projectedDomain data.layers tau omitted =
      ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted := by
    unfold ActualProjectedClockDomain.projectedDomain
    rw [originalDomain]
    rfl
  have productBound : orderedIntegral tree d id epsilon source fixed order productQ inputs ≤
      nearMass * (normalMass * clockMass) := by
    change _ ≤ ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) ^ near.card *
      (Estimates.collisionLocalizationMass (beta / 8) d ^
        ((Finset.univ : Finset (TerminalComponent tree)) \ (two ∪ near)).card *
        volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted))
    rw [← projectedDomain omitted]
    exact normalBound
  have eachNear (terminal : TerminalComponent tree)
      (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      (if terminal ∈ near then ENNReal.ofReal |envelope tree d terminal tau (centers terminal)
        (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
        (selected terminal) (location terminal) state| else 1) ≤ 1 := by
    split_ifs
    · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        (envelope_nonnegative_le_one tree d terminal tau (centers terminal) _ _ _
          (selected terminal) (location terminal) state).2
    · exact le_refl _
  have nearProductBound (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      nearProduct state ≤ 1 := by
    have products (pieces : List (TerminalComponent tree)) :
        (pieces.map (fun terminal => if terminal ∈ near then ENNReal.ofReal
          |envelope tree d terminal tau (centers terminal) (|Real.log epsilon| ^ Cx)
            (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
            (selected terminal) (location terminal) state| else 1)).prod ≤ 1 := by
      induction pieces with
      | nil => exact le_refl _
      | cons terminal rest ih =>
          simp only [List.map_cons, List.prod_cons]
          calc
            _ ≤ 1 * _ := mul_le_mul_left (eachNear terminal state) _
            _ = _ := one_mul _
            _ ≤ 1 := ih
    exact products order
  have normalPointwise (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      Q state ≤ ENNReal.ofReal scalar * baseProductQ (two.image originalAtom) state := by
    change baseQ state * nearProduct state ≤ _
    calc
      _ ≤ baseQ state * 1 := mul_le_mul_right (nearProductBound state) _
      _ = baseQ state := mul_one _
      _ ≤ _ := basePointwise (two.image originalAtom) state
  have normalWord := bound tau beta betaPositive smallLog small Cx Cv centers ∅
    (Finset.disjoint_empty_right _) selected location
    (fun terminal member => (Finset.notMem_empty terminal member).elim)
    (fun terminal member => (Finset.notMem_empty terminal member).elim) fixed inputs
  dsimp only at normalWord
  have normalProductBound : orderedIntegral tree d id epsilon source fixed order
      (baseProductQ (two.image originalAtom)) inputs ≤ normalOnlyMass := by
    let assertion := fun omittedTerminals : Finset (TerminalComponent tree) =>
      orderedIntegral tree d id epsilon source fixed order
        (baseProductQ (omittedTerminals.image originalAtom)) inputs ≤
        Estimates.collisionLocalizationMass (beta / 8) d ^
          ((Finset.univ : Finset (TerminalComponent tree)) \ omittedTerminals).card *
          volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau
            (omittedTerminals.image originalAtom))
    have aligned : assertion (two ∪ (∅ : Finset (TerminalComponent tree))) := by
      dsimp only [assertion, baseProductQ, clockMask]
      convert normalWord using 1 <;>
        simp only [originalAtom, atom, Finset.notMem_empty, ite_false, mul_one,
          Finset.card_empty, pow_zero, one_mul, projectedDomain]
      all_goals with_unfolding_all rfl
    exact Eq.mp (congrArg assertion (Finset.union_empty two)) aligned
  have normalResult := ordered_mono_scaled tree d id epsilon source fixed order Q
    (baseProductQ (two.image originalAtom)) (ENNReal.ofReal scalar) ENNReal.ofReal_ne_top normalPointwise inputs
  have result := ordered_mono_scaled tree d id epsilon source fixed order Q productQ
    (ENNReal.ofReal scalar) ENNReal.ofReal_ne_top pointwise inputs
  exact ⟨normalResult.trans (mul_le_mul_right normalProductBound (ENNReal.ofReal scalar)),
    result.trans (mul_le_mul_right productBound (ENNReal.ofReal scalar))⟩

end
end Boltzmann.Molecule.LabeledMolecule
