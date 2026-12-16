module

public import Boltzmann.Estimates.Section14AllNormalOriginalInput
public import Boltzmann.Estimates.Section14NormalProjectedClockWord
public import Boltzmann.Molecule.Section14NativeBinaryClockDomain

/-!
# The original supported mixed input consumes its original clock volume

Use the SAME uniform1192 B, selected before every tree and native choice.
The literal original mixed Q supplies the full supported factor product
and its original strict D. Genuine clock-preserving Two/Three sources
integrate that SAME test with the ORIGINAL projected D volume, omitting
only actual Two atoms. The root-boundary clock domain is transported back
to the original M before its clock budget is consumed.
Consumer: the normal branch of14.28/P6.1. Physical-source identification
and mixed33A boundary Gaussian payment remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14NormalOriginalClockInput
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

end
end Boltzmann.Molecule.Section14NormalOriginalClockInput

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory ProbabilityTheory HardSphere Kinetic
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open Section14TerminalTest Section14CausalNearEnvelope Section14SelectedNativeIntegration
open Section14AllNormalOriginalInput Section14NormalOriginalClockInput ActualTerminalAtomPartition
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

/-- SAME original uniform B and clock budget, now consuming the literal
original mixed input on an all-normal actual Two/Three terminal word. -/
theorem section14_exactT_normal_original_clock_input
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
          let originalAtom := fun terminal => terminalAtomSigmaEquiv tree ⟨terminal,
            (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
              (Fin.cast (terminalOne terminal).symm (0 : Fin 1))⟩
          let omitted := two.image originalAtom
        ∃ p : (terminal : TerminalComponent tree) →
          (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
          ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : (i : TerminalComponent tree) → Kernel
            (Definition73FixedPhaseConfiguration d (terminalData tree i).incidence)
            (Definition73AllEdgeRealAssociatedVariables d (terminalData tree i).incidence),
            (∀ i, IsSFiniteKernel (source i)) ∧
            (∀ i, ∀ test : Definition73FixedPhaseConfiguration d (terminalData tree i).incidence ×
                Definition73AllEdgeRealAssociatedVariables d (terminalData tree i).incidence → ℝ≥0∞,
              Measurable test →
                (∫⁻ state, test (definition73RestrictFixedPhase d (terminalData tree i).incidence state.1, state)
                  ∂((terminalWellFormed tree i).parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure (p i) epsilon) =
                  ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂source i fixed ∂volume) ∧
            (∀ i fixed, ∀ᵐ state ∂source i fixed,
              definition73RestrictFixedPhase d (terminalData tree i).incidence state.1 = fixed) ∧
            ∀ (R : ℝ), 0 ≤ R → ∀ (f remainder : PhasePoint d → ℝ),
              bolNormReal beta f ≤ ENNReal.ofReal R →
              bolNormReal (Boltzmann.layerBeta parameters.L beta (parameters.ell - 1)) remainder ≤
                ENNReal.ofReal (epsilon ^ Boltzmann.layerTheta parameters.L d (parameters.ell - 1)) →
              ∀ (V : Finset data.incidence.Edge), V ⊆ data.incidence.bottomEndEdges →
              let Q := supportedInput tree d p tau epsilon speed
                (Boltzmann.layerBeta parameters.L beta parameters.ell) root.1.1 f remainder V
              let normalMass := Estimates.collisionLocalizationMass (beta / 8) d ^
                ((Finset.univ : Finset (TerminalComponent tree)) \ two).card
              let clockMass := volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted)
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                orderedIntegral tree d (id)
                  epsilon source fixed order Q inputs ≤
                  ENNReal.ofReal (B * (epsilon ^ (Boltzmann.layerTheta parameters.L d (parameters.ell - 1) * (V.card : ℝ)) *
                    R ^ (data.incidence.bottomEndEdges \ V).card)) * (normalMass * clockMass) := by
  intro uniqueRoot connected data wf root gamma terminalWeight c A clockConstant
  obtain ⟨B, one, positiveWeight, remaining, clockBound, allocation⟩ :=
    section14_exactT_supported_terminal_input_uniform parameters M member hasAtom tau
      betaPositive betaUpper timeBudget speed nonnegativeSpeed
  refine ⟨B, one, positiveWeight, remaining, clockBound, ?_⟩
  intro tree two twoShape threeShape
  obtain ⟨order, nodup, covers, ordered, length, terminalOne, p, factory⟩ :=
    Section14NormalProjectedClockWord.terminal_supported_normal_original_projected_clock_word
      tree two (fun terminal member => twoShape terminal member) threeShape
  let originalAtom := fun terminal => terminalAtomSigmaEquiv tree ⟨terminal,
    (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
      (Fin.cast (terminalOne terminal).symm (0 : Fin 1))⟩
  let omitted := two.image originalAtom
  refine ⟨order, nodup, covers, ordered, length, terminalOne, p, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro R nonnegativeR f remainder solutionBound remainderBound V subset Q normalMass clockMass fixed inputs
  let reference : data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty data.incidence
      wf.linePathWellFormed wf.atomsHaveTwoBottomPorts atom).some
  let scalar := B * (epsilon ^ (Boltzmann.layerTheta parameters.L d (parameters.ell - 1) * (V.card : ℝ)) *
    R ^ (data.incidence.bottomEndEdges \ V).card)
  have scalarNonnegative : 0 ≤ scalar := mul_nonneg (zero_le_one.trans one)
    (mul_nonneg (Real.rpow_nonneg positive.le _) (pow_nonneg nonnegativeR _))
  let clockMask := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    (ActualProjectedClockDomain.projectedDomain data.layers tau omitted).indicator
      (fun _ => (1 : ℝ≥0∞)) (fun atom => state.2 atom.val)
  let productQ := fun state => (order.map (fun i => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
    tree d i (p i) tau epsilon beta state|)).prod * clockMask state
  have pointwise (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      Q state ≤ ENNReal.ofReal scalar * productQ state := by
    unfold Q supportedInput
    split_ifs with event
    · by_cases zero : data.section14SubleadingInputQ tau f remainder V state = 0
      · rw [zero, abs_zero, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
      · have originalClocks : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
          by_contra outside
          exact zero (by rw [MoleculeData.section14SubleadingInputQ, ite_eq_right outside])
        have maskOne : clockMask state = 1 := Set.indicator_of_mem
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
        dsimp only [productQ]
        rw [maskOne, mul_one, factor_product tree d order nodup covers p tau epsilon beta state]
        simpa only [originalFixed, definition73RestrictFixedPhase, originalInput] using result
    · exact bot_le
  have normalBound := bound tau beta betaPositive fixed inputs
  have originalDomain : definition73RealAssociatedTimeDomain data.layers tau =
      definition73RealAssociatedTimeDomain M.data.layers tau := by
    ext clocks
    exact M.section14RootBoundary_timeDomain_iff uniqueRoot connected hasAtom tau clocks
  have projectedDomain : ActualProjectedClockDomain.projectedDomain data.layers tau omitted =
      ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted := by
    unfold ActualProjectedClockDomain.projectedDomain
    rw [originalDomain]
    rfl
  have productBound : orderedIntegral tree d id epsilon source fixed order productQ inputs ≤
      normalMass * clockMass := by
    change _ ≤ Estimates.collisionLocalizationMass (beta / 8) d ^
      ((Finset.univ : Finset (TerminalComponent tree)) \ two).card *
        volume (ActualProjectedClockDomain.projectedDomain M.data.layers tau omitted)
    rw [← projectedDomain]
    exact normalBound
  have result := ordered_mono_scaled tree d id epsilon source fixed order Q productQ
    (ENNReal.ofReal scalar) ENNReal.ofReal_ne_top pointwise inputs
  exact result.trans (mul_le_mul_right productBound (ENNReal.ofReal scalar))

end
end Boltzmann.Molecule.LabeledMolecule
