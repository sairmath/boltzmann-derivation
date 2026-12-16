module

public import Boltzmann.Estimates.Section92ActualOriginalNormalThreeGaussianInventory
public import Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEvent
public import Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEvent
public import Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume

/-!
# The normal O `{3}` kept step with an event indicator

Locked arXiv:2408.07818v3: Proposition 9.1(2), (9.5) and (9.10)--(9.13),
printed pp. 76--77; Proposition 9.3(1), (9.26)--(9.28), printed pp. 78--79;
the per-molecule bound (9.78), printed p. 89.

HUB's published `normal_three_gaussian_inventory_step` integrates the actual
`normalStepKernel` of an O `{3}` head against its OWN copied boundary: the
factory (`exists_original_eq_free_native`) chooses the one-atom presentation,
the fixed side and the atom; the retained one-fixed-bottom or one-fixed-top
angular law then gives the chart `θ = (t, ω, v)` and the window cost
`volume (Ioo a b) * collisionLocalizationMass γ d`.  Here the same step
carries the support hypothesis `event : ∀ parent, U parent ≠ 0 → parent ∈ E`
and keeps `1_E` through the SAME chart: the cost is the event chart integral
`chartEventIntegral (normalThreeChartPreimage E) γ a b`.

The charts are made public: `bottomChart` (incoming pair = fixed end and the
`.minus` partner `chartPartner .minus ε z₁ θ`, output by (7.4)) and
`topChartO` (the literal retained-top decoder at an O atom: outgoing pair =
fixed end and the same `.minus` partner).  `normalThreeChartChild` selects
the factory's side.  HUB's private helpers are copied under new names; the
envelope bounds are HUB's with the event factor kept, specialized at the top
to the O atom (the clock and phase flips of the generic top law are the
identity at an O atom).

Nonclaims: no estimate of the event chart integral, no choice of `E`, no
whole-word fold or rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEventO

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutRawStateRecovery MixedFixedRootComposition ActualNativeFreeSpine
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.Blocks
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ReviewerP814MixedTwoNativeInsertion
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualOneFixedBottomAngular BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
open Section92ActualCanonicalPrefixJoint
open Section92ActualOriginalNormalThreeNumericalReadback
open ActualNormalThreeAngularChart
open Section92ActualThirtyThreeAFoldEvent (chartEventIntegral measurable_chartEventIntegrand
  chartEventIntegral_le_window)
open Section92ActualThirtyThreeATubeVolume (chartPartner continuous_chartPartner)
open scoped ENNReal BigOperators InnerProductSpace ProbabilityTheory

noncomputable section
attribute [local instance 900] Fintype.ofFinite

-- copy of the private `bottomEnergy` in Section92ActualOriginalNormalThreeGaussianInventory
private def bottomEnergyEv {M : RawIncidence} {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2

-- copy of the private `gaussian` in Section92ActualOriginalNormalThreeGaussianInventory
private def gaussianEv (gamma energy : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-gamma * energy))

-- copy of the private `sideEdge` in Section92ActualOriginalNormalThreeGaussianInventory
private def sideEdgeEv {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (side : Side)
    (slot : Fin 2) : M.Edge :=
  match side with
  | .bottom => presentation.bottomEdgeAtSlot slot
  | .top => presentation.topEdgeAtSlot slot

-- copy of the private `sideEnvelope` in Section92ActualOriginalNormalThreeGaussianInventory
private def sideEnvelopeEv {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (presentation : M.Definition73AtomBranchPresentation atom)
    (side : Side) (gamma a b : ℝ) (D : ℝ≥0∞)
    (child : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  if child.2 atom ∈ Set.Ioo a b then
    (D * ENNReal.ofReal (Real.exp (-gamma *
      ‖(child.1 (sideEdgeEv presentation side 1)).2‖ ^ 2))) /
      ENNReal.ofReal (1 + ‖(child.1 (sideEdgeEv presentation side 0)).2 -
        (child.1 (sideEdgeEv presentation side 1)).2‖)
  else 0

-- copy of the private `measurable_sideEnvelope` in Section92ActualOriginalNormalThreeGaussianInventory
private theorem measurable_sideEnvelopeEv {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (presentation : M.Definition73AtomBranchPresentation atom)
    (side : Side) (gamma a b : ℝ) (D : ℝ≥0∞) :
    Measurable (sideEnvelopeEv (d := d) atom presentation side gamma a b D) := by
  unfold sideEnvelopeEv
  apply Measurable.ite
    (measurableSet_Ioo.preimage ((measurable_pi_apply atom).comp measurable_snd))
  · fun_prop
  · exact measurable_const

-- copy of the private `lintegral_const_if` in Section92ActualOriginalNormalThreeGaussianInventory
private theorem lintegral_const_ifEv
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (p : Prop) [Decidable p] (f : X → ℝ≥0∞) :
    (∫⁻ x, if p then f x else 0 ∂mu) =
      if p then ∫⁻ x, f x ∂mu else 0 := by
  by_cases hp : p <;> simp [hp]

-- copy of the private `flux_div_bound` in Section92ActualOriginalNormalThreeGaussianInventory
private theorem flux_div_boundEv {d : ℕ}
    (first second : Velocity d) (omega : HardSphere.CollisionNormal d)
    (D G : ℝ≥0∞) :
    ENNReal.ofReal (-min (⟪first - second, (omega : Velocity d)⟫_ℝ) 0) *
      ((D * G) / ENNReal.ofReal (1 + ‖first - second‖)) ≤ D * G := by
  have inner : |⟪first - second, (omega : Velocity d)⟫_ℝ| ≤ ‖first - second‖ := by
    simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
      abs_real_inner_le_norm (first - second) (omega : Velocity d)
  have flux : -min (⟪first - second, (omega : Velocity d)⟫_ℝ) 0 ≤
      1 + ‖first - second‖ := by
    rw [← max_neg_neg, neg_zero]
    exact (max_le ((neg_le_abs _).trans inner) (norm_nonneg _)).trans (by linarith)
  have positive : 0 < 1 + ‖first - second‖ := by positivity
  calc
    _ ≤ ENNReal.ofReal (1 + ‖first - second‖) *
        ((D * G) / ENNReal.ofReal (1 + ‖first - second‖)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal flux) le_rfl
    _ = ((D * G) / ENNReal.ofReal (1 + ‖first - second‖)) *
        ENNReal.ofReal (1 + ‖first - second‖) := mul_comm _ _
    _ = D * G := ENNReal.div_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr positive) ENNReal.ofReal_ne_top


/-! ## The two angular charts of a one-atom fixed output -/

section Charts

variable {M : RawIncidence} {d : ℕ}

/-- The one-fixed-bottom chart of a one-atom molecule (Proposition 9.1(2)):
the fixed end `first`, the `.minus` partner, and the Definition 7.3 output of
the atom at the clock `θ.1`. -/
def bottomChart {atom : M.Atom} (P : M.Definition73AtomBranchPresentation atom)
    (fixed : FixedBottomPhase d M) (first : FixedBottomEdge M) (epsilon : ℝ)
    (theta : AngularVariables d) : Definition73AllEdgeRealAssociatedVariables d M :=
  P.updateAllEdgePhaseTimeState
    (definition73BottomSeed ((bottomSplit d M).symm
      (fixed, fun _ : ComplementBottomEdge M => chartPartner .minus epsilon (fixed first) theta)))
    (definition73SerialOutput (M.atomKind atom) epsilon
      (theta.1, (fixed first, chartPartner .minus epsilon (fixed first) theta)), theta.1)

theorem measurable_bottomChart {atom : M.Atom} (P : M.Definition73AtomBranchPresentation atom)
    (fixed : FixedBottomPhase d M) (first : FixedBottomEdge M) (epsilon : ℝ) :
    Measurable (bottomChart P fixed first epsilon) := by
  have hpartner : Measurable (chartPartner (d := d) .minus epsilon (fixed first)) :=
    (continuous_chartPartner .minus epsilon (fixed first)).measurable
  have hseed : Measurable (fun theta : AngularVariables d =>
      definition73BottomSeed ((bottomSplit d M).symm
        (fixed, fun _ : ComplementBottomEdge M => chartPartner .minus epsilon (fixed first) theta))) :=
    measurable_definition73BottomSeed.comp ((bottomSplit d M).symm.measurable.comp
      (measurable_const.prodMk (Measurable.of_eval fun _ => hpartner)))
  have houtput : Measurable (fun theta : AngularVariables d =>
      (definition73SerialOutput (M.atomKind atom) epsilon
        (theta.1, (fixed first, chartPartner .minus epsilon (fixed first) theta)), theta.1)) :=
    ((continuous_definition73SerialOutput _ epsilon).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk hpartner))).prodMk measurable_fst
  exact P.measurable_updateAllEdgePhaseTimeState.comp (hseed.prodMk houtput)

/-- The one-fixed-top chart of a one-atom O molecule: the literal retained-top
decoder at the `.minus` partner, whose O output (7.4) is the pair itself. -/
def topChartO (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (fixed : FixedTopPhase d M) (first : FixedTopEdge M) (epsilon : ℝ)
    (theta : AngularVariables d) : Definition73AllEdgeRealAssociatedVariables d M :=
  terminalRawChart schedule hpath presentations ⟨0, by omega⟩ one.symm
    (definition73GrowingHistoryAppend 0
      (backwardZeroHistory hpath
        (Function.update (Function.update ((topSplit hpath).symm
          (fixed, fun _ : ComplementTopLine hpath => chartPartner .minus epsilon (fixed first) theta))
          (actualBottomOwnerPair schedule presentations ⟨0, by omega⟩).1
          (definition73SerialOutput .O epsilon
            (theta.1, (fixed first, chartPartner .minus epsilon (fixed first) theta))).1)
          (actualBottomOwnerPair schedule presentations ⟨0, by omega⟩).2
          (definition73SerialOutput .O epsilon
            (theta.1, (fixed first, chartPartner .minus epsilon (fixed first) theta))).2),
        ((fixed first, chartPartner .minus epsilon (fixed first) theta), theta.1)))

theorem measurable_topChartO (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (fixed : FixedTopPhase d M) (first : FixedTopEdge M) (epsilon : ℝ) :
    Measurable (topChartO schedule hpath presentations one fixed first epsilon) := by
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let owners := actualBottomOwnerPair schedule presentations index
  let partner := chartPartner (d := d) .minus epsilon (fixed first)
  have hpartner : Measurable partner :=
    (continuous_chartPartner .minus epsilon (fixed first)).measurable
  have houtput : Measurable (fun theta : AngularVariables d =>
      definition73SerialOutput .O epsilon (theta.1, (fixed first, partner theta))) :=
    (continuous_definition73SerialOutput .O epsilon).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk hpartner))
  let top := fun theta : AngularVariables d =>
    (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => partner theta)
  have htop : Measurable top :=
    (topSplit hpath).symm.measurable.comp
      (measurable_const.prodMk (Measurable.of_eval fun _ => hpartner))
  have hlines : Measurable (fun theta : AngularVariables d =>
      Function.update (Function.update (top theta) owners.1
        (definition73SerialOutput .O epsilon (theta.1, (fixed first, partner theta))).1)
        owners.2 (definition73SerialOutput .O epsilon (theta.1, (fixed first, partner theta))).2) := by
    fun_prop
  exact (terminalRawChart schedule hpath presentations index one.symm).measurable.comp
    ((measurable_definition73GrowingHistoryAppend (d := d) 0).comp
      (((measurable_backwardZeroHistory (d := d) hpath).comp hlines).prodMk
        ((measurable_const.prodMk hpartner).prodMk measurable_fst)))

/-- The literal top angular law of `ActualOneFixedTopAngular` at an O atom,
written on `topChartO`: at an O atom its phase and output flips are the identity. -/
private theorem top_angular_O (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)
    (kindO : M.atomKind (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let first : FixedTopEdge M :=
      ⟨⟨(presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0,
        (top_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (-min (⟪(fixed first).2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          Q (topChartO schedule hpath presentations one fixed first epsilon
            (time, (omega, velocity)))
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  intro first
  have angular := ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
    hd schedule hpath presentations one top_shape fixed_shape he fixed hQ
  dsimp only at angular
  rw [kindO] at angular
  exact angular

end Charts

/-! ## The envelope bounds with an event indicator -/

-- HUB's `bottom_envelope_le` with the event factor kept, for an explicit atom.
private theorem bottom_envelope_event_le
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (atom : M.Atom)
    (atIndex : schedule.atomAt (Fin.cast one.symm (0 : Fin 1)) = atom)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations atom).bottomEdgeAtSlot 0 ∨
      edge = (presentations atom).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations atom).bottomEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (gamma a b : ℝ) (D : ℝ≥0∞)
    (Echild : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (measurableEchild : MeasurableSet Echild) :
    let first : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0, (bottom_shape _).mpr (Or.inl rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ child, sideEnvelopeEv atom (presentations atom) .bottom gamma a b D child *
        Echild.indicator 1 child ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
      chartEventIntegral (bottomChart (presentations atom) fixed first epsilon ⁻¹' Echild)
        gamma a b * D := by
  subst atIndex
  intro first
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  have secondNotFixed : presentation.bottomEdgeAtSlot 1 ∉ M.fixedEndEdges := by
    intro member
    have slots : (1 : Fin 2) = 0 :=
      presentation.bottomEdgeAtSlot_injective hpath ((fixed_shape _).mp member)
    norm_num at slots
  let secondEdge : ComplementBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 1,
      (bottom_shape _).mpr (Or.inr rfl)⟩, secondNotFixed⟩
  let z₁ := fixed first
  let chart := bottomChart presentation fixed first epsilon
  let input := fun (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) =>
    chart (time, (omega, v₂))
  let bottom := fun second : PhasePoint d =>
    (bottomSplit d M).symm (fixed, fun _ : ComplementBottomEdge M => second)
  let seed := fun second : PhasePoint d => definition73BottomSeed (bottom second)
  have first_seed (second : PhasePoint d) :
      (seed second).1 first.1.1 = z₁ := by
    change (definition73BottomSeed (bottom second)).1 first.1.1 = fixed first
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.1 first) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => second))
  have second_seed (second : PhasePoint d) :
      (seed second).1 secondEdge.1.1 = second := by
    change (definition73BottomSeed (bottom second)).1 secondEdge.1.1 = second
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d M × ComplementBottomPhase d M =>
      pair.2 secondEdge) ((bottomSplit d M).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge M => second))
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 first.1.1 = z₁ := by
    change presentation.updateOutgoingAllEdgePhase _ _ first.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ first.1.1 first.1.2]
    exact first_seed _
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).1 secondEdge.1.1 =
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂) := by
    change presentation.updateOutgoingAllEdgePhase _ _ secondEdge.1.1 = _
    rw [presentation.updateOutgoingAllEdgePhase_apply_bottomEnd
      hpath _ _ secondEdge.1.1 secondEdge.1.2]
    exact second_seed _
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      (input time omega v₂).2 atom = time :=
    presentation.updateAllEdgePhaseTimeState_time_self _ _
  have envelope_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      sideEnvelopeEv atom presentation .bottom gamma a b D (input time omega v₂) =
        if time ∈ Set.Ioo a b then
          (D * ENNReal.ofReal (Real.exp (-gamma * ‖v₂‖ ^ 2))) /
            ENNReal.ofReal (1 + ‖z₁.2 - v₂‖) else 0 := by
    change (if (input time omega v₂).2 atom ∈ Set.Ioo a b then
      (D * ENNReal.ofReal (Real.exp
        (-gamma * ‖((input time omega v₂).1 secondEdge.1.1).2‖ ^ 2))) /
        ENNReal.ofReal (1 + ‖((input time omega v₂).1 first.1.1).2 -
          ((input time omega v₂).1 secondEdge.1.1).2‖) else 0) = _
    rw [time_read, first_read, second_read]
  let P := chart ⁻¹' Echild
  have measurableP : MeasurableSet P :=
    (measurable_bottomChart presentation fixed first epsilon) measurableEchild
  let F : AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
      P.indicator (1 : AngularVariables d → ℝ≥0∞) theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2))
  have FMeas : Measurable F := measurable_chartEventIntegrand P measurableP gamma a b
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        (sideEnvelopeEv atom presentation .bottom gamma a b D (input time omega v₂) *
          Echild.indicator 1 (input time omega v₂)) ≤ F (time, (omega, v₂)) * D := by
    rw [envelope_read]
    by_cases member : time ∈ Set.Ioo a b
    · by_cases inside : input time omega v₂ ∈ Echild
      · have inP : (time, (omega, v₂)) ∈ P := inside
        simp only [F, ite_eq_left member, Set.indicator_of_mem inside, Set.indicator_of_mem member,
          Set.indicator_of_mem inP, Pi.one_apply, mul_one, one_mul]
        calc
          _ ≤ D * ENNReal.ofReal (Real.exp (-gamma * ‖v₂‖ ^ 2)) := flux_div_boundEv z₁.2 v₂ omega D _
          _ = _ := mul_comm _ _
      · rw [Set.indicator_of_notMem inside, mul_zero, mul_zero]
        exact _root_.zero_le
    · rw [ite_eq_right member, zero_mul, mul_zero]
      exact _root_.zero_le
  have iterated : (∫⁻ theta, F theta * D ∂angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        F (time, (omega, v₂)) * D ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
    have FD : Measurable (fun theta : AngularVariables d => F theta * D) :=
      FMeas.mul measurable_const
    unfold angularMeasure
    rw [lintegral_prod _ FD.aemeasurable]
    apply lintegral_congr
    intro time
    exact lintegral_prod _ (FD.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hQ : Measurable (fun child : Definition73AllEdgeRealAssociatedVariables d M =>
      sideEnvelopeEv atom presentation .bottom gamma a b D child * Echild.indicator 1 child) :=
    (measurable_sideEnvelopeEv atom presentation .bottom gamma a b D).mul
      (measurable_const.indicator measurableEchild)
  rw [ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed hQ]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
    ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
      (sideEnvelopeEv atom presentation .bottom gamma a b D (input time omega v₂) *
        Echild.indicator 1 (input time omega v₂))
    ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  calc
    _ ≤ ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        F (time, (omega, v₂)) * D ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume :=
      lintegral_mono fun time => lintegral_mono fun omega =>
        lintegral_mono fun v₂ => pointwise time omega v₂
    _ = (∫⁻ theta, F theta ∂angularMeasure d) * D :=
      iterated.symm.trans (lintegral_mul_const D FMeas)

-- HUB's `top_envelope_le` with the event factor kept, at an O atom.
private theorem top_envelope_event_le
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (atom : M.Atom) (atIndex : schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount) = atom)
    (top_shape : ∀ edge : M.Edge, M.IsTopEnd edge ↔
      edge = (presentations atom).topEdgeAtSlot 0 ∨ edge = (presentations atom).topEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations atom).topEdgeAtSlot 0)
    (kindO : M.atomKind atom = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (gamma a b : ℝ) (D : ℝ≥0∞)
    (Echild : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (measurableEchild : MeasurableSet Echild) :
    let first : FixedTopEdge M :=
      ⟨⟨(presentations atom).topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
        (fixed_shape _).mpr rfl⟩
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ child, sideEnvelopeEv atom (presentations atom) .top gamma a b D child *
        Echild.indicator 1 child ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤
      chartEventIntegral (topChartO schedule hpath presentations one fixed first epsilon ⁻¹' Echild)
        gamma a b * D := by
  subst atIndex
  intro first
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let chart := topChartO schedule hpath presentations one fixed first epsilon
  let input := fun (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) =>
    chart (time, (omega, velocity))
  have decodeRead (theta : AngularVariables d) :
      (presentation.outgoingPhasePair (chart theta).1, (chart theta).2 atom) =
        ((fixed first, chartPartner .minus epsilon (fixed first) theta), theta.1) :=
    terminalRawChart_append_output schedule hpath presentations index one.symm _ _
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.topEdgeAtSlot 0) = fixed first :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.1.1)
      (decodeRead (time, (omega, velocity)))
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.topEdgeAtSlot 1) =
        chartPartner .minus epsilon (fixed first) (time, (omega, velocity)) :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.1.2)
      (decodeRead (time, (omega, velocity)))
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).2 atom = time :=
    congrArg Prod.snd (decodeRead (time, (omega, velocity)))
  have envelope_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      sideEnvelopeEv atom presentation .top gamma a b D (input time omega velocity) =
        if time ∈ Set.Ioo a b then
          (D * ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2))) /
            ENNReal.ofReal (1 + ‖(fixed first).2 - velocity‖) else 0 := by
    change (if (input time omega velocity).2 atom ∈ Set.Ioo a b then
      (D * ENNReal.ofReal (Real.exp
        (-gamma * ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2‖ ^ 2))) /
        ENNReal.ofReal (1 + ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 0)).2 -
          ((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2‖) else 0) = _
    rw [time_read, first_read, second_read]
    rfl
  let P := chart ⁻¹' Echild
  have measurableP : MeasurableSet P :=
    (measurable_topChartO schedule hpath presentations one fixed first epsilon) measurableEchild
  let F : AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo a b).indicator (1 : ℝ → ℝ≥0∞) theta.1 *
      P.indicator (1 : AngularVariables d → ℝ≥0∞) theta *
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2))
  have FMeas : Measurable F := measurable_chartEventIntegrand P measurableP gamma a b
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ENNReal.ofReal (-min (⟪(fixed first).2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        (sideEnvelopeEv atom presentation .top gamma a b D (input time omega velocity) *
          Echild.indicator 1 (input time omega velocity)) ≤
        F (time, (omega, velocity)) * D := by
    rw [envelope_read]
    by_cases member : time ∈ Set.Ioo a b
    · by_cases inside : input time omega velocity ∈ Echild
      · have inP : (time, (omega, velocity)) ∈ P := inside
        simp only [F, ite_eq_left member, Set.indicator_of_mem inside, Set.indicator_of_mem member,
          Set.indicator_of_mem inP, Pi.one_apply, mul_one, one_mul]
        calc
          _ ≤ D * ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2)) :=
            flux_div_boundEv (fixed first).2 velocity omega D _
          _ = _ := mul_comm _ _
      · rw [Set.indicator_of_notMem inside, mul_zero, mul_zero]
        exact _root_.zero_le
    · rw [ite_eq_right member, zero_mul, mul_zero]
      exact _root_.zero_le
  have iterated : (∫⁻ theta, F theta * D ∂angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) * D ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume := by
    have FD : Measurable (fun theta : AngularVariables d => F theta * D) :=
      FMeas.mul measurable_const
    unfold angularMeasure
    rw [lintegral_prod _ FD.aemeasurable]
    apply lintegral_congr
    intro time
    exact lintegral_prod _ (FD.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hQ : Measurable (fun child : Definition73AllEdgeRealAssociatedVariables d M =>
      sideEnvelopeEv atom presentation .top gamma a b D child * Echild.indicator 1 child) :=
    (measurable_sideEnvelopeEv atom presentation .top gamma a b D).mul
      (measurable_const.indicator measurableEchild)
  rw [top_angular_O hd schedule hpath presentations one top_shape fixed_shape kindO he fixed hQ]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
    ENNReal.ofReal (-min (⟪(fixed first).2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
      (sideEnvelopeEv atom presentation .top gamma a b D (input time omega velocity) *
        Echild.indicator 1 (input time omega velocity))
    ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  calc
    _ ≤ ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) * D ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume :=
      lintegral_mono fun time => lintegral_mono fun omega =>
        lintegral_mono fun velocity => pointwise time omega velocity
    _ = (∫⁻ theta, F theta ∂angularMeasure d) * D :=
      iterated.symm.trans (lintegral_mul_const D FMeas)

section NormalThree

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true
local notation "bwf" => generalCutOutputData_wellFormed source wf S false
-- The three read hypotheses below are exactly the conjunction supplied by
-- actual_normal_three_copied_ae_readback on its OWN native law. They are
-- internal pointwise inputs, NOT extra premises of the proposed public step.
-- u is U(parent); previousHere is (previous parent) from the allowed local IH.
-- copy of the private `chosen_pointwise_of_own_reads` in Section92ActualOriginalNormalThreeGaussianInventory
private theorem chosen_pointwise_of_own_readsEv
    (full : source.IsFull) (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (freeTree : ActualProfileCutTree.CutTree
      (generalCutOutputData source wf S true) awf)
    (next : CoSpine freeTree) (d : ℕ) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (C u : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (B).incidence)
    (copied : definition73RestrictFixedPhase d (B).incidence child.1 =
      copiedBoundary source wf S full d free)
    (fixedRead : generalCutOutputState source wf S false
      (generalCutOriginalState (wf).linePathWellFormed (wf).parentAcyclic S
        (recoverOriginalCutPair source wf S d (free, child))) = child)
    (freeRead : ActualNativeKeptFreeReadback.freeReader source wf S d
      (recoverOriginalCutPair source wf S d (free, child)) = free)
    (regular : ∀ atom, recoverOriginalCutPair source wf S d (free, child) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previousHere : u ≤
      (C * gaussianEv gamma (bottomEnergyEv (recoverOriginalCutPair source wf S d (free, child)))) /
        ENNReal.ofReal (nativeUnpaidSpeed
          (.kept S (.normalThree deletion shape) freeTree next) d
          (recoverOriginalCutPair source wf S d (free, child)))) :
    let witnesses := ActualNormalThreeNativeSource.exists_original_eq_free_native
      deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
        (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
        (canonicalFamily awf)
    let pB := witnesses.choose_spec.choose
    let side := witnesses.choose_spec.choose_spec.choose_spec.choose
    let atom := witnesses.choose
    let D := (C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
      gaussianEv gamma (bottomEnergyEv free)
    let Gp := gaussianEv gamma (‖(child.1 (sideEdgeEv (pB atom) side 1)).2‖ ^ 2)
    let W := ENNReal.ofReal
      (1 + ‖(child.1 (sideEdgeEv (pB atom) side 0)).2 -
        (child.1 (sideEdgeEv (pB atom) side 1)).2‖)
    u ≤ D * Gp / W ∧ u * W ≤ D * Gp := by
  intro witnesses pB side atom D Gp W
  let parent := recoverOriginalCutPair source wf S d (free, child)
  let tail := ENNReal.ofReal (nativeUnpaidSpeed next d free)
  let weight : ℝ := 1 + ‖(child.1 (sideEdgeEv (pB atom) side 0)).2 -
    (child.1 (sideEdgeEv (pB atom) side 1)).2‖
  have weightPositive : 0 < weight := by dsimp only [weight]; positivity
  have Wzero : W ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr weightPositive
  have Wtop : W ≠ ⊤ := ENNReal.ofReal_ne_top
  have incoming := actual_normal_three_incoming_relative_norm
    deletion full shape d epsilon free child copied regular
  change ‖(child.1 ((pB atom).bottomEdgeAtSlot 0)).2 -
      (child.1 ((pB atom).bottomEdgeAtSlot 1)).2‖ =
    ‖((canonicalFamily wf deletion.site.atom).incomingPhasePair parent.1).1.2 -
      ((canonicalFamily wf deletion.site.atom).incomingPhasePair parent.1).2.2‖ at incoming
  have contacts := original_regular_outputs source wf S full (canonicalFamily wf)
    (canonicalFamily awf) pB epsilon parent regular
  have contact := contacts.2.1 atom
  rw [fixedRead] at contact
  have sideNorm :
      ‖(child.1 (sideEdgeEv (pB atom) side 0)).2 -
        (child.1 (sideEdgeEv (pB atom) side 1)).2‖ =
      ‖((canonicalFamily wf deletion.site.atom).incomingPhasePair parent.1).1.2 -
        ((canonicalFamily wf deletion.site.atom).incomingPhasePair parent.1).2.2‖ := by
    cases side with
    | bottom => simpa only [sideEdgeEv] using incoming
    | top =>
        simpa only [sideEdgeEv] using
          (section14_relative_speed_eq_of_regularContact (pB atom) positive child contact).trans incoming
  have factor := native_unpaid_speed_factor_kept_singleton source wf deletion.site.atom
    (.normalThree deletion shape) freeTree next d epsilon parent regular
  rw [freeRead, ← sideNorm] at factor
  have denominator :
      ENNReal.ofReal (nativeUnpaidSpeed
        (.kept S (.normalThree deletion shape) freeTree next) d parent) = W * tail := by
    rw [factor, ENNReal.ofReal_mul weightPositive.le]
  have energy := actual_normal_three_bottom_energy_split
    deletion full shape d epsilon free child copied regular
  change bottomEnergyEv parent = bottomEnergyEv free +
    ‖(child.1 (sideEdgeEv (pB atom) side 1)).2‖ ^ 2 at energy
  have gaussianSplit : gaussianEv gamma (bottomEnergyEv parent) =
      gaussianEv gamma (bottomEnergyEv free) * Gp := by
    change ENNReal.ofReal (Real.exp (-gamma * bottomEnergyEv parent)) =
      ENNReal.ofReal (Real.exp (-gamma * bottomEnergyEv free)) *
        ENNReal.ofReal (Real.exp (-gamma * ‖(child.1 (sideEdgeEv (pB atom) side 1)).2‖ ^ 2))
    rw [energy]
    have exponent : -gamma * (bottomEnergyEv free +
        ‖(child.1 (sideEdgeEv (pB atom) side 1)).2‖ ^ 2) =
        -gamma * bottomEnergyEv free +
          -gamma * ‖(child.1 (sideEdgeEv (pB atom) side 1)).2‖ ^ 2 := by ring
    rw [exponent, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have envelope : u ≤ D * Gp / W := by
    calc
      u ≤ (C * gaussianEv gamma (bottomEnergyEv parent)) /
          ENNReal.ofReal (nativeUnpaidSpeed
            (.kept S (.normalThree deletion shape) freeTree next) d parent) := previousHere
      _ = D * Gp / W := by
        rw [gaussianSplit, denominator]
        dsimp only [D]
        change C * (gaussianEv gamma (bottomEnergyEv free) * Gp) / (W * tail) =
          ((C / tail) * gaussianEv gamma (bottomEnergyEv free)) * Gp / W
        simp only [div_eq_mul_inv]
        rw [ENNReal.mul_inv (Or.inl Wzero) (Or.inl Wtop)]
        ac_rfl
  exact ⟨envelope, by
    have weighted := mul_le_mul' envelope (le_refl W)
    rw [ENNReal.div_mul_cancel Wzero Wtop] at weighted
    exact weighted⟩


private theorem side_top_of_ne_bottom {side : Side} (h : ¬ side = .bottom) : side = .top := by
  cases side with
  | bottom => exact absurd rfl h
  | top => rfl

/-- The factory's atom of the actual `normalStepKernel` (`exists_original_eq_free_native`). -/
def normalThreeAtom (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) : (B).incidence.Atom :=
  (ActualNormalThreeNativeSource.exists_original_eq_free_native
    deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily awf)).choose

/-- The factory's one-atom presentation family of the actual `normalStepKernel`. -/
def normalThreePresentations (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) :
    (B).incidence.Definition73AtomBranchPresentationFamily :=
  (ActualNormalThreeNativeSource.exists_original_eq_free_native
    deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily awf)).choose_spec.choose

/-- The factory's fixed side of the actual `normalStepKernel`. -/
def normalThreeSide (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) : Side :=
  (ActualNormalThreeNativeSource.exists_original_eq_free_native
    deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily awf)).choose_spec.choose_spec.choose_spec.choose

/-- The factory facts of the actual `normalStepKernel` used by its chart. -/
theorem normalThree_facts (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) :
    let pB := normalThreePresentations deletion full shape
    let side := normalThreeSide deletion full shape
    let atom := normalThreeAtom deletion full shape
    (B).incidence.atomCount = 1 ∧ (∀ other : (B).incidence.Atom, other = atom) ∧
      (B).incidence.atomKind atom = .O ∧
      (∀ edge : (B).incidence.Edge, (B).incidence.IsBottomEnd edge ↔
        edge = (pB atom).bottomEdgeAtSlot 0 ∨ edge = (pB atom).bottomEdgeAtSlot 1) ∧
      (∀ edge : (B).incidence.Edge, (B).incidence.IsTopEnd edge ↔
        edge = (pB atom).topEdgeAtSlot 0 ∨ edge = (pB atom).topEdgeAtSlot 1) ∧
      (side = .bottom → ∀ edge : (B).incidence.Edge, edge ∈ (B).incidence.fixedEndEdges ↔
        edge = (pB atom).bottomEdgeAtSlot 0) ∧
      (side = .top → ∀ edge : (B).incidence.Edge, edge ∈ (B).incidence.fixedEndEdges ↔
        edge = (pB atom).topEdgeAtSlot 0) := by
  intro pB side atom
  have info := (ActualNormalThreeNativeSource.exists_original_eq_free_native
    deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily awf)).choose_spec.choose_spec.choose_spec.choose_spec
  have onlyAtom (other : (B).incidence.Atom) : other = atom := by
    obtain ⟨sole, all, _degree⟩ := shape
    have same (other : (B).incidence.Atom) : other = sole :=
      Finset.mem_singleton.mp (all ▸ Finset.mem_univ other)
    exact (same other).trans (same atom).symm
  have noEmpty := fixed_output_no_empty source wf S
  have bottomShape := OrientedTwoAtomCutCarriers.single_atom_bottom_shape
    (bwf).linePathWellFormed (bwf).parentAcyclic atom onlyAtom noEmpty (pB atom)
  have topShape (edge : (B).incidence.Edge) : (B).incidence.IsTopEnd edge ↔
      edge = (pB atom).topEdgeAtSlot 0 ∨ edge = (pB atom).topEdgeAtSlot 1 := by
    have notBond (other : (B).incidence.Edge) : (B).incidence.edgeForm other ≠ .bond := by
      intro form
      let bond : (B).incidence.BondEdge := ⟨other, form⟩
      have parent : (B).incidence.Parent ((bwf).linePathWellFormed.bondOrientation.parentAtom bond)
          ((bwf).linePathWellFormed.bondOrientation.childAtom bond) :=
        ⟨other, (bwf).linePathWellFormed.bondOrientation.parentVia_endpoints bond⟩
      exact (bwf).parentAcyclic.parent_ne parent ((onlyAtom _).trans (onlyAtom _).symm)
    have endMember (other : (B).incidence.Edge) : other ∈ (B).incidence.endEdges := by
      rw [(B).incidence.mem_endEdges]
      cases form : (B).incidence.edgeForm other with
      | bond => exact False.elim (notBond other form)
      | nonemptyEnd status => cases status <;> simp
      | emptyEnd => simp
    constructor
    · intro top
      rcases (((B).incidence.isTopEnd_iff edge).mp top).2 with empty | ⟨port, member, atSide⟩
      · exact False.elim (noEmpty edge empty)
      · have portMember := ((B).incidence.mem_topPortsAt atom port).mpr ⟨onlyAtom _, atSide⟩
        have incident := ((B).incidence.mem_portsOfEdge edge port).mp member
        rcases (pB atom).top_exhaustive port portMember with first | second
        · exact Or.inl (incident.symm.trans (congrArg (B).incidence.portEdge first))
        · exact Or.inr (incident.symm.trans (congrArg (B).incidence.portEdge second))
    · rintro (rfl | rfl)
      all_goals
        exact ((B).incidence.isTopEnd_iff _).mpr ⟨endMember _, Or.inr ⟨_,
          ((B).incidence.mem_portsOfEdge _ _).mpr rfl,
          (((B).incidence.mem_topPortsAt atom _).mp ((pB atom).topPortAtSlot_mem _)).2⟩⟩
  refine ⟨info.1, onlyAtom, info.2.1, bottomShape, topShape, ?_, ?_⟩
  · intro hside edge
    have fact := info.2.2.2.1 edge
    split at fact
    · exact fact
    · rename_i other
      exact absurd (hside.symm.trans other) (fun same => Side.noConfusion same)
  · intro hside edge
    have fact := info.2.2.2.1 edge
    split at fact
    · rename_i other
      exact absurd (hside.symm.trans other) (fun same => Side.noConfusion same)
    · exact fact

/-- The first fixed bottom end of the factory chart (bottom side). -/
def normalThreeBottomFirst (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (hside : normalThreeSide deletion full shape = .bottom) : FixedBottomEdge (B).incidence :=
  ⟨⟨(normalThreePresentations deletion full shape
      (normalThreeAtom deletion full shape)).bottomEdgeAtSlot 0,
    ((normalThree_facts deletion full shape).2.2.2.1 _).mpr (Or.inl rfl)⟩,
    ((normalThree_facts deletion full shape).2.2.2.2.2.1 hside _).mpr rfl⟩

/-- The first fixed top end of the factory chart (top side). -/
def normalThreeTopFirst (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (hside : normalThreeSide deletion full shape = .top) : FixedTopEdge (B).incidence :=
  ⟨⟨(normalThreePresentations deletion full shape
      (normalThreeAtom deletion full shape)).topEdgeAtSlot 0,
    ((normalThree_facts deletion full shape).2.2.2.2.1 _).mpr (Or.inl rfl)⟩,
    ((normalThree_facts deletion full shape).2.2.2.2.2.2 hside _).mpr rfl⟩

/-- **The O `{3}` chart child** of the actual `normalStepKernel`: the factory's
side, presentation and atom, at the copied boundary of `free`. -/
def normalThreeChartChild (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d) : Definition73AllEdgeRealAssociatedVariables d (B).incidence :=
  if hside : normalThreeSide deletion full shape = .bottom then
    bottomChart (normalThreePresentations deletion full shape (normalThreeAtom deletion full shape))
      (fun edge : FixedBottomEdge (B).incidence =>
        copiedBoundary source wf S full d free ⟨edge.1.val, edge.property⟩)
      (normalThreeBottomFirst deletion full shape hside) epsilon theta
  else
    topChartO (canonicalSchedule bwf) (bwf).linePathWellFormed
      (normalThreePresentations deletion full shape) (normalThree_facts deletion full shape).1
      (fun edge : FixedTopEdge (B).incidence =>
        copiedBoundary source wf S full d free ⟨edge.1.val, edge.property⟩)
      (normalThreeTopFirst deletion full shape (side_top_of_ne_bottom hside)) epsilon theta

theorem normalThreeChartChild_of_bottom (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (hside : normalThreeSide deletion full shape = .bottom) (theta : AngularVariables d) :
    normalThreeChartChild deletion full shape epsilon free theta =
      bottomChart (normalThreePresentations deletion full shape
          (normalThreeAtom deletion full shape))
        (fun edge : FixedBottomEdge (B).incidence =>
          copiedBoundary source wf S full d free ⟨edge.1.val, edge.property⟩)
        (normalThreeBottomFirst deletion full shape hside) epsilon theta :=
  dite_eq_left hside

theorem normalThreeChartChild_of_top (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (hside : normalThreeSide deletion full shape = .top) (theta : AngularVariables d) :
    normalThreeChartChild deletion full shape epsilon free theta =
      topChartO (canonicalSchedule bwf) (bwf).linePathWellFormed
        (normalThreePresentations deletion full shape) (normalThree_facts deletion full shape).1
        (fun edge : FixedTopEdge (B).incidence =>
          copiedBoundary source wf S full d free ⟨edge.1.val, edge.property⟩)
        (normalThreeTopFirst deletion full shape hside) epsilon theta := by
  have notBottom : ¬ normalThreeSide deletion full shape = .bottom := by
    rw [hside]
    exact fun same => Side.noConfusion same
  exact dite_eq_right notBottom

theorem measurable_normalThreeChartChild (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
    Measurable (normalThreeChartChild deletion full shape epsilon free) := by
  cases hside : normalThreeSide deletion full shape with
  | bottom =>
      have same : normalThreeChartChild deletion full shape epsilon free =
          bottomChart (normalThreePresentations deletion full shape
              (normalThreeAtom deletion full shape))
            (fun edge : FixedBottomEdge (B).incidence =>
              copiedBoundary source wf S full d free ⟨edge.1.val, edge.property⟩)
            (normalThreeBottomFirst deletion full shape hside) epsilon :=
        funext (normalThreeChartChild_of_bottom deletion full shape epsilon free hside)
      rw [same]
      exact measurable_bottomChart _ _ _ _
  | top =>
      have same : normalThreeChartChild deletion full shape epsilon free =
          topChartO (canonicalSchedule bwf) (bwf).linePathWellFormed
            (normalThreePresentations deletion full shape) (normalThree_facts deletion full shape).1
            (fun edge : FixedTopEdge (B).incidence =>
              copiedBoundary source wf S full d free ⟨edge.1.val, edge.property⟩)
            (normalThreeTopFirst deletion full shape hside) epsilon :=
        funext (normalThreeChartChild_of_top deletion full shape epsilon free hside)
      rw [same]
      exact measurable_topChartO _ _ _ _ _ _ _

/-- **The O `{3}` chart parent**: the recovered parent of the chart child. -/
def normalThreeChartParent (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d) : Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  recoverOriginalCutPair source wf S d
    (free, normalThreeChartChild deletion full shape epsilon free theta)

/-- **The O `{3}` chart preimage** of a set `E` of parent states. -/
def normalThreeChartPreimage (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)) :
    Set (AngularVariables d) :=
  normalThreeChartParent deletion full shape epsilon free ⁻¹' E

theorem measurableSet_normalThreeChartPreimage (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (measurableE : MeasurableSet E) :
    MeasurableSet (normalThreeChartPreimage deletion full shape epsilon free E) :=
  ((measurable_recoverOriginalCutPair source wf S d).comp (measurable_const.prodMk
    (measurable_normalThreeChartChild deletion full shape epsilon free))) measurableE

/-- **The O `{3}` event chart mass**. -/
def normalThreeEventMass (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (gamma a b : ℝ) : ℝ≥0∞ :=
  chartEventIntegral (normalThreeChartPreimage deletion full shape epsilon free E) gamma a b

theorem normalThreeEventMass_le_window (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ) {d : ℕ} (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (gamma a b : ℝ) :
    normalThreeEventMass deletion full shape epsilon free E gamma a b ≤
      volume (Set.Ioo a b) * Boltzmann.Estimates.collisionLocalizationMass gamma d :=
  chartEventIntegral_le_window _ gamma a b

/-- **(B) The normal O `{3}` kept step with an event indicator.**  HUB's
`normal_three_gaussian_inventory_step` with the extra support hypothesis
`event`: the window cost is replaced by the event chart mass of the SAME chart. -/
theorem normal_three_gaussian_inventory_event_step
    (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (freeTree : ActualProfileCutTree.CutTree A
      (generalCutOutputData_wellFormed source wf S true))
    (next : CoSpine freeTree) {d : ℕ} (dimension : 0 < d)
    (epsilon gamma a b : ℝ) (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (measurableU : Measurable U)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ source.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed
        (.kept S (.normalThree deletion shape) freeTree next) d parent))
    (clocks : ∀ child, U (recoverOriginalCutPair source wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (measurableE : MeasurableSet E)
    (event : ∀ parent, U parent ≠ 0 → parent ∈ E) :
    let value := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
      (∫⁻ parent, U parent ∂normalStepKernel deletion full shape d epsilon free)
    value ≤ normalThreeEventMass deletion full shape epsilon free E gamma a b *
      ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
        ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (A).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) ∧ value ≠ ⊤ := by
  intro value
  have facts := normalThree_facts deletion full shape
  let native := fixedSideKernel B bwf (normalThreePresentations deletion full shape)
    (normalThreeSide deletion full shape) d epsilon
  let copied := copiedBoundary source wf S full d free
  let R := fun child => recoverOriginalCutPair source wf S d (free, child)
  let D := (C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
    gaussianEv gamma (bottomEnergyEv free)
  let Echild : Set (Definition73AllEdgeRealAssociatedVariables d (B).incidence) :=
    {child | R child ∈ E}
  have measurableEchild : MeasurableSet Echild :=
    ((measurable_recoverOriginalCutPair source wf S d).comp
      (measurable_const.prodMk measurable_id)) measurableE
  let W := fun child => sideEnvelopeEv (d := d) (normalThreeAtom deletion full shape)
    (normalThreePresentations deletion full shape (normalThreeAtom deletion full shape))
    (normalThreeSide deletion full shape) gamma a b D child * Echild.indicator 1 child
  letI : IsSFiniteKernel native := isSFiniteKernel_fixedSideKernel B bwf
    (normalThreePresentations deletion full shape) (normalThreeSide deletion full shape) d epsilon
  have readbacks : normalStepKernel deletion full shape d epsilon =
      recoveredStepKernel source wf S full d native ∧
      ∀ᵐ child ∂native copied,
        definition73RestrictFixedPhase d (B).incidence child.1 = copied ∧
        generalCutOutputState source wf S false
          (generalCutOriginalState (wf).linePathWellFormed (wf).parentAcyclic S
            (R child)) = child ∧
        ActualNativeKeptFreeReadback.freeReader source wf S d (R child) = free :=
    actual_normal_three_copied_ae_readback deletion full shape d epsilon free
  have pullback : (∫⁻ parent, U parent ∂normalStepKernel deletion full shape d epsilon free) =
      ∫⁻ child, U (R child) ∂native copied := by
    rw [readbacks.1]
    exact lintegral_recoveredStepKernel source wf S full d native free measurableU
  have bounded : ∀ᵐ child ∂native copied, U (R child) ≤ W child := by
    filter_upwards [readbacks.2] with child reads
    by_cases zero : U (R child) = 0
    · rw [zero]
      exact bot_le
    · have contacts := support (R child) zero
      have pointwise := chosen_pointwise_of_own_readsEv deletion full shape freeTree next d
        epsilon gamma positive C (U (R child)) free child reads.1 reads.2.1 reads.2.2
        contacts (previous (R child))
      have clock := clocks child zero (normalThreeAtom deletion full shape)
      have inside : child ∈ Echild := event (R child) zero
      simp only [W, sideEnvelopeEv, ite_eq_left clock, Set.indicator_of_mem inside, Pi.one_apply,
        mul_one]
      exact pointwise.1
  have angular : ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
      (∫⁻ child, W child ∂native copied) ≤
      normalThreeEventMass deletion full shape epsilon free E gamma a b * D := by
    cases hside : normalThreeSide deletion full shape with
    | bottom =>
        have bound := bottom_envelope_event_le dimension (canonicalSchedule bwf)
          (bwf).linePathWellFormed (normalThreePresentations deletion full shape) facts.1
          (normalThreeAtom deletion full shape) (facts.2.1 _) facts.2.2.2.1
          (facts.2.2.2.2.2.1 hside) positive
          (fun edge : FixedBottomEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
          gamma a b D Echild measurableEchild
        have preimage : normalThreeChartPreimage deletion full shape epsilon free E =
            bottomChart (normalThreePresentations deletion full shape
                (normalThreeAtom deletion full shape))
              (fun edge : FixedBottomEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
              (normalThreeBottomFirst deletion full shape hside) epsilon ⁻¹' Echild := by
          ext theta
          change R (normalThreeChartChild deletion full shape epsilon free theta) ∈ E ↔ _
          rw [normalThreeChartChild_of_bottom deletion full shape epsilon free hside]
          rfl
        have kernelSame : native copied = retainedFixedBottomKernel (canonicalSchedule bwf)
            (normalThreePresentations deletion full shape) epsilon
            (fun edge : FixedBottomEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩) := by
          simp only [native, fixedSideKernel, hside, Kernel.comap_apply]
        have lhs : (∫⁻ child, sideEnvelopeEv (d := d) (normalThreeAtom deletion full shape)
              (normalThreePresentations deletion full shape (normalThreeAtom deletion full shape))
              (normalThreeSide deletion full shape) gamma a b D child *
                Echild.indicator 1 child ∂native copied) =
            ∫⁻ child, sideEnvelopeEv (d := d) (normalThreeAtom deletion full shape)
              (normalThreePresentations deletion full shape (normalThreeAtom deletion full shape))
              .bottom gamma a b D child * Echild.indicator 1 child
              ∂retainedFixedBottomKernel (canonicalSchedule bwf)
              (normalThreePresentations deletion full shape) epsilon
              (fun edge : FixedBottomEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩) := by
          rw [kernelSame, hside]
        rw [normalThreeEventMass, preimage]
        change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
            (∫⁻ child, sideEnvelopeEv (d := d) (normalThreeAtom deletion full shape)
              (normalThreePresentations deletion full shape (normalThreeAtom deletion full shape))
              (normalThreeSide deletion full shape) gamma a b D child *
                Echild.indicator 1 child ∂native copied) ≤ _
        rw [lhs]
        exact bound
    | top =>
        have bound := top_envelope_event_le dimension (canonicalSchedule bwf)
          (bwf).linePathWellFormed (normalThreePresentations deletion full shape) facts.1
          (normalThreeAtom deletion full shape) (facts.2.1 _) facts.2.2.2.2.1
          (facts.2.2.2.2.2.2 hside) facts.2.2.1 positive
          (fun edge : FixedTopEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
          gamma a b D Echild measurableEchild
        have preimage : normalThreeChartPreimage deletion full shape epsilon free E =
            topChartO (canonicalSchedule bwf) (bwf).linePathWellFormed
              (normalThreePresentations deletion full shape) facts.1
              (fun edge : FixedTopEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩)
              (normalThreeTopFirst deletion full shape hside) epsilon ⁻¹' Echild := by
          ext theta
          change R (normalThreeChartChild deletion full shape epsilon free theta) ∈ E ↔ _
          rw [normalThreeChartChild_of_top deletion full shape epsilon free hside]
          rfl
        have kernelSame : native copied = retainedFixedTopKernel (canonicalSchedule bwf)
            (bwf).linePathWellFormed (normalThreePresentations deletion full shape) epsilon
            (fun edge : FixedTopEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩) := by
          simp only [native, fixedSideKernel, hside, Kernel.comap_apply]
        have lhs : (∫⁻ child, sideEnvelopeEv (d := d) (normalThreeAtom deletion full shape)
              (normalThreePresentations deletion full shape (normalThreeAtom deletion full shape))
              (normalThreeSide deletion full shape) gamma a b D child *
                Echild.indicator 1 child ∂native copied) =
            ∫⁻ child, sideEnvelopeEv (d := d) (normalThreeAtom deletion full shape)
              (normalThreePresentations deletion full shape (normalThreeAtom deletion full shape))
              .top gamma a b D child * Echild.indicator 1 child
              ∂retainedFixedTopKernel (canonicalSchedule bwf)
              (bwf).linePathWellFormed (normalThreePresentations deletion full shape) epsilon
              (fun edge : FixedTopEdge (B).incidence => copied ⟨edge.1.val, edge.property⟩) := by
          rw [kernelSame, hside]
        rw [normalThreeEventMass, preimage]
        change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
            (∫⁻ child, sideEnvelopeEv (d := d) (normalThreeAtom deletion full shape)
              (normalThreePresentations deletion full shape (normalThreeAtom deletion full shape))
              (normalThreeSide deletion full shape) gamma a b D child *
                Echild.indicator 1 child ∂native copied) ≤ _
        rw [lhs]
        exact bound
  have bound : value ≤ normalThreeEventMass deletion full shape epsilon free E gamma a b *
      ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
        ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (A).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) := by
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        (∫⁻ parent, U parent ∂normalStepKernel deletion full shape d epsilon free) ≤ _
    rw [pullback]
    exact (mul_le_mul' le_rfl (lintegral_mono_ae bounded)).trans angular
  exact ⟨bound, (Section92ActualOriginalNormalThreeGaussianInventory.normal_three_gaussian_inventory_step
    deletion full shape freeTree next dimension epsilon gamma a b positive gammaPositive C finiteC
    free U measurableU support previous clocks).2⟩

end NormalThree

/-! ## The actual fold node -/

section FoldNode

variable {target : MoleculeData} {dimension : ℕ}

/-- **(B) at the actual fold node, O `{3}`.**  HUB's
`normal_o_three_kept_gaussian_inventory_step` with the extra event support of
THIS current. -/
theorem normal_o_three_kept_gaussian_inventory_event_step {child : MoleculeData}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma a b : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2)
            dimension parent))
    (clock : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent.2 deletion.site.atom ∈ Set.Ioo a b)
    (E : Set (Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence))
    (measurableE : MeasurableSet E)
    (event : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 → parent ∈ E)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence) :
    let mass := normalThreeEventMass deletion R.full shape epsilon free E gamma a b
    let value := (current.afterKept R (Finset.univ.erase deletion.site.atom)
      (.normalThree deletion shape) next epsilon).lift
        (fun _ original => G original) scalar free
    value ≤ ((mass * C) * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ value ≠ ⊤ := by
  intro mass value
  have measurableU : Measurable (fun parent =>
      current.lift (fun _ original => G original) scalar parent) :=
    (measurableCurrent (fun _ original => G original)
      (measurableG.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have clocks (childState : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) false).incidence)
      (nonzero : current.lift (fun _ original => G original) scalar
        (recoverOriginalCutPair R.data R.wf (Finset.univ.erase deletion.site.atom) dimension
          (free, childState)) ≠ 0)
      (atom : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
        false).incidence.Atom) :
      childState.2 atom ∈ Set.Ioo a b := by
    have sameClock := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time
      R.data R.wf (Finset.univ.erase deletion.site.atom) (free, childState) atom
    rw [ActualNormalCFixedReadback.fixedAtom_original R.data R.wf deletion.site.atom atom]
      at sameClock
    exact sameClock ▸ clock scalar _ nonzero
  have estimate := normal_three_gaussian_inventory_event_step deletion R.full shape next.1 next.2
    positiveDimension epsilon gamma a b positive gammaPositive C finiteC free
      (fun parent => current.lift (fun _ original => G original) scalar parent)
        measurableU (supported scalar) (previous scalar) clocks E measurableE (event scalar)
  refine ⟨estimate.1.trans_eq ?_, estimate.2⟩
  dsimp only [mass]
  simp only [div_eq_mul_inv]
  ac_rfl

end FoldNode

end

end Boltzmann.Estimates.Section92ActualThirtyThreeAFoldEventO
