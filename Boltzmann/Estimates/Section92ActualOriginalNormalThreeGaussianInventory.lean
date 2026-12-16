module

public import Boltzmann.Estimates.Section92ActualOriginalNormalThreeNumericalReadback
public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJoint
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.ActualOneFixedTopAngular
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Section14RegularRelativeSpeed
public import Boltzmann.Estimates.CollisionLocalizationIntegral

/-!
# The original normal-three single-step Gaussian inventory

The actual chosen normalStepKernel retains its original fixed tuple and
signed open clock interval. Its OWN copied readbacks transport the local
finite-coefficient induction bound, including unpaid head times tail.
The existing normalized angular laws pay exactly one partner Gaussian
and the full sphere at the same gamma. HUB supplies the subsequent fold
of the actual prefix current; no whole-word rate is assumed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalNormalThreeGaussianInventory

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutRawStateRecovery MixedFixedRootComposition ActualNativeFreeSpine
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ReviewerP814MixedTwoNativeInsertion
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualOneFixedBottomAngular BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
open Section92ActualCanonicalPrefixJoint
open Section92ActualOriginalNormalThreeNumericalReadback
open scoped ENNReal BigOperators InnerProductSpace ProbabilityTheory

noncomputable section
attribute [local instance 900] Fintype.ofFinite

private def bottomEnergy {M : RawIncidence} {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  ∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2

private def gaussian (gamma energy : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-gamma * energy))

private def sideEdge {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) (side : Side)
    (slot : Fin 2) : M.Edge :=
  match side with
  | .bottom => presentation.bottomEdgeAtSlot slot
  | .top => presentation.topEdgeAtSlot slot

private def sideEnvelope {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (presentation : M.Definition73AtomBranchPresentation atom)
    (side : Side) (gamma a b : ℝ) (D : ℝ≥0∞)
    (child : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  if child.2 atom ∈ Set.Ioo a b then
    (D * ENNReal.ofReal (Real.exp (-gamma *
      ‖(child.1 (sideEdge presentation side 1)).2‖ ^ 2))) /
      ENNReal.ofReal (1 + ‖(child.1 (sideEdge presentation side 0)).2 -
        (child.1 (sideEdge presentation side 1)).2‖)
  else 0

private theorem measurable_sideEnvelope {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (presentation : M.Definition73AtomBranchPresentation atom)
    (side : Side) (gamma a b : ℝ) (D : ℝ≥0∞) :
    Measurable (sideEnvelope (d := d) atom presentation side gamma a b D) := by
  unfold sideEnvelope
  apply Measurable.ite
    (measurableSet_Ioo.preimage ((measurable_pi_apply atom).comp measurable_snd))
  · fun_prop
  · exact measurable_const

private theorem lintegral_const_if
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (p : Prop) [Decidable p] (f : X → ℝ≥0∞) :
    (∫⁻ x, if p then f x else 0 ∂mu) =
      if p then ∫⁻ x, f x ∂mu else 0 := by
  by_cases hp : p <;> simp [hp]

private theorem flux_div_bound {d : ℕ}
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

private theorem box_integral {d : ℕ} (gamma : ℝ) (D : ℝ≥0∞)
    (finiteD : D ≠ ⊤) (window : Set ℝ) (windowMeasurable : MeasurableSet window) :
    (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v : Velocity d,
      if time ∈ window then D * ENNReal.ofReal (Real.exp (-gamma * ‖v‖ ^ 2)) else 0
      ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      volume window * collisionLocalizationMass gamma d * D := by
  simp only [lintegral_const_if, lintegral_const_mul' _ _ finiteD, lintegral_const]
  change (∫⁻ time : ℝ, if time ∈ window then
    D * (gaussianMass gamma d * HardSphere.collisionSphereMeasure d Set.univ) else 0) = _
  calc
    _ = (D * (gaussianMass gamma d *
        HardSphere.collisionSphereMeasure d Set.univ)) * volume window := by
      simpa only [Set.indicator_apply] using
        lintegral_indicator_const (μ := (volume : Measure ℝ)) windowMeasurable
          (D * (gaussianMass gamma d * HardSphere.collisionSphereMeasure d Set.univ))
    _ = volume window * collisionLocalizationMass gamma d * D := by
      unfold collisionLocalizationMass
      ac_rfl

private theorem bottom_envelope_le
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedBottomPhase d M)
    (gamma a b : ℝ) (D : ℝ≥0∞) (finiteD : D ≠ ⊤) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ child, sideEnvelope atom (presentations atom) .bottom gamma a b D child
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
      volume (Set.Ioo a b) * collisionLocalizationMass gamma d * D := by
  intro atom
  let presentation := presentations atom
  let first : FixedBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 0,
      (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
  have secondNotFixed : presentation.bottomEdgeAtSlot 1 ∉ M.fixedEndEdges := by
    intro member
    have slots : (1 : Fin 2) = 0 :=
      presentation.bottomEdgeAtSlot_injective hpath ((fixed_shape _).mp member)
    norm_num at slots
  let secondEdge : ComplementBottomEdge M :=
    ⟨⟨presentation.bottomEdgeAtSlot 1,
      (bottom_shape _).mpr (Or.inr rfl)⟩, secondNotFixed⟩
  let z₁ := fixed first
  let bottom := fun second : PhasePoint d =>
    (bottomSplit d M).symm (fixed, fun _ : ComplementBottomEdge M => second)
  let seed := fun second : PhasePoint d => definition73BottomSeed (bottom second)
  let input (time : ℝ) (omega : HardSphere.CollisionNormal d)
      (v₂ : Velocity d) : Definition73AllEdgeRealAssociatedVariables d M :=
    presentation.updateAllEdgePhaseTimeState
      (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
      (definition73SerialOutput (M.atomKind atom) epsilon
        (time, (z₁,
          (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time)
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
      sideEnvelope atom presentation .bottom gamma a b D (input time omega v₂) =
        if time ∈ Set.Ioo a b then
          (D * ENNReal.ofReal (Real.exp (-gamma * ‖v₂‖ ^ 2))) /
            ENNReal.ofReal (1 + ‖z₁.2 - v₂‖) else 0 := by
    change (if (input time omega v₂).2 atom ∈ Set.Ioo a b then
      (D * ENNReal.ofReal (Real.exp
        (-gamma * ‖((input time omega v₂).1 secondEdge.1.1).2‖ ^ 2))) /
        ENNReal.ofReal (1 + ‖((input time omega v₂).1 first.1.1).2 -
          ((input time omega v₂).1 secondEdge.1.1).2‖) else 0) = _
    rw [time_read, first_read, second_read]
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        sideEnvelope atom presentation .bottom gamma a b D (input time omega v₂) ≤
        if time ∈ Set.Ioo a b then
          D * ENNReal.ofReal (Real.exp (-gamma * ‖v₂‖ ^ 2)) else 0 := by
    rw [envelope_read]
    by_cases member : time ∈ Set.Ioo a b
    · simp only [ite_eq_left member]
      exact flux_div_bound z₁.2 v₂ omega D _
    · simp only [ite_eq_right member, mul_zero]
      exact le_rfl
  rw [ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    hd schedule hpath presentations one bottom_shape fixed_shape he fixed
      (measurable_sideEnvelope atom presentation .bottom gamma a b D)]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
    ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
      sideEnvelope atom presentation .bottom gamma a b D (input time omega v₂)
    ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  rw [← box_integral gamma D finiteD (Set.Ioo a b) measurableSet_Ioo]
  exact lintegral_mono fun time => lintegral_mono fun omega =>
    lintegral_mono fun v₂ => by
      have bound := pointwise time omega v₂
      by_cases member : time ∈ Set.Ioo a b
      · simpa only [ite_eq_left member] using bound
      · simpa only [ite_eq_right member] using bound

private theorem top_envelope_le
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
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
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d M)
    (gamma a b : ℝ) (D : ℝ≥0∞) (finiteD : D ≠ ⊤) :
    let atom := schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ child, sideEnvelope atom (presentations atom) .top gamma a b D child
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤
      volume (Set.Ioo a b) * collisionLocalizationMass gamma d * D := by
  intro atom
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let presentation := presentations atom
  let kind := M.atomKind atom
  let first : FixedTopEdge M :=
    ⟨⟨presentation.topEdgeAtSlot 0, (top_shape _).mpr (Or.inl rfl)⟩,
      (fixed_shape _).mpr rfl⟩
  let owners := actualBottomOwnerPair schedule presentations index
  let top := fun second : PhasePoint d =>
    (topSplit hpath).symm (fixed, fun _ : ComplementTopLine hpath => second)
  let phaseFlip := fun phase : PhasePoint d =>
    match kind with | .C => (phase.1, -phase.2) | .O => phase
  let outputFlip := fun output : ℝ × (PhasePoint d × PhasePoint d) =>
    match kind with | .C => reverseOutput output | .O => output
  let clock := fun time : ℝ => match kind with | .C => -time | .O => time
  let anchor := phaseFlip (fixed first)
  let decode := fun (second : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2),
          ((fixed first, second), output.1)))
  let partner := fun (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) =>
    (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
  let forward := fun (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) =>
    (time, definition73SerialOutput kind epsilon (time, (anchor, partner time omega velocity)))
  let input := fun (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) =>
    decode (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity))
  have decodeRead (second : PhasePoint d) (output : ℝ × (PhasePoint d × PhasePoint d)) :
      (presentation.outgoingPhasePair (decode second output).1,
        (decode second output).2 atom) = ((fixed first, second), output.1) :=
    terminalRawChart_append_output schedule hpath presentations index one.symm
      (backwardZeroHistory hpath
        (Function.update (Function.update (top second)
          owners.1 output.2.1) owners.2 output.2.2))
      ((fixed first, second), output.1)
  have first_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.topEdgeAtSlot 0) = fixed first :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.1.1)
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
  have second_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).1 (presentation.topEdgeAtSlot 1) =
        phaseFlip (partner time omega velocity) :=
    congrArg (fun output : Definition73LocalPhaseTimeOutput d => output.1.2)
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
  have time_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      (input time omega velocity).2 atom = clock time := by
    have read := congrArg Prod.snd
      (decodeRead (phaseFlip (partner time omega velocity)) (outputFlip (forward time omega velocity)))
    change (input time omega velocity).2 atom =
      (outputFlip (forward time omega velocity)).1 at read
    rw [read]
    cases hkind : kind with
    | C => simp only [outputFlip, forward, clock, hkind, reverseOutput]
    | O => simp only [outputFlip, forward, clock, hkind]
  have phase_norm (phase : PhasePoint d) : ‖(phaseFlip phase).2‖ = ‖phase.2‖ := by
    cases hkind : kind
    · simp only [phaseFlip, hkind, norm_neg]
    · simp only [phaseFlip, hkind]
  have clockMP : MeasurePreserving clock (volume : Measure ℝ) (volume : Measure ℝ) := by
    cases hkind : kind with
    | C => simpa only [clock, hkind] using Measure.measurePreserving_neg (volume : Measure ℝ)
    | O =>
        simp only [clock, hkind]
        exact MeasurePreserving.id (volume : Measure ℝ)
  let window : Set ℝ := clock ⁻¹' Set.Ioo a b
  have windowMeasurable : MeasurableSet window :=
    measurableSet_Ioo.preimage clockMP.measurable
  have windowVolume : volume window = volume (Set.Ioo a b) :=
    clockMP.measure_preimage measurableSet_Ioo.nullMeasurableSet
  have pair_norm (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 0)).2 -
        ((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2‖ =
          ‖anchor.2 - velocity‖ := by
    rw [first_read, second_read]
    cases hkind : kind with
    | C =>
        simp only [anchor, phaseFlip, hkind, partner]
        rw [show -(fixed first).2 - velocity = -((fixed first).2 - -velocity) by module,
          norm_neg]
    | O => simp only [anchor, phaseFlip, hkind, partner]
  have envelope_read (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      sideEnvelope atom presentation .top gamma a b D (input time omega velocity) =
        if time ∈ window then
          (D * ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2))) /
            ENNReal.ofReal (1 + ‖anchor.2 - velocity‖) else 0 := by
    have timeMember :
        (input time omega velocity).2 atom ∈ Set.Ioo a b ↔ time ∈ window := by
      rewrite [time_read]
      rfl
    by_cases member : time ∈ window
    · have actualMember := timeMember.mpr member
      simp only [sideEnvelope, ite_eq_left actualMember, ite_eq_left member, sideEdge]
      rw [pair_norm, second_read, phase_norm]
    · have actualOutside : (input time omega velocity).2 atom ∉ Set.Ioo a b :=
        fun actualMember => member (timeMember.mp actualMember)
      simp only [sideEnvelope, ite_eq_right actualOutside, ite_eq_right member]
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        sideEnvelope atom presentation .top gamma a b D (input time omega velocity) ≤
        if time ∈ window then
          D * ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2)) else 0 := by
    rw [envelope_read]
    by_cases member : time ∈ window
    · simp only [ite_eq_left member]
      exact flux_div_bound anchor.2 velocity omega D _
    · simp only [ite_eq_right member, mul_zero]
      exact le_rfl
  rw [ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
    hd schedule hpath presentations one top_shape fixed_shape he fixed
      (measurable_sideEnvelope atom presentation .top gamma a b D)]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
    ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
      sideEnvelope atom presentation .top gamma a b D (input time omega velocity)
    ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  calc
    _ ≤ ∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        if time ∈ window then
          D * ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2)) else 0
        ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume :=
      lintegral_mono fun time => lintegral_mono fun omega =>
        lintegral_mono fun velocity => pointwise time omega velocity
    _ = volume window * collisionLocalizationMass gamma d * D :=
      box_integral gamma D finiteD window windowMeasurable
    _ = volume (Set.Ioo a b) * collisionLocalizationMass gamma d * D := by
      rw [windowVolume]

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
private theorem chosen_pointwise_of_own_reads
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
      (C * gaussian gamma (bottomEnergy (recoverOriginalCutPair source wf S d (free, child)))) /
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
      gaussian gamma (bottomEnergy free)
    let Gp := gaussian gamma (‖(child.1 (sideEdge (pB atom) side 1)).2‖ ^ 2)
    let W := ENNReal.ofReal
      (1 + ‖(child.1 (sideEdge (pB atom) side 0)).2 -
        (child.1 (sideEdge (pB atom) side 1)).2‖)
    u ≤ D * Gp / W ∧ u * W ≤ D * Gp := by
  intro witnesses pB side atom D Gp W
  let parent := recoverOriginalCutPair source wf S d (free, child)
  let tail := ENNReal.ofReal (nativeUnpaidSpeed next d free)
  let weight : ℝ := 1 + ‖(child.1 (sideEdge (pB atom) side 0)).2 -
    (child.1 (sideEdge (pB atom) side 1)).2‖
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
      ‖(child.1 (sideEdge (pB atom) side 0)).2 -
        (child.1 (sideEdge (pB atom) side 1)).2‖ =
      ‖((canonicalFamily wf deletion.site.atom).incomingPhasePair parent.1).1.2 -
        ((canonicalFamily wf deletion.site.atom).incomingPhasePair parent.1).2.2‖ := by
    cases side with
    | bottom => simpa only [sideEdge] using incoming
    | top =>
        simpa only [sideEdge] using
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
  change bottomEnergy parent = bottomEnergy free +
    ‖(child.1 (sideEdge (pB atom) side 1)).2‖ ^ 2 at energy
  have gaussianSplit : gaussian gamma (bottomEnergy parent) =
      gaussian gamma (bottomEnergy free) * Gp := by
    change ENNReal.ofReal (Real.exp (-gamma * bottomEnergy parent)) =
      ENNReal.ofReal (Real.exp (-gamma * bottomEnergy free)) *
        ENNReal.ofReal (Real.exp (-gamma * ‖(child.1 (sideEdge (pB atom) side 1)).2‖ ^ 2))
    rw [energy]
    have exponent : -gamma * (bottomEnergy free +
        ‖(child.1 (sideEdge (pB atom) side 1)).2‖ ^ 2) =
        -gamma * bottomEnergy free +
          -gamma * ‖(child.1 (sideEdge (pB atom) side 1)).2‖ ^ 2 := by ring
    rw [exponent, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have envelope : u ≤ D * Gp / W := by
    calc
      u ≤ (C * gaussian gamma (bottomEnergy parent)) /
          ENNReal.ofReal (nativeUnpaidSpeed
            (.kept S (.normalThree deletion shape) freeTree next) d parent) := previousHere
      _ = D * Gp / W := by
        rw [gaussianSplit, denominator]
        dsimp only [D]
        change C * (gaussian gamma (bottomEnergy free) * Gp) / (W * tail) =
          ((C / tail) * gaussian gamma (bottomEnergy free)) * Gp / W
        simp only [div_eq_mul_inv]
        rw [ENNReal.mul_inv (Or.inl Wzero) (Or.inl Wtop)]
        ac_rfl
  exact ⟨envelope, by
    have weighted := mul_le_mul' envelope (le_refl W)
    rw [ENNReal.div_mul_cancel Wzero Wtop] at weighted
    exact weighted⟩

-- This yields the exact sharp RHS finiteness, independently of the angular
-- backend. No positivity/nonzero hypothesis on C or Gaussian mass is needed.
private theorem sharp_rhs_ne_top
    (freeTree : ActualProfileCutTree.CutTree
      (generalCutOutputData source wf S true) awf)
    (next : CoSpine freeTree) (d : ℕ) (gamma a b : ℝ)
    (gammaPositive : 0 < gamma) (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (free : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
    volume (Set.Ioo a b) * collisionLocalizationMass gamma d *
      ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
        gaussian gamma (bottomEnergy free)) ≠ ⊤ := by
  have tailPositive : 0 < nativeUnpaidSpeed next d free :=
    zero_lt_one.trans_le (native_unpaid_speed_one next d free)
  have tailZero : ENNReal.ofReal (nativeUnpaidSpeed next d free) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr tailPositive
  have _tailFinite : ENNReal.ofReal (nativeUnpaidSpeed next d free) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have coefficientFinite : C / ENNReal.ofReal (nativeUnpaidSpeed next d free) ≠ ⊤ :=
    ENNReal.div_ne_top finiteC tailZero
  have freeGaussianFinite : gaussian gamma (bottomEnergy free) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have clockFinite : volume (Set.Ioo a b) ≠ (⊤ : ℝ≥0∞) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have massFinite : collisionLocalizationMass gamma d ≠ ⊤ :=
    collisionLocalizationMass_ne_top (d := d) gammaPositive
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top clockFinite massFinite)
    (ENNReal.mul_ne_top coefficientFinite freeGaussianFinite)

theorem normal_three_gaussian_inventory_step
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
      ∀ atom, child.2 atom ∈ Set.Ioo a b) :
    let value := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
      (∫⁻ parent, U parent ∂normalStepKernel deletion full shape d epsilon free)
    value ≤ volume (Set.Ioo a b) * collisionLocalizationMass gamma d *
      ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
        ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (A).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) ∧ value ≠ ⊤ := by
  intro value
  let witnesses := ActualNormalThreeNativeSource.exists_original_eq_free_native
    deletion full shape (canonicalSchedule wf) (canonicalSchedule deletion.targetWellFormed)
      (canonicalSchedule awf) (canonicalFamily wf) (canonicalFamily deletion.targetWellFormed)
      (canonicalFamily awf)
  let pB := witnesses.choose_spec.choose
  let side := witnesses.choose_spec.choose_spec.choose_spec.choose
  let atom := witnesses.choose
  have info := witnesses.choose_spec.choose_spec.choose_spec.choose_spec
  let native := fixedSideKernel B bwf pB side d epsilon
  let copied := copiedBoundary source wf S full d free
  let R := fun child => recoverOriginalCutPair source wf S d (free, child)
  let D := (C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
    gaussian gamma (bottomEnergy free)
  let W := sideEnvelope (d := d) atom (pB atom) side gamma a b D
  letI : IsSFiniteKernel native := isSFiniteKernel_fixedSideKernel B bwf pB side d epsilon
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
      have pointwise := chosen_pointwise_of_own_reads deletion full shape freeTree next d
        epsilon gamma positive C (U (R child)) free child reads.1 reads.2.1 reads.2.2
        contacts (previous (R child))
      have clock := clocks child zero atom
      simp only [W, sideEnvelope, ite_eq_left clock]
      exact pointwise.1
  have tailPositive : 0 < nativeUnpaidSpeed next d free :=
    zero_lt_one.trans_le (native_unpaid_speed_one next d free)
  have finiteD : D ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.div_ne_top finiteC (ENNReal.ofReal_ne_zero_iff.mpr tailPositive))
    ENNReal.ofReal_ne_top
  have one : (B).incidence.atomCount = 1 := info.1
  have onlyAtom (other : (B).incidence.Atom) : other = atom := by
    obtain ⟨sole, all, _degree⟩ := shape
    have same (other : (B).incidence.Atom) : other = sole :=
      Finset.mem_singleton.mp (all ▸ Finset.mem_univ other)
    exact (same other).trans (same atom).symm
  have fixedShape : ∀ edge : (B).incidence.Edge, edge ∈ (B).incidence.fixedEndEdges ↔
      edge = sideEdge (pB atom) side 0 := by
    intro edge
    have fact := info.2.2.2.1 edge
    split at fact
    · have hs : side = .bottom := by assumption
      simpa only [sideEdge, hs] using fact
    · have hs : side = .top := by assumption
      simpa only [sideEdge, hs] using fact
  let schedule := canonicalSchedule bwf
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
  have angular : ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
      (∫⁻ child, W child ∂native copied) ≤
      volume (Set.Ioo a b) * collisionLocalizationMass gamma d * D := by
    cases hside : side with
    | bottom =>
        have atIndex : schedule.atomAt (Fin.cast one.symm (0 : Fin 1)) = atom := onlyAtom _
        have bottoms : ∀ edge : (B).incidence.Edge, (B).incidence.IsBottomEnd edge ↔
            edge = (pB (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
            edge = (pB (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1 := by
          rw [atIndex]
          exact bottomShape
        have fixed : ∀ edge : (B).incidence.Edge, edge ∈ (B).incidence.fixedEndEdges ↔
            edge = (pB (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 := by
          intro edge
          rw [atIndex]
          simpa only [sideEdge, hside] using fixedShape edge
        have bound := bottom_envelope_le dimension schedule (bwf).linePathWellFormed pB
          one bottoms fixed positive (fun edge => copied ⟨edge.1.val, edge.property⟩)
            gamma a b D finiteD
        rw [atIndex] at bound
        simpa only [W, native, fixedSideKernel, hside, Kernel.comap_apply, schedule] using bound
    | top =>
        let index : Fin (B).incidence.atomCount := ⟨0, by omega⟩
        have atIndex : schedule.atomAt index = atom := onlyAtom _
        have tops : ∀ edge : (B).incidence.Edge, (B).incidence.IsTopEnd edge ↔
            edge = (pB (schedule.atomAt index)).topEdgeAtSlot 0 ∨
            edge = (pB (schedule.atomAt index)).topEdgeAtSlot 1 := by
          rw [atIndex]
          exact topShape
        have fixed : ∀ edge : (B).incidence.Edge, edge ∈ (B).incidence.fixedEndEdges ↔
            edge = (pB (schedule.atomAt index)).topEdgeAtSlot 0 := by
          intro edge
          rw [atIndex]
          simpa only [sideEdge, hside] using fixedShape edge
        have bound := top_envelope_le dimension schedule (bwf).linePathWellFormed pB
          one tops fixed positive (fun edge => copied ⟨edge.1.val, edge.property⟩)
            gamma a b D finiteD
        rw [atIndex] at bound
        simpa only [W, native, fixedSideKernel, hside, Kernel.comap_apply, schedule] using bound
  have bound : value ≤ volume (Set.Ioo a b) * collisionLocalizationMass gamma d *
      ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
        ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (A).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) := by
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        (∫⁻ parent, U parent ∂normalStepKernel deletion full shape d epsilon free) ≤ _
    rw [pullback]
    exact (mul_le_mul' le_rfl (lintegral_mono_ae bounded)).trans angular
  exact ⟨bound, ne_top_of_le_ne_top
    (sharp_rhs_ne_top deletion freeTree next d gamma a b gammaPositive C finiteC free) bound⟩

end NormalThree

end
end Boltzmann.Estimates.Section92ActualOriginalNormalThreeGaussianInventory
