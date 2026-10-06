module

public import Boltzmann.Estimates.Section14ThreeBottomAngularNormal
public import Boltzmann.Estimates.Section14ThreeTopAngularNormal
public import Boltzmann.Estimates.Section14SupportedCausalNormal

/-!
# Ordinary Three Gaussian integration preserves the original clock test

The actual normalized one-atom angular source is majorized with its
ORIGINAL signed clock still inside a measurable nonnegative test. Only
the normal and partner velocity are integrated out. This supplies the
clock-preserving ordinary Three step needed to consume the original
projected strict-clock domain with the SAME P9.8 prefactor in14.28/P6.1.
No independent time-window replacement or whole physical source identity
is asserted. Both fixed orientations and C/O signs are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14ThreeClockGaussian
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open RetainedFixedBottomDisintegration ActualOneFixedBottomAngular
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface TerminalRawAppendReadback CollisionJointReversal
open scoped ENNReal InnerProductSpace ProbabilityTheory BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private theorem flux_le_weight {d : ℕ}
    (first second : Velocity d) (omega : HardSphere.CollisionNormal d) :
    -min (⟪first - second, (omega : Velocity d)⟫_ℝ) 0 ≤ 1 + ‖first - second‖ := by
  have inner : |⟪first - second, (omega : Velocity d)⟫_ℝ| ≤ ‖first - second‖ := by
    simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
      abs_real_inner_le_norm (first - second) (omega : Velocity d)
  rw [← max_neg_neg, neg_zero]
  exact (max_le ((neg_le_abs _).trans inner) (norm_nonneg _)).trans (by linarith)

private theorem retainedFixedBottom_gaussian_clock_majorant
    {M : RawIncidence} {d : ℕ} (hd : 0 < d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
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
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ → ℝ) (measurableB : Measurable B) (nonnegativeB : ∀ time, 0 ≤ B time) (gamma : ℝ)
    (bound : ∀ state, |Q state| *
      (1 + ‖(state.1 ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)).2 - (state.1 ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖) ≤
        B (state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) * Real.exp (-gamma * ‖(state.1 ((presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)).2‖ ^ 2)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, ENNReal.ofReal |Q state|
        ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
      (∫⁻ time : ℝ, ENNReal.ofReal (B time) ∂volume) *
        Estimates.collisionLocalizationMass gamma d := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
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
  have original_bound (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      |Q (input time omega v₂)| * (1 + ‖z₁.2 - v₂‖) ≤
        B (time) * Real.exp (-gamma * ‖v₂‖ ^ 2) := by
    have weighted := bound (input time omega v₂)
    change |Q (input time omega v₂)| *
      (1 + ‖((input time omega v₂).1 first.1.1).2 -
        ((input time omega v₂).1 secondEdge.1.1).2‖) ≤
      B ((input time omega v₂).2 atom) * Real.exp (-gamma * ‖((input time omega v₂).1 secondEdge.1.1).2‖ ^ 2) at weighted
    simpa only [first_read, second_read, time_read] using weighted
  let box (time : ℝ) (v₂ : Velocity d) : ℝ≥0∞ :=
    ENNReal.ofReal (B (time)) * ENNReal.ofReal (Real.exp (-gamma * ‖v₂‖ ^ 2))
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (v₂ : Velocity d) :
      ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega v₂)| ≤ box time v₂ := by
    have realBound : (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
        |Q (input time omega v₂)| ≤ B (time) * Real.exp (-gamma * ‖v₂‖ ^ 2) := by
      calc
        _ ≤ (1 + ‖z₁.2 - v₂‖) * |Q (input time omega v₂)| :=
          mul_le_mul_of_nonneg_right (flux_le_weight _ _ _) (abs_nonneg _)
        _ = |Q (input time omega v₂)| * (1 + ‖z₁.2 - v₂‖) := mul_comm _ _
        _ ≤ _ := original_bound time omega v₂
    dsimp only [box]
    rw [← ENNReal.ofReal_mul (neg_nonneg.mpr (min_le_right _ _)),
      ← ENNReal.ofReal_mul (nonnegativeB (time))]
    exact ENNReal.ofReal_le_ofReal realBound
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        box time v₂ ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      (∫⁻ time : ℝ, ENNReal.ofReal (B time) ∂volume) *
        Estimates.collisionLocalizationMass gamma d := by
    simp only [box, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
    change (∫⁻ time : ℝ, ENNReal.ofReal (B (time)) *
      (Estimates.gaussianMass gamma d * HardSphere.collisionSphereMeasure d Set.univ) ∂volume) = _
    rw [lintegral_mul_const (f := fun time : ℝ => ENNReal.ofReal (B time)) _
      (ENNReal.measurable_ofReal.comp measurableB)]
    dsimp only [Estimates.collisionLocalizationMass]
  rw [lintegral_retainedFixedBottomKernel_normalized_angular hd schedule hpath
    presentations one bottom_shape fixed_shape he fixed hQ.abs.ennreal_ofReal]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
    ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
      ENNReal.ofReal |Q (input time omega v₂)|
    ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  rw [← box_integral]
  exact lintegral_mono fun time => lintegral_mono fun omega =>
    lintegral_mono fun v₂ => pointwise time omega v₂

private theorem retainedFixedTop_gaussian_clock_majorant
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
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (B : ℝ → ℝ) (measurableB : Measurable B) (nonnegativeB : ∀ time, 0 ≤ B time) (gamma : ℝ)
    (bound : ∀ state, |Q state| *
      (1 + ‖(state.1 ((presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 0)).2 - (state.1 ((presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2‖) ≤
        B (state.2 (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))) * Real.exp (-gamma * ‖(state.1 ((presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))).topEdgeAtSlot 1)).2‖ ^ 2)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, ENNReal.ofReal |Q state|
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) ≤
      (∫⁻ time : ℝ, ENNReal.ofReal (B time) ∂volume) *
        Estimates.collisionLocalizationMass gamma d := by
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let atom := schedule.atomAt index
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
  have original_bound (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      |Q (input time omega velocity)| * (1 + ‖anchor.2 - velocity‖) ≤
        B (clock time) * Real.exp (-gamma * ‖velocity‖ ^ 2) := by
    have weighted := bound (input time omega velocity)
    change |Q (input time omega velocity)| *
      (1 + ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 0)).2 -
        ((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2‖) ≤
      B ((input time omega velocity).2 atom) * Real.exp (-gamma * ‖((input time omega velocity).1 (presentation.topEdgeAtSlot 1)).2‖ ^ 2) at weighted
    rw [pair_norm, second_read, phase_norm, time_read] at weighted
    exact weighted
  let box (time : ℝ) (velocity : Velocity d) : ℝ≥0∞ :=
    ENNReal.ofReal (B (clock time)) * ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2))
  have pointwise (time : ℝ) (omega : HardSphere.CollisionNormal d) (velocity : Velocity d) :
      ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        ENNReal.ofReal |Q (input time omega velocity)| ≤ box time velocity := by
    have realBound : (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
        |Q (input time omega velocity)| ≤ B (clock time) * Real.exp (-gamma * ‖velocity‖ ^ 2) := by
      calc
        _ ≤ (1 + ‖anchor.2 - velocity‖) * |Q (input time omega velocity)| :=
          mul_le_mul_of_nonneg_right (flux_le_weight _ _ _) (abs_nonneg _)
        _ = |Q (input time omega velocity)| * (1 + ‖anchor.2 - velocity‖) := mul_comm _ _
        _ ≤ _ := original_bound time omega velocity
    dsimp only [box]
    rw [← ENNReal.ofReal_mul (neg_nonneg.mpr (min_le_right _ _)),
      ← ENNReal.ofReal_mul (nonnegativeB (clock time))]
    exact ENNReal.ofReal_le_ofReal realBound
  have box_integral :
      (∫⁻ time : ℝ, ∫⁻ _omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        box time velocity ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) =
      (∫⁻ time : ℝ, ENNReal.ofReal (B time) ∂volume) *
        Estimates.collisionLocalizationMass gamma d := by
    simp only [box, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
    change (∫⁻ time : ℝ, ENNReal.ofReal (B (clock time)) *
      (Estimates.gaussianMass gamma d * HardSphere.collisionSphereMeasure d Set.univ) ∂volume) = _
    rw [lintegral_mul_const (f := fun time : ℝ => ENNReal.ofReal (B (clock time))) _
      (ENNReal.measurable_ofReal.comp (measurableB.comp clockMP.measurable))]
    rw [clockMP.lintegral_comp (f := fun time : ℝ => ENNReal.ofReal (B time))
      (ENNReal.measurable_ofReal.comp measurableB)]
    dsimp only [Estimates.collisionLocalizationMass]
  rw [ActualOneFixedTopAngular.lintegral_retainedFixedTopKernel_normalized_angular
    hd schedule hpath presentations one top_shape fixed_shape he fixed hQ.abs.ennreal_ofReal]
  change (∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
    ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
      ENNReal.ofReal |Q (input time omega velocity)|
    ∂volume ∂HardSphere.collisionSphereMeasure d ∂volume) ≤ _
  rw [← box_integral]
  exact lintegral_mono fun time => lintegral_mono fun omega =>
    lintegral_mono fun velocity => pointwise time omega velocity

private abbrev sideEdge {M : RawIncidence} (atom : M.Atom) (side : Side)
    (p : M.Definition73AtomBranchPresentationFamily) (slot : Fin 2) : M.Edge :=
  match side with
  | .bottom => (p atom).bottomEdgeAtSlot slot
  | .top => (p atom).topEdgeAtSlot slot

private theorem measurable_factor (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom) (side : Side)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) {d : ℕ} :
    Measurable (section14ThreeEndGaussianFactor (d := d) data tau epsilon beta atom side p) := by
  unfold section14ThreeEndGaussianFactor
  apply Measurable.ite
  · exact ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd).inter ((p atom).measurableSet_definition73RegularContactStateSet epsilon)
  · fun_prop
  · exact measurable_const

private theorem signed_energy_partner {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (side : Side) (p : M.Definition73AtomBranchPresentationFamily)
    (path : M.LinePathWellFormed)
    (bottom : ∀ edge, M.IsBottomEnd edge ↔ edge = (p atom).bottomEdgeAtSlot 0 ∨
      edge = (p atom).bottomEdgeAtSlot 1)
    (_top : ∀ edge, M.IsTopEnd edge ↔ edge = (p atom).topEdgeAtSlot 0 ∨
      edge = (p atom).topEdgeAtSlot 1)
    (fixed : ∀ edge, edge ∈ M.fixedEndEdges ↔ edge = sideEdge atom side p 0)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    ((∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) =
        ‖(state.1 (sideEdge atom side p 1)).2‖ ^ 2 := by
  have bottoms : M.bottomEndEdges = {(p atom).bottomEdgeAtSlot 0, (p atom).bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [M.mem_bottomEndEdges, RawIncidence.IsBottomEnd, Finset.mem_insert, Finset.mem_singleton] using bottom edge
  have fixedSet : M.fixedEndEdges = {sideEdge atom side p 0} := by
    ext edge
    simpa only [Finset.mem_singleton] using fixed edge
  have bottomDifferent : (p atom).bottomEdgeAtSlot 0 ≠ (p atom).bottomEdgeAtSlot 1 :=
    fun equal => (by decide : (0 : Fin 2) ≠ 1) ((p atom).bottomEdgeAtSlot_injective path equal)
  have energy := ActualRegularLocalEnergy.local_energy_eq_of_regularContact (p atom) epsilon state contact
  rw [bottoms, fixedSet, Finset.sum_pair bottomDifferent, Finset.sum_singleton]
  cases side <;> dsimp only [sideEdge] at *
  · ring
  · linarith

private theorem factor_weighted (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom) (side : Side)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (path : data.incidence.LinePathWellFormed)
    (bottom : ∀ edge, data.incidence.IsBottomEnd edge ↔ edge = (p atom).bottomEdgeAtSlot 0 ∨
      edge = (p atom).bottomEdgeAtSlot 1)
    (top : ∀ edge, data.incidence.IsTopEnd edge ↔ edge = (p atom).topEdgeAtSlot 0 ∨
      edge = (p atom).topEdgeAtSlot 1)
    (fixed : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔ edge = sideEdge atom side p 0)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |section14ThreeEndGaussianFactor data tau epsilon beta atom side p state| *
      ((1 : ℝ) + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖) ≤
      Real.exp (-(beta / 8) * ‖(state.1 (sideEdge atom side p 1)).2‖ ^ 2) := by
  unfold section14ThreeEndGaussianFactor
  split_ifs with supported
  · rw [abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (by positivity))]
    change Real.exp (-(beta / 8) * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
        (1 + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖) *
        (1 + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖) ≤ _
    rw [div_mul_cancel₀ _ (by positivity),
      signed_energy_partner atom side p path bottom top fixed epsilon state supported.2]
  · simp only [abs_zero, zero_mul]
    exact Real.exp_nonneg _

private theorem lift_clock_test {X : Type*} [MeasurableSpace X]
    (mu : Measure X) (time : X → ℝ) (measurableTime : Measurable time)
    (F : X → ℝ) (measurableF : Measurable F) (a mass : ℝ≥0∞)
    (realBound : ∀ (G : ℝ → ℝ), Measurable G → (∀ value, 0 ≤ G value) →
      a * (∫⁻ state, ENNReal.ofReal |G (time state) * F state| ∂mu) ≤
        (∫⁻ value : ℝ, ENNReal.ofReal (G value) ∂volume) * mass)
    (G : ℝ → ℝ≥0∞) (measurableG : Measurable G) :
    a * (∫⁻ state, G (time state) * ENNReal.ofReal |F state| ∂mu) ≤
      (∫⁻ value : ℝ, G value ∂volume) * mass := by
  let clockSource := a • (mu.withDensity (fun state => ENNReal.ofReal |F state|)).map time
  have clockIntegral (H : ℝ → ℝ≥0∞) (measurableH : Measurable H) :
      (∫⁻ value, H value ∂clockSource) =
        a * (∫⁻ state, H (time state) * ENNReal.ofReal |F state| ∂mu) := by
    dsimp only [clockSource]
    rw [lintegral_smul_measure, lintegral_map measurableH measurableTime,
      lintegral_withDensity_eq_lintegral_mul mu (g := fun state => H (time state)) measurableF.abs.ennreal_ofReal
        (measurableH.comp measurableTime)]
    simp only [smul_eq_mul, Pi.mul_apply]
    apply congrArg (a * ·)
    apply lintegral_congr
    intro state
    exact mul_comm _ _
  have dominated : clockSource ≤ mass • (volume : Measure ℝ) := by
    apply Measure.le_iff.mpr
    intro S measurableS
    let realTest : ℝ → ℝ := S.indicator (fun _ => 1)
    let test : ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
    have nonnegative (value : ℝ) : 0 ≤ realTest value := by
      by_cases member : value ∈ S <;> simp [realTest, member]
    have pointwise (value : ℝ) : ENNReal.ofReal (realTest value) = test value := by
      by_cases member : value ∈ S <;> simp [realTest, test, member]
    have input (state : X) :
        test (time state) * ENNReal.ofReal |F state| =
          ENNReal.ofReal |realTest (time state) * F state| := by
      by_cases member : time state ∈ S <;> simp [realTest, test, member]
    have upper := realBound realTest (measurable_const.indicator measurableS) nonnegative
    have timeIntegral : (∫⁻ value : ℝ, ENNReal.ofReal (realTest value) ∂volume) = volume S :=
      (lintegral_congr pointwise).trans (lintegral_indicator_one measurableS)
    have sourceIntegral : clockSource S =
        a * (∫⁻ state, ENNReal.ofReal |realTest (time state) * F state| ∂mu) := by
      calc
        _ = ∫⁻ value, test value ∂clockSource := (lintegral_indicator_one measurableS).symm
        _ = _ := (clockIntegral test (measurable_const.indicator measurableS)).trans
          (congrArg (a * ·) (lintegral_congr input))
    rw [timeIntegral] at upper
    rw [sourceIntegral]
    simpa only [Measure.smul_apply, smul_eq_mul, mul_comm] using upper
  have result := lintegral_mono' dominated (f := G) (g := G) le_rfl
  rw [clockIntegral G measurableG, lintegral_smul_measure] at result
  simpa only [smul_eq_mul, mul_comm] using result

private theorem component_supported_clock
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule : (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                  ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    (|Section14SupportedTerminalAmplitude.factor target p tau epsilon (beta / 8) state|)
                    ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Estimates.collisionLocalizationMass (beta / 8) d := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}).linePathWellFormed
  obtain ⟨one, _port, presentations, _atAtom, _fixedForm, _uniqueFixed,
      sides, bottom_shape, top_shape⟩ :=
    ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
      sourceData wellFormed component schedule shape
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have onlyAtom (other : target.incidence.Atom) : other = atom := by
    apply schedule.indexOf_injective
    apply Fin.ext
    have first := (schedule.indexOf other).isLt
    have second := (schedule.indexOf atom).isLt
    omega
  rcases sides with ⟨_side, _portRead, fixed_shape⟩ | ⟨_side, _portRead, fixed_shape⟩
  · refine ⟨one, presentations, ?_⟩
    intro d hd epsilon positive
    letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, inferInstance, ?_, ?_, ?_⟩
    · intro T measurableT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath hd positive measurableT
    · exact ActualSingleFixedNativeReadback.nativeTopKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau beta G measurableG fixed
      let F := section14ThreeEndGaussianFactor (d := d) target tau epsilon beta atom .top presentations
      have realBound (g : ℝ → ℝ) (measurableg : Measurable g) (nonnegativeg : ∀ time, 0 ≤ g time) :
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
            (∫⁻ state, ENNReal.ofReal |g (state.2 atom) * F state|
              ∂retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed)) ≤
            (∫⁻ time : ℝ, ENNReal.ofReal (g time) ∂volume) *
              Estimates.collisionLocalizationMass (beta / 8) d := by
        let Q := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
          g (state.2 atom) * F state
        have measurableQ : Measurable Q :=
          (measurableg.comp ((measurable_pi_apply atom).comp measurable_snd)).mul
            (measurable_factor target tau epsilon beta atom .top presentations)
        have weighted := factor_weighted (d := d) target tau epsilon beta atom .top presentations hpath
          bottom_shape top_shape fixed_shape
        have bound (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
            |Q state| * ((1 : ℝ) + ‖(state.1 (sideEdge atom .top presentations 0)).2 -
              (state.1 (sideEdge atom .top presentations 1)).2‖) ≤
              g (state.2 atom) * Real.exp (-(beta / 8) * ‖(state.1 (sideEdge atom .top presentations 1)).2‖ ^ 2) := by
          dsimp only [Q, F]
          rw [abs_mul, abs_of_nonneg (nonnegativeg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (weighted state) (nonnegativeg _)
        have result := retainedFixedTop_gaussian_clock_majorant
          hd schedule hpath presentations one top_shape fixed_shape positive (chart fixed)
          Q measurableQ g measurableg nonnegativeg (beta / 8)
          (by simpa only [sideEdge, atom, Fin.cast, Fin.val_zero] using bound)
        simpa only [Q] using result
      have result := lift_clock_test
        (retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed))
        (fun state => state.2 atom) ((measurable_pi_apply atom).comp measurable_snd)
        F (measurable_factor target tau epsilon beta atom .top presentations)
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon))
        (Estimates.collisionLocalizationMass (beta / 8) d) realBound G measurableG
      have agreement (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          Section14SupportedTerminalAmplitude.factor target presentations tau epsilon (beta / 8) state = F state :=
        Section14SupportedTerminalAmplitude.factor_eq_native_one_atom
          target presentations atom onlyAtom tau positive beta .top state
      simpa only [Kernel.comap_apply, ← agreement] using result
  · refine ⟨one, presentations, ?_⟩
    intro d hd epsilon positive
    letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule presentations epsilon
    let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, inferInstance, ?_, ?_, ?_⟩
    · intro T measurableT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon measurableT
    · exact ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau beta G measurableG fixed
      let F := section14ThreeEndGaussianFactor (d := d) target tau epsilon beta atom .bottom presentations
      have realBound (g : ℝ → ℝ) (measurableg : Measurable g) (nonnegativeg : ∀ time, 0 ≤ g time) :
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
            (∫⁻ state, ENNReal.ofReal |g (state.2 atom) * F state|
              ∂retainedFixedBottomKernel schedule presentations epsilon (chart fixed)) ≤
            (∫⁻ time : ℝ, ENNReal.ofReal (g time) ∂volume) *
              Estimates.collisionLocalizationMass (beta / 8) d := by
        let Q := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
          g (state.2 atom) * F state
        have measurableQ : Measurable Q :=
          (measurableg.comp ((measurable_pi_apply atom).comp measurable_snd)).mul
            (measurable_factor target tau epsilon beta atom .bottom presentations)
        have weighted := factor_weighted (d := d) target tau epsilon beta atom .bottom presentations hpath
          bottom_shape top_shape fixed_shape
        have bound (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
            |Q state| * ((1 : ℝ) + ‖(state.1 (sideEdge atom .bottom presentations 0)).2 -
              (state.1 (sideEdge atom .bottom presentations 1)).2‖) ≤
              g (state.2 atom) * Real.exp (-(beta / 8) * ‖(state.1 (sideEdge atom .bottom presentations 1)).2‖ ^ 2) := by
          dsimp only [Q, F]
          rw [abs_mul, abs_of_nonneg (nonnegativeg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (weighted state) (nonnegativeg _)
        have result := retainedFixedBottom_gaussian_clock_majorant
          hd schedule hpath presentations one bottom_shape fixed_shape positive (chart fixed)
          Q measurableQ g measurableg nonnegativeg (beta / 8)
          (by simpa only [sideEdge, atom, Fin.cast, Fin.val_zero] using bound)
        simpa only [Q] using result
      have result := lift_clock_test
        (retainedFixedBottomKernel schedule presentations epsilon (chart fixed))
        (fun state => state.2 atom) ((measurable_pi_apply atom).comp measurable_snd)
        F (measurable_factor target tau epsilon beta atom .bottom presentations)
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon))
        (Estimates.collisionLocalizationMass (beta / 8) d) realBound G measurableG
      have agreement (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          Section14SupportedTerminalAmplitude.factor target presentations tau epsilon (beta / 8) state = F state :=
        Section14SupportedTerminalAmplitude.factor_eq_native_one_atom
          target presentations atom onlyAtom tau positive beta .bottom state
      simpa only [Kernel.comap_apply, ← agreement] using result

/-- The literal supported original factor retains any original signed-clock
weight on a genuine normal Three source at EVERY fixed boundary. The
family is chosen from the actual shape before dimension, radius and test. -/
private theorem terminal_three_supported_clock_test
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ →
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    let target := terminalData tree terminal
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                  ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    (|Section14SupportedTerminalAmplitude.factor target p tau epsilon (beta / 8) state|)
                    ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Estimates.collisionLocalizationMass (beta / 8) d := by
  induction tree with
  | leaf data wellFormed =>
      intro terminal shape
      exact component_supported_clock data wellFormed terminal
        (terminalWellFormed (.leaf data wellFormed) terminal).parentAcyclic.definition73AtomLinearization shape
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal shape
      cases terminal with
      | inl value => exact ihFree value shape
      | inr value => exact ihFixed value shape

open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open Section14TerminalTest Section14CausalNearEnvelope Section14SelectedNativeIntegration

/-- A genuine normal Three source integrates the SAME supported factor
and original signed-clock test on every inherited/copied fixed fiber.
The source is chosen before beta, clock test and other terminal inputs. -/
theorem terminal_three_supported_original_clock_test
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (terminal : TerminalComponent tree)
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                  ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G →
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                let localQ := fun state =>
                  G ((originalRead tree d terminal (reassemble tree d fixed inputs terminal state)).2 atom) *
                    ENNReal.ofReal |Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta
                      (reassemble tree d fixed inputs terminal state)|
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, localQ state
                    ∂source (terminalFixedParameters tree d fixed inputs terminal)) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Estimates.collisionLocalizationMass (beta / 8) d := by
  intro target schedule
  obtain ⟨one, p, factory⟩ := terminal_three_supported_clock_test tree terminal shape
  refine ⟨one, p, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau beta G measurableG fixed inputs localQ
  have result := bound tau beta G measurableG
    (terminalFixedParameters tree d fixed inputs terminal)
  have agreement : localQ =ᵐ[
      source (terminalFixedParameters tree d fixed inputs terminal)]
      (fun state => G (state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) *
        ENNReal.ofReal |Section14SupportedTerminalAmplitude.factor target p tau epsilon (beta / 8) state|) := by
    filter_upwards [readback (terminalFixedParameters tree d fixed inputs terminal)] with state boundary
    dsimp only [localQ, Section14SupportedCausalNormal.envelope, originalRead]
    rw [Section14TerminalTest.readback tree d fixed inputs terminal state boundary]
  rw [lintegral_congr_ae agreement]
  exact result


/-- The supported clock bound for the explicit canonical source used by
both actual near-event producers. This permits their genuine SAME source
to retain the clock bound without an a.e. source-identity substitution. -/
theorem canonical_three_supported_clock_test
    (target : MoleculeData) (hpath : target.incidence.LinePathWellFormed)
    (schedule : target.incidence.Definition73AtomLinearization)
    (presentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (one : target.incidence.atomCount = 1)
    (bottom_shape : ∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (top_shape : ∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 1)
    (side : Side)
    (fixed_shape : ∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
      edge = match side with
        | .top => (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0
        | .bottom => (presentations (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (d : ℕ) (hd : 0 < d) (epsilon : ℝ) (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞) (measurableG : Measurable G)
    (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let native := match side, fixed_shape with
      | .top, fixed_shape => retainedFixedTopKernel schedule hpath presentations epsilon
          (ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d fixed)
      | .bottom, fixed_shape => retainedFixedBottomKernel schedule presentations epsilon
          (ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d fixed)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
      (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
        (|Section14SupportedTerminalAmplitude.factor target presentations tau epsilon (beta / 8) state|)
        ∂native) ≤
      (∫⁻ time : ℝ, G time ∂volume) * Estimates.collisionLocalizationMass (beta / 8) d := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have onlyAtom (other : target.incidence.Atom) : other = atom := by
    apply schedule.indexOf_injective
    apply Fin.ext
    have first := (schedule.indexOf other).isLt
    have second := (schedule.indexOf atom).isLt
    omega
  cases side with
  | top =>
      let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
      let F := section14ThreeEndGaussianFactor (d := d) target tau epsilon beta atom .top presentations
      have realBound (g : ℝ → ℝ) (measurableg : Measurable g) (nonnegativeg : ∀ time, 0 ≤ g time) :
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
            (∫⁻ state, ENNReal.ofReal |g (state.2 atom) * F state|
              ∂retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed)) ≤
            (∫⁻ time : ℝ, ENNReal.ofReal (g time) ∂volume) *
              Estimates.collisionLocalizationMass (beta / 8) d := by
        let Q := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
          g (state.2 atom) * F state
        have measurableQ : Measurable Q :=
          (measurableg.comp ((measurable_pi_apply atom).comp measurable_snd)).mul
            (measurable_factor target tau epsilon beta atom .top presentations)
        have weighted := factor_weighted (d := d) target tau epsilon beta atom .top presentations hpath
          bottom_shape top_shape fixed_shape
        have bound (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
            |Q state| * ((1 : ℝ) + ‖(state.1 (sideEdge atom .top presentations 0)).2 -
              (state.1 (sideEdge atom .top presentations 1)).2‖) ≤
              g (state.2 atom) * Real.exp (-(beta / 8) * ‖(state.1 (sideEdge atom .top presentations 1)).2‖ ^ 2) := by
          dsimp only [Q, F]
          rw [abs_mul, abs_of_nonneg (nonnegativeg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (weighted state) (nonnegativeg _)
        have result := retainedFixedTop_gaussian_clock_majorant
          hd schedule hpath presentations one top_shape fixed_shape positive (chart fixed)
          Q measurableQ g measurableg nonnegativeg (beta / 8)
          (by simpa only [sideEdge, atom, Fin.cast, Fin.val_zero] using bound)
        simpa only [Q] using result
      have result := lift_clock_test
        (retainedFixedTopKernel schedule hpath presentations epsilon (chart fixed))
        (fun state => state.2 atom) ((measurable_pi_apply atom).comp measurable_snd)
        F (measurable_factor target tau epsilon beta atom .top presentations)
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon))
        (Estimates.collisionLocalizationMass (beta / 8) d) realBound G measurableG
      have agreement (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          Section14SupportedTerminalAmplitude.factor target presentations tau epsilon (beta / 8) state = F state :=
        Section14SupportedTerminalAmplitude.factor_eq_native_one_atom
          target presentations atom onlyAtom tau positive beta .top state
      simpa only [← agreement] using result

  | bottom =>
      let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
      let F := section14ThreeEndGaussianFactor (d := d) target tau epsilon beta atom .bottom presentations
      have realBound (g : ℝ → ℝ) (measurableg : Measurable g) (nonnegativeg : ∀ time, 0 ≤ g time) :
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
            (∫⁻ state, ENNReal.ofReal |g (state.2 atom) * F state|
              ∂retainedFixedBottomKernel schedule presentations epsilon (chart fixed)) ≤
            (∫⁻ time : ℝ, ENNReal.ofReal (g time) ∂volume) *
              Estimates.collisionLocalizationMass (beta / 8) d := by
        let Q := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
          g (state.2 atom) * F state
        have measurableQ : Measurable Q :=
          (measurableg.comp ((measurable_pi_apply atom).comp measurable_snd)).mul
            (measurable_factor target tau epsilon beta atom .bottom presentations)
        have weighted := factor_weighted (d := d) target tau epsilon beta atom .bottom presentations hpath
          bottom_shape top_shape fixed_shape
        have bound (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
            |Q state| * ((1 : ℝ) + ‖(state.1 (sideEdge atom .bottom presentations 0)).2 -
              (state.1 (sideEdge atom .bottom presentations 1)).2‖) ≤
              g (state.2 atom) * Real.exp (-(beta / 8) * ‖(state.1 (sideEdge atom .bottom presentations 1)).2‖ ^ 2) := by
          dsimp only [Q, F]
          rw [abs_mul, abs_of_nonneg (nonnegativeg _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (weighted state) (nonnegativeg _)
        have result := retainedFixedBottom_gaussian_clock_majorant
          hd schedule hpath presentations one bottom_shape fixed_shape positive (chart fixed)
          Q measurableQ g measurableg nonnegativeg (beta / 8)
          (by simpa only [sideEdge, atom, Fin.cast, Fin.val_zero] using bound)
        simpa only [Q] using result
      have result := lift_clock_test
        (retainedFixedBottomKernel schedule presentations epsilon (chart fixed))
        (fun state => state.2 atom) ((measurable_pi_apply atom).comp measurable_snd)
        F (measurable_factor target tau epsilon beta atom .bottom presentations)
        (ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon))
        (Estimates.collisionLocalizationMass (beta / 8) d) realBound G measurableG
      have agreement (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          Section14SupportedTerminalAmplitude.factor target presentations tau epsilon (beta / 8) state = F state :=
        Section14SupportedTerminalAmplitude.factor_eq_native_one_atom
          target presentations atom onlyAtom tau positive beta .bottom state
      simpa only [← agreement] using result

end
end Boltzmann.Molecule.Section14ThreeClockGaussian
