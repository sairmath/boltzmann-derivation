module

public import Boltzmann.Molecule.ActualOneFixedTopSource
public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface
public import Boltzmann.Molecule.Definition73ConditionalHistoryCoordinates

/-!
# The normalized angular formula at an original fixed top edge


Locked arXiv:2408.07818v3, Proposition 9.1(2), (9.5) and
(9.10)--(9.13), printed75--77, with the fixed-edge symmetry used in
Proposition9.2(1), printed77--78. The actual one-fixed-top source is first
expanded by C1478. The complementary phase volume is transported by
velocity negation for C and by the identity for O. The existing BOTH-kind
first-fixed position/sphere formula then applies to the complete original
raw test. The native sphere is not normalized and the single surface
radius power cancels the original associated epsilon factor exactly.

For C the displayed forward parameters have anchor (x,-v), while the
original second top is the velocity reversal of the forward partner and
the original bottom/time are reverseOutput of the forward output. Thus
the original clock is -s. For O all these maps are identities and the
original clock is s. No original time-domain restriction is changed.
Every supplied fixed tuple and possibly infinite measurable ENNReal test
is retained. There is no source-law premise, ambient-AE restriction,
integrability hypothesis, estimate, physical-fiber or full P9.2 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedTopAngular

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration BackwardPrefixBase BackwardPrefixSuccessor
open TerminalFixedTopRawSurface CollisionJointReversal
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

private theorem normalization
    {M : RawIncidence} {d : ℕ}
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
    {epsilon : ℝ} (he : 0 < epsilon) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      ENNReal.ofReal (epsilon ^ (d - 1)) = 1 := by
  classical
  let p := presentations (schedule.atomAt (⟨0, by omega⟩ : Fin M.atomCount))
  have topMem (slot : Fin 2) : M.IsTopEnd (p.topEdgeAtSlot slot) := by
    apply (top_shape _).mpr
    fin_cases slot
    · exact Or.inl rfl
    · exact Or.inr rfl
  let topEquiv : Fin 2 ≃ M.TopEnd := Equiv.ofBijective
    (fun slot => ⟨p.topEdgeAtSlot slot, topMem slot⟩)
    ⟨by
      intro a b equal
      exact p.topEdgeAtSlot_injective hpath (congrArg Subtype.val equal), by
      intro edge
      rcases (top_shape edge.1).mp edge.2 with first | second
      · exact ⟨0, Subtype.ext first.symm⟩
      · exact ⟨1, Subtype.ext second.symm⟩⟩
  have lines : M.lineCount = 2 := by
    calc
      _ = Fintype.card M.Line := Identity.card.symm
      _ = Fintype.card M.TopEnd := Fintype.card_congr hpath.lineEnds.lineEquivTopEnd
      _ = Fintype.card (Fin 2) := (Fintype.card_congr topEquiv).symm
      _ = 2 := Fintype.card_fin 2
  have edges : M.edgeCount = 4 := by
    have count := RawIncidence.edgeCount_eq_lineCount_add_two_mul_atomCount
      hpath presentations
    omega
  have fixedSet : M.fixedEndEdges = {p.topEdgeAtSlot 0} := by
    ext edge
    simpa only [Finset.mem_singleton] using fixed_shape edge
  have partition : M.starEdges.card + M.fixedEndEdges.card = M.edgeCount := by
    rw [← Finset.card_union_of_disjoint (disjoint_starEdges_fixedEndEdges M),
      starEdges_union_fixedEndEdges, M.card_edgeFinset]
  have stars : M.starEdges.card = 3 := by
    rw [fixedSet, Finset.card_singleton, edges] at partition
    omega
  have atoms : M.atomNumber = 1 := M.atomNumber_eq_atomCount.trans one
  have factor : definition73AssociatedEpsilonFactor d M epsilon =
      (epsilon ^ (d - 1))⁻¹ := by
    simp only [definition73AssociatedEpsilonFactor, definition73AssociatedEpsilonExponent,
      stars, atoms]
    norm_num only
    simp only [mul_one, zpow_neg, zpow_natCast]
  rw [factor, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (pow_ne_zero _ he.ne'), ENNReal.ofReal_one]

private theorem lintegral_three_rotate
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (mu : Measure A) (nu : Measure B) (rho : Measure C)
    [SFinite mu] [SFinite nu] [SFinite rho]
    {F : A × (B × C) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, ∫⁻ b, ∫⁻ c, F (a, (b, c)) ∂rho ∂nu ∂mu) =
      ∫⁻ b, ∫⁻ c, ∫⁻ a, F (a, (b, c)) ∂mu ∂rho ∂nu := by
  have hright : Measurable (fun bc => ∫⁻ a, F (a, bc) ∂mu) :=
    hF.lintegral_prod_left'
  calc
    _ = ∫⁻ a, ∫⁻ bc, F (a, bc) ∂nu.prod rho ∂mu := by
      apply lintegral_congr
      intro a
      exact (lintegral_prod _ (hF.comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ bc, ∫⁻ a, F (a, bc) ∂mu ∂nu.prod rho :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := lintegral_prod _ hright.aemeasurable

private theorem lintegral_regularContact_fixedFirst_phase_sphere
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (kind : AtomKind) (anchor : PhasePoint d)
    {T : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
      ∂definition73RegularContactKernel d kind (epsilon, (anchor, second))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
          let second :=
            (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
          ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
            T (second, (time, definition73SerialOutput kind epsilon (time, (anchor, second))))
          ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let K : Kernel (PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d kind).comap
      (fun second => (epsilon, (anchor, second)))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel (definition73RegularContactKernel d kind) :=
    isSFiniteKernel_definition73RegularContactKernel d kind
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  let localIntegral := fun second : PhasePoint d =>
    ∫⁻ output, T (second, output) ∂definition73RegularContactKernel d kind
      (epsilon, (anchor, second))
  have hlocal : Measurable localIntegral := by
    have h := hT.lintegral_kernel_prod_right' (κ := K)
    simpa only [K, localIntegral, Kernel.comap_apply] using h
  let second := fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
    (anchor.1 + input.2.1 • (anchor.2 - input.1) - epsilon • (input.2.2 : Velocity d), input.1)
  let F := fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
    ENNReal.ofReal (-min (⟪anchor.2 - input.1, (input.2.2 : Velocity d)⟫_ℝ) 0) *
      T (second input, (input.2.1,
        definition73SerialOutput kind epsilon (input.2.1, (anchor, second input))))
  have hsecond : Measurable second := by dsimp only [second]; fun_prop
  have htime : Measurable
      (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) => input.2.1) :=
    measurable_fst.comp measurable_snd
  have hserial : Measurable (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
      definition73SerialOutput kind epsilon (input.2.1, (anchor, second input))) :=
    (continuous_definition73SerialOutput kind epsilon).measurable.comp
      (htime.prodMk (measurable_const.prodMk hsecond))
  have hflux : Measurable (fun input : Velocity d × (ℝ × HardSphere.CollisionNormal d) =>
      ENNReal.ofReal (-min (⟪anchor.2 - input.1, (input.2.2 : Velocity d)⟫_ℝ) 0)) := by
    fun_prop
  have hF : Measurable F := hflux.mul (hT.comp (hsecond.prodMk (htime.prodMk hserial)))
  have angular (velocity : Velocity d) :
      (∫⁻ position : Position d, localIntegral (position, velocity)) =
        ENNReal.ofReal (epsilon ^ (d - 1)) *
          ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
            F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d := by
    exact FixedFirstPositionSurface.lintegral_regularContact_fixedFirst_position_sphere
      hd he kind anchor.1 anchor.2 velocity
      (hT.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  change (∫⁻ phase : PhasePoint d, localIntegral phase) =
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (velocity, (time, omega)) ∂volume ∂HardSphere.collisionSphereMeasure d
  calc
    _ = ∫⁻ velocity : Velocity d, ∫⁻ position : Position d,
        localIntegral (position, velocity) := lintegral_prod_symm _ hlocal.aemeasurable
    _ = ∫⁻ velocity : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d :=
      lintegral_congr angular
    _ = ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          F (velocity, (time, omega)) ∂HardSphere.collisionSphereMeasure d :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := congrArg (fun value : ℝ≥0∞ => ENNReal.ofReal (epsilon ^ (d - 1)) * value)
      (lintegral_three_rotate (volume : Measure (Velocity d))
        (volume : Measure ℝ) (HardSphere.collisionSphereMeasure d) hF)

/-- Exact normalized angular source for an original fixed TOP-first phase.
The kind-dependent maps display C's negative original clock and O's
unchanged clock, retaining every original raw coordinate in the same Q. -/
theorem lintegral_retainedFixedTopKernel_normalized_angular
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
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let index : Fin M.atomCount := ⟨0, by omega⟩
    let presentation := presentations (schedule.atomAt index)
    let kind := M.atomKind (schedule.atomAt index)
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
    let anchor := phaseFlip (fixed first)
    let decode := fun (second : PhasePoint d)
        (output : ℝ × (PhasePoint d × PhasePoint d)) =>
      terminalRawChart schedule hpath presentations index one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hpath
            (Function.update (Function.update (top second)
              owners.1 output.2.1) owners.2 output.2.2),
            ((fixed first, second), output.1)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ velocity : Velocity d,
        let second :=
          (anchor.1 + time • (anchor.2 - velocity) - epsilon • (omega : Velocity d), velocity)
        ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
          Q (decode (phaseFlip second)
            (outputFlip (time, definition73SerialOutput kind epsilon (time, (anchor, second)))))
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
  let index : Fin M.atomCount := ⟨0, by omega⟩
  let presentation := presentations (schedule.atomAt index)
  let kind := M.atomKind (schedule.atomAt index)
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
  let anchor := phaseFlip (fixed first)
  let decode := fun (second : PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath
          (Function.update (Function.update (top second)
            owners.1 output.2.1) owners.2 output.2.2),
          ((fixed first, second), output.1)))
  have htop : Measurable top := (topSplit hpath).symm.measurable.comp
    (measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id))
  have hlines : Measurable (fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      Function.update (Function.update (top pair.1)
        owners.1 pair.2.2.1) owners.2 pair.2.2.2) := by fun_prop
  have hdecode : Measurable (fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
      decode pair.1 pair.2) :=
    (terminalRawChart schedule hpath presentations index one.symm).measurable.comp
      ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
        (((measurable_backwardZeroHistory (d := d) hpath).comp hlines).prodMk
          ((measurable_const.prodMk measurable_fst).prodMk
            (measurable_fst.comp measurable_snd))))
  have phaseMP : MeasurePreserving phaseFlip
      (volume : Measure (PhasePoint d)) (volume : Measure (PhasePoint d)) := by
    cases hkind : kind with
    | C =>
      have phase : MeasurePreserving (fun phase : PhasePoint d => (phase.1, -phase.2)) := by
        have mp := (MeasurePreserving.id (volume : Measure (Position d))).prod
          (Measure.measurePreserving_neg (volume : Measure (Velocity d)))
        exact mp.congr (by fun_prop) (Filter.Eventually.of_forall fun phase => rfl)
      simpa only [phaseFlip, hkind] using phase
    | O =>
      simp only [phaseFlip, hkind]
      exact MeasurePreserving.id (volume : Measure (PhasePoint d))
  have houtput : Measurable outputFlip := by
    cases hkind : kind with
    | C => simpa only [outputFlip, hkind] using (measurable_reverseOutput (d := d))
    | O =>
      simp only [outputFlip, hkind]
      exact measurable_id
  let T := fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    Q (decode pair.1 pair.2)
  have hT : Measurable T := hQ.comp hdecode
  let reflectedT := fun pair : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    T (phaseFlip pair.1, outputFlip pair.2)
  have hreflectedT : Measurable reflectedT :=
    hT.comp ((phaseMP.measurable.comp measurable_fst).prodMk
      (houtput.comp measurable_snd))
  let K : Kernel (PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d kind).comap
      (fun second => (epsilon, (anchor, second)))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel (definition73RegularContactKernel d kind) :=
    isSFiniteKernel_definition73RegularContactKernel d kind
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  let H := fun second : PhasePoint d => ∫⁻ output, reflectedT (second, output)
    ∂definition73RegularContactKernel d kind (epsilon, (anchor, second))
  have hH : Measurable H := by
    have h := hreflectedT.lintegral_kernel_prod_right' (κ := K)
    simpa only [H, K, Kernel.comap_apply] using h
  let backward : Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  have localEq (second : PhasePoint d) :
      (∫⁻ output, T (second, output) ∂backward (fixed first, second)) = H (phaseFlip second) := by
    cases hkind : kind with
    | C =>
      have htest : Measurable (fun output : ℝ × (PhasePoint d × PhasePoint d) =>
          T (second, output)) := hT.comp measurable_prodMk_left
      simp only [backward, hkind]
      rw [reverseContactKernel_apply, lintegral_map htest measurable_reverseOutput]
      simp only [H, reflectedT, anchor, phaseFlip, outputFlip, hkind, reversePair, neg_neg,
        Prod.mk.eta]
    | O =>
      simp only [backward, H, reflectedT, anchor, phaseFlip, outputFlip, hkind,
        Kernel.comap_apply]
  have source :
      (∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ second : PhasePoint d, H second := by
    calc
      _ = ∫⁻ second : PhasePoint d, ∫⁻ output, T (second, output)
          ∂backward (fixed first, second) :=
        ActualOneFixedTopSource.lintegral_retainedFixedTopKernel_eq_local
          schedule hpath presentations one top_shape fixed_shape epsilon fixed hQ
      _ = ∫⁻ second : PhasePoint d, H (phaseFlip second) := lintegral_congr localEq
      _ = _ := phaseMP.lintegral_comp hH
  have angular := lintegral_regularContact_fixedFirst_phase_sphere hd he kind anchor hreflectedT
  change (∫⁻ second : PhasePoint d, H second) = _ at angular
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
      (∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) = _
  rw [source, angular, ← mul_assoc,
    normalization schedule hpath presentations one top_shape fixed_shape he, one_mul]

end

end Boltzmann.Molecule.ActualOneFixedTopAngular
