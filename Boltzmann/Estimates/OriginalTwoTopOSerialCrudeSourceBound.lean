module

public import Boltzmann.Molecule.Definition93OriginalTwoTopOAngularSource
public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialContactWitness
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Crude actual-source bound on the original serial two-top O orientation

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed page 83, with
(9.24), Definition 7.3(2b) and (7.4) (printed p. 64), and the complete
Proposition 9.3 context on printed pages 78--79.

The fixed labels are F.top0/G.top1 and the unique bond is the SERIAL
F.bottom0 = G.top0; F is an O-atom and G may have either kind. This is the
configuration excluded by marked regularity (a fixed end serial with a bond
at an O-atom). It is not excluded by Definition 9.4(3d), so its strong-close
gain is proved here directly.

The overlap (7.4) at F forces the bond phase to equal the fixed F.top0
phase: the actual O backward law returns the SAME ordered pair as incoming
pair. The existing serial pair-source expansion (valid for either kind of F)
feeds G the dependent boundary (incoming F first phase, G.top1), which is
therefore the pair of the two fixed phases; the actual G zero/unit-Dirac law
contributes at most one. The integrated F.top1 line is changed to
unreflected angular coordinates exactly as in the non-serial O orientation;
the surface-radius factor cancels the proved original epsilon normalization.

The F clock is the UNREFLECTED original clock and lies in one layer window
of native volume tau; the two original F top-speed bounds control the fixed
anchor and the integrated velocity, so the angular flux is at most 2R.
Finiteness of the native coefficient gives raw source L1 before the signed
bound. No time gap, small scale, regularity, source law, source L1 or
compatibility premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopOSerialCrudeSourceBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open CollisionJointReversal FixedTopContactSurface
open scoped ENNReal InnerProductSpace

noncomputable section

-- copy of the private `lintegral_regularO_pair_angular` of
-- `Definition93OriginalTwoTopOAngularSource`
private theorem lintegral_regularO_pair_angular
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (z₁ : PhasePoint d) {H : ContactJoint d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ phase : PhasePoint d, ∫⁻ output : ℝ × (PhasePoint d × PhasePoint d),
      H (output.1, (output.2, (z₁, phase)))
      ∂definition73RegularContactKernel d .O (epsilon, (z₁, phase))) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ v₂ : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          let partner : PhasePoint d :=
            (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
          ENNReal.ofReal (-min ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ 0) *
            H (time, ((z₁, partner), (z₁, partner)))
          ∂HardSphere.collisionSphereMeasure d := by
  let test : PhasePoint d × (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞ :=
    fun input => H (input.2.1, (input.2.2, (z₁, input.1)))
  have htest : Measurable test :=
    hH.comp (measurable_snd.fst.prodMk
      (measurable_snd.snd.prodMk (measurable_const.prodMk measurable_fst)))
  let localKernel : Kernel (PhasePoint d) (ℝ × (PhasePoint d × PhasePoint d)) :=
    (definition73RegularContactKernel d .O).comap
      (fun phase : PhasePoint d => (epsilon, (z₁, phase)))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
    isSFiniteKernel_definition73RegularContactKernel d .O
  letI : IsSFiniteKernel localKernel := by
    dsimp only [localKernel]
    infer_instance
  let localIntegral : PhasePoint d → ℝ≥0∞ := fun phase =>
    ∫⁻ output, test (phase, output)
      ∂definition73RegularContactKernel d .O (epsilon, (z₁, phase))
  have hlocalIntegral : Measurable localIntegral := by
    have measurableIntegral := htest.lintegral_kernel_prod_right' (κ := localKernel)
    simpa only [localKernel, Kernel.comap_apply, localIntegral] using measurableIntegral
  have phaseSplit : (∫⁻ phase : PhasePoint d, localIntegral phase) =
      ∫⁻ v₂ : Velocity d, ∫⁻ x₂ : Velocity d, localIntegral (x₂, v₂) := by
    change (∫⁻ phase, localIntegral phase
      ∂(volume : Measure (Velocity d)).prod (volume : Measure (Velocity d))) = _
    exact lintegral_prod_symm _ hlocalIntegral.aemeasurable
  let angular : Velocity d → ℝ → HardSphere.CollisionNormal d → ℝ≥0∞ :=
    fun v₂ time omega =>
      let partner : PhasePoint d :=
        (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      ENNReal.ofReal (-min ⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ 0) *
        H (time, ((z₁, partner), (z₁, partner)))
  have positionIntegral (v₂ : Velocity d) :
      (∫⁻ x₂ : Velocity d, localIntegral (x₂, v₂)) =
      ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          angular v₂ time omega ∂HardSphere.collisionSphereMeasure d := by
    have hpositionTest : Measurable
        (fun input : Velocity d × (ℝ × (PhasePoint d × PhasePoint d)) =>
          test ((input.1, v₂), input.2)) :=
      htest.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact FixedFirstPositionSurface.lintegral_regularContact_fixedFirst_position_sphere
      hd he .O z₁.1 z₁.2 v₂ hpositionTest
  change (∫⁻ phase : PhasePoint d, localIntegral phase) =
    ENNReal.ofReal (epsilon ^ (d - 1)) *
      ∫⁻ v₂ : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        angular v₂ time omega ∂HardSphere.collisionSphereMeasure d
  calc
    _ = ∫⁻ v₂ : Velocity d, ∫⁻ x₂ : Velocity d, localIntegral (x₂, v₂) := phaseSplit
    _ = ∫⁻ v₂ : Velocity d, ENNReal.ofReal (epsilon ^ (d - 1)) *
        ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
          angular v₂ time omega ∂HardSphere.collisionSphereMeasure d :=
      lintegral_congr positionIntegral
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The serial two-top O source in unreflected angular coordinates.** At
the literal serial F.bottom0/G.top0 bond with F an O-atom, the original
retained-top source is the O angular integral of the integrated F.top1
line; the dependent G boundary is the pair of the FIRST incoming F phase,
which the O law makes equal to the fixed F.top0 phase, and the fixed G.top1
phase. The complete decoder and the dependent G law are retained. -/
theorem lintegral_retainedFixedTopKernel_normalized_O_serial_angular
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon) (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    let decode := fun (joint : ContactJoint d) (backG : ℝ × (PhasePoint d × PhasePoint d)) =>
      let top := (topSplit hp).symm (fixed, fun _ => joint.2.2.2)
      let previous := Function.update (Function.update top lastOwners.1 joint.2.1.1)
        lastOwners.2 joint.2.1.2
      terminalRawChart schedule hp presentations last two.symm
        (definition73GrowingHistoryAppend 1
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hp
              (Function.update (Function.update previous firstOwners.1 backG.2.1)
                firstOwners.2 backG.2.2),
              ((joint.2.1.1, fixed fixedG), backG.1)),
            (joint.2.2, joint.1)))
    let angularJoint := fun (v₂ : Velocity d) (time : ℝ)
        (omega : HardSphere.CollisionNormal d) =>
      let partner : PhasePoint d :=
        ((fixed fixedF).1 + time • ((fixed fixedF).2 - v₂) -
          epsilon • (omega : Velocity d), v₂)
      (time, ((fixed fixedF, partner), (fixed fixedF, partner)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
      ∫⁻ v₂ : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ENNReal.ofReal (-min ⟪(fixed fixedF).2 - v₂, (omega : Velocity d)⟫_ℝ 0) *
          (∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q (decode (angularJoint v₂ time omega) backG)
            ∂backward (data.incidence.atomKind G)
              ((angularJoint v₂ time omega).2.1.1, fixed fixedG))
        ∂HardSphere.collisionSphereMeasure d := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  let top := fun joint : ContactJoint d =>
    (topSplit hp).symm (fixed, fun _ => joint.2.2.2)
  let previous := fun joint : ContactJoint d =>
    Function.update (Function.update (top joint) lastOwners.1 joint.2.1.1)
      lastOwners.2 joint.2.1.2
  let boundary := fun joint : ContactJoint d => (joint.2.1.1, fixed fixedG)
  let decode := fun (joint : ContactJoint d) (backG : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update (previous joint) firstOwners.1 backG.2.1)
              firstOwners.2 backG.2.2),
            (boundary joint, backG.1)),
          (joint.2.2, joint.1)))
  have complementMeasurable : Measurable
      (fun joint : ContactJoint d => fun _ : ComplementTopLine hp => joint.2.2.2) :=
    measurable_pi_lambda _ (fun _ => measurable_snd.snd.snd)
  have topMeasurable : Measurable top :=
    (topSplit hp).symm.measurable.comp (measurable_const.prodMk complementMeasurable)
  have previousMeasurable : Measurable previous :=
    measurable_update'.comp
      ((measurable_update'.comp (topMeasurable.prodMk measurable_snd.fst.fst)).prodMk
        measurable_snd.fst.snd)
  have boundaryMeasurable : Measurable boundary :=
    measurable_snd.fst.fst.prodMk measurable_const
  let bottom := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    Function.update (Function.update (previous input.1) firstOwners.1 input.2.2.1)
      firstOwners.2 input.2.2.2
  have bottomMeasurable : Measurable bottom :=
    measurable_update'.comp
      ((measurable_update'.comp
        ((previousMeasurable.comp measurable_fst).prodMk measurable_snd.snd.fst)).prodMk
        measurable_snd.snd.snd)
  let past := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    definition73GrowingHistoryAppend 0
      (backwardZeroHistory hp (bottom input), (boundary input.1, input.2.1))
  have pastMeasurable : Measurable past :=
    (measurable_definition73GrowingHistoryAppend 0).comp
      (((measurable_backwardZeroHistory hp).comp bottomMeasurable).prodMk
        ((boundaryMeasurable.comp measurable_fst).prodMk measurable_snd.fst))
  let full := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    definition73GrowingHistoryAppend 1 (past input, (input.1.2.2, input.1.1))
  have fullMeasurable : Measurable full :=
    (measurable_definition73GrowingHistoryAppend 1).comp
      (pastMeasurable.prodMk (measurable_fst.snd.snd.prodMk measurable_fst.fst))
  have decodedMeasurable :=
    (terminalRawChart schedule hp presentations last two.symm).measurable.comp fullMeasurable
  have testMeasurable : Measurable
      (fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
        Q (decode input.1 input.2)) := hQ.comp decodedMeasurable
  letI : IsSFiniteKernel (backward (data.incidence.atomKind G)) := by
    cases kind : data.incidence.atomKind G with
    | C => simpa only [backward, kind] using isSFiniteKernel_reverseContactKernel d epsilon
    | O =>
      letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
        isSFiniteKernel_definition73RegularContactKernel d .O
      simpa only [backward, kind] using
        (inferInstance : IsSFiniteKernel ((definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)))
  let conditional := (backward (data.incidence.atomKind G)).comap boundary boundaryMeasurable
  letI : IsSFiniteKernel conditional := by dsimp only [conditional]; infer_instance
  let H := fun joint : ContactJoint d =>
    ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d), Q (decode joint backG) ∂conditional joint
  have hH : Measurable H := testMeasurable.lintegral_kernel_prod_right' (κ := conditional)
  have expansion :=
    OriginalTwoTopSerialActualPairSource.lintegral_retainedFixedTopKernel_two_contact_pair
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty schedule epsilon fixed hQ
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ phase : PhasePoint d, ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
      H (backF.1, (backF.2, (fixed fixedF, phase)))
      ∂backward (data.incidence.atomKind F) (fixed fixedF, phase) ∂volume at expansion
  have sourceToH : (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ phase : PhasePoint d, ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
      H (backF.1, (backF.2, (fixed fixedF, phase)))
      ∂definition73RegularContactKernel d .O (epsilon, (fixed fixedF, phase)) ∂volume := by
    simpa only [hO, backward, Kernel.comap_apply] using expansion
  have angular := lintegral_regularO_pair_angular hd he (fixed fixedF) hH
  have normalization := OriginalTwoTopNormalization.associatedEpsilonFactor_eq_inv_pow
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    fixed_shape noEmpty epsilon
  have cancel : ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
      ENNReal.ofReal (epsilon ^ (d - 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg he.le _)),
      inv_mul_cancel₀ (pow_ne_zero _ he.ne'), ENNReal.ofReal_one]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ v₂ : Velocity d, ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      let partner : PhasePoint d :=
        ((fixed fixedF).1 + time • ((fixed fixedF).2 - v₂) -
          epsilon • (omega : Velocity d), v₂)
      ENNReal.ofReal (-min ⟪(fixed fixedF).2 - v₂, (omega : Velocity d)⟫_ℝ 0) *
        H (time, ((fixed fixedF, partner), (fixed fixedF, partner)))
      ∂HardSphere.collisionSphereMeasure d
  rw [normalization, sourceToH, angular, ← mul_assoc, cancel, one_mul]

private theorem lintegral_backward_pair_le
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (pair : PhasePoint d × PhasePoint d)
    (test : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞) (B : ℝ≥0∞)
    (bound : ∀ output, test output ≤ B) :
    (∫⁻ output, test output ∂(match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun input : PhasePoint d × PhasePoint d => (epsilon, input))
          (measurable_const.prodMk measurable_id)) pair) ≤ B := by
  cases kind with
  | C =>
    by_cases contact : ∃ time ∈ definition73IncomingTimes
        ((reversePair pair).1.1 - (reversePair pair).2.1)
        ((reversePair pair).1.2 - (reversePair pair).2.2),
        ‖(reversePair pair).1.1 - (reversePair pair).2.1 +
          time • ((reversePair pair).1.2 - (reversePair pair).2.2)‖ = epsilon
    · obtain ⟨time, strict, radius⟩ := contact
      rw [reverseContactKernel_apply,
        definition73RegularContactKernel_eq_dirac .C (reversePair pair) strict radius,
        Measure.map_dirac' measurable_reverseOutput, lintegral_dirac]
      exact bound _
    · rw [reverseContactKernel_apply,
        definition73RegularContactKernel_eq_zero .C epsilon (reversePair pair) contact,
        Measure.map_zero, lintegral_zero_measure]
      exact bot_le
  | O =>
    change (∫⁻ output, test output
      ∂definition73RegularContactKernel d .O (epsilon, pair)) ≤ B
    by_cases contact : ∃ time ∈ definition73IncomingTimes
        (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2),
        ‖pair.1.1 - pair.2.1 + time • (pair.1.2 - pair.2.2)‖ = epsilon
    · obtain ⟨time, strict, radius⟩ := contact
      rw [definition73RegularContactKernel_eq_dirac .O pair strict radius, lintegral_dirac]
      exact bound _
    · rw [definition73RegularContactKernel_eq_zero .O epsilon pair contact,
        lintegral_zero_measure]
      exact bot_le

private theorem lintegral_le_const_mul_of_support
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (event : Set X) (f : X → ℝ≥0∞) (c : ℝ≥0∞)
    (bound : ∀ x, f x ≤ c) (support : ∀ x, f x ≠ 0 → x ∈ event) :
    (∫⁻ x, f x ∂mu) ≤ c * mu event := by
  have contained : Function.support f ⊆ event := by
    intro x hx
    exact support x hx
  calc
    _ = ∫⁻ x in event, f x ∂mu :=
      (setLIntegral_eq_of_support_subset contained).symm
    _ ≤ ∫⁻ _x in event, c ∂mu := lintegral_mono bound
    _ = _ := setLIntegral_const event c

/-- **Crude bound, serial two-top O orientation.** The original layer and
two original top-speed cutoffs give a finite native coefficient at every
retained fixed tuple for the SAME signed test. Raw source integrability is
a conclusion, not a hypothesis. -/
theorem integrable_and_abs_normalizedIntegral_le_original_layer
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (fixed : FixedTopPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R) :
    let source := retainedFixedTopKernel schedule
      wellFormed.linePathWellFormed presentations epsilon fixed
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let K := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) R)) * ENNReal.ofReal (tau.1 : ℝ)
    Integrable Q source ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤ K ∧
      |factor * ∫ state, Q state ∂source| ≤ K.toReal := by
  let P := fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  have pbound (state) : P state ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (bound state)
  have pSupport (state) (nonzero : P state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R := by
    apply support state
    intro vanishes
    exact nonzero (by simp only [P, vanishes, abs_zero, ENNReal.ofReal_zero])
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  let top := fun joint : ContactJoint d =>
    (topSplit hp).symm (fixed, fun _ => joint.2.2.2)
  let previous := fun joint : ContactJoint d =>
    Function.update (Function.update (top joint) lastOwners.1 joint.2.1.1)
      lastOwners.2 joint.2.1.2
  let boundary := fun joint : ContactJoint d => (joint.2.1.1, fixed fixedG)
  let decode := fun (joint : ContactJoint d) (backG : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update (previous joint) firstOwners.1 backG.2.1)
              firstOwners.2 backG.2.2),
            (boundary joint, backG.1)),
          (joint.2.2, joint.1)))
  have complementMeasurable : Measurable
      (fun joint : ContactJoint d => fun _ : ComplementTopLine hp => joint.2.2.2) :=
    measurable_pi_lambda _ (fun _ => measurable_snd.snd.snd)
  have topMeasurable : Measurable top :=
    (topSplit hp).symm.measurable.comp (measurable_const.prodMk complementMeasurable)
  have previousMeasurable : Measurable previous :=
    measurable_update'.comp
      ((measurable_update'.comp (topMeasurable.prodMk measurable_snd.fst.fst)).prodMk
        measurable_snd.fst.snd)
  have boundaryMeasurable : Measurable boundary :=
    measurable_snd.fst.fst.prodMk measurable_const
  let bottom := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    Function.update (Function.update (previous input.1) firstOwners.1 input.2.2.1)
      firstOwners.2 input.2.2.2
  have bottomMeasurable : Measurable bottom :=
    measurable_update'.comp
      ((measurable_update'.comp
        ((previousMeasurable.comp measurable_fst).prodMk measurable_snd.snd.fst)).prodMk
        measurable_snd.snd.snd)
  let past := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    definition73GrowingHistoryAppend 0
      (backwardZeroHistory hp (bottom input), (boundary input.1, input.2.1))
  have pastMeasurable : Measurable past :=
    (measurable_definition73GrowingHistoryAppend 0).comp
      (((measurable_backwardZeroHistory hp).comp bottomMeasurable).prodMk
        ((boundaryMeasurable.comp measurable_fst).prodMk measurable_snd.fst))
  let full := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    definition73GrowingHistoryAppend 1 (past input, (input.1.2.2, input.1.1))
  have fullMeasurable : Measurable full :=
    (measurable_definition73GrowingHistoryAppend 1).comp
      (pastMeasurable.prodMk (measurable_fst.snd.snd.prodMk measurable_fst.fst))
  have decodedMeasurable :=
    (terminalRawChart schedule hp presentations last two.symm).measurable.comp fullMeasurable
  have testMeasurable : Measurable
      (fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
        P (decode input.1 input.2)) := hP.comp decodedMeasurable
  letI : IsSFiniteKernel (backward (data.incidence.atomKind G)) := by
    cases kind : data.incidence.atomKind G with
    | C => simpa only [backward, kind] using isSFiniteKernel_reverseContactKernel d epsilon
    | O =>
      letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
        isSFiniteKernel_definition73RegularContactKernel d .O
      simpa only [backward, kind] using
        (inferInstance : IsSFiniteKernel ((definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)))
  let conditional := (backward (data.incidence.atomKind G)).comap boundary boundaryMeasurable
  letI : IsSFiniteKernel conditional := by dsimp only [conditional]; infer_instance
  let H := fun joint : ContactJoint d =>
    ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d), P (decode joint backG) ∂conditional joint
  have hH : Measurable H := testMeasurable.lintegral_kernel_prod_right' (κ := conditional)
  have profile_bound (joint : ContactJoint d) : H joint ≤ (ENNReal.ofReal B) := by
    change (∫⁻ backG, P (decode joint backG)
      ∂backward (data.incidence.atomKind G) (boundary joint)) ≤ (ENNReal.ofReal B)
    exact lintegral_backward_pair_le (data.incidence.atomKind G) epsilon
      (boundary joint) (fun backG => P (decode joint backG)) (ENNReal.ofReal B)
      (fun backG => pbound _)
  let z₁ : PhasePoint d := fixed fixedF
  let second := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    (z₁.1 + s • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)
  let angularJoint := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    (s, ((z₁, second s w), (z₁, second s w)))
  let window := Set.Icc (definition75AtomLayerLowerTime data.layers tau F)
    (definition75AtomLayerUpperTime data.layers tau F)
  let event : Set (HardSphere.CollisionNormal d × Velocity d) :=
    Set.univ ×ˢ Metric.closedBall (0 : Velocity d) R
  have original_support (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d)
      (nonzero : H (angularJoint s w) ≠ 0) :
      s ∈ window ∧ ‖w.2‖ ≤ R ∧ ‖(fixed fixedF).2‖ ≤ R := by
    have witness :=
      OriginalTwoTopSerialContactWitness.exists_original_contact_witness_of_inner_integral_ne_zero
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
        secondBond fixed_shape noEmpty schedule epsilon fixed
        (second s w) (z₁, second s w) s P
    have innerNonzero :
        (∫⁻ backG, P (decode (angularJoint s w) backG)
          ∂backward (data.incidence.atomKind G) (boundary (angularJoint s w))) ≠ 0 := by
      simpa only [H, conditional, Kernel.comap_apply] using nonzero
    obtain ⟨time, _strict, _radius, reads⟩ := witness innerNonzero
    let sharedPair := (z₁, fixed fixedG)
    let backG : ℝ × (PhasePoint d × PhasePoint d) :=
      match (generalizing := false) data.incidence.atomKind G with
      | .C => (-time, reversePair
          (definition73SerialOutput .C epsilon (time, reversePair sharedPair)))
      | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair))
    let state := decode (angularJoint s w) backG
    change P state ≠ 0 ∧
      (presentations F).incomingPhasePair state.1 = (z₁, second s w) ∧
      (presentations F).outgoingPhasePair state.1 = (fixed fixedF, second s w) ∧
      state.2 F = s ∧
      (presentations G).incomingPhasePair state.1 = backG.2 ∧
      (presentations G).outgoingPhasePair state.1 = sharedPair ∧
      state.2 G = (match data.incidence.atomKind G with | .C => -time | .O => time) ∧
      ‖sharedPair.1.1 - sharedPair.2.1 +
        state.2 G • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon at reads
    obtain ⟨qNonzero, _incomingF, outgoingF, timeF, _incomingG, _outgoingG,
      _timeG, _contact⟩ := reads
    obtain ⟨domain, fixedSpeed, topSpeed⟩ := pSupport state qNonzero
    have topRead : state.1 ((presentations F).topEdgeAtSlot 1) = second s w :=
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2) outgoingF
    have originalTimes := (mem_definition73RealAssociatedTimeDomain_iff.mp domain).1 F
    have originalWindow : state.2 F ∈ window := ⟨originalTimes.1.le, originalTimes.2.le⟩
    have inWindow : s ∈ window := by
      simpa only [timeF] using originalWindow
    have inputSpeed : ‖w.2‖ ≤ R := by
      rw [topRead] at topSpeed
      exact topSpeed
    have firstRead : state.1 ((presentations F).topEdgeAtSlot 0) = fixed fixedF :=
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1) outgoingF
    rw [firstRead] at fixedSpeed
    exact ⟨inWindow, inputSpeed, fixedSpeed⟩
  let mu := (HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * R) * ENNReal.ofReal B
  let V : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R)
  have event_volume : mu event = V := Measure.prod_prod _ _
  let integrand := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    ENNReal.ofReal (-min ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ 0) * H (angularJoint s w)
  have secondMeasurable : Measurable
      (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) => second p.1 p.2) := by
    dsimp only [second]
    fun_prop
  have pairMeasurable : Measurable
      (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) => (z₁, second p.1 p.2)) :=
    measurable_const.prodMk secondMeasurable
  have angularMeasurable : Measurable
      (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) => angularJoint p.1 p.2) :=
    measurable_fst.prodMk (pairMeasurable.prodMk pairMeasurable)
  have integrandMeasurable : Measurable (Function.uncurry integrand) := by
    have fluxMeasurable : Measurable
        (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
          ENNReal.ofReal (-min ⟪z₁.2 - p.2.2, (p.2.1 : Velocity d)⟫_ℝ 0)) := by
      fun_prop
    exact fluxMeasurable.mul (hH.comp angularMeasurable)
  have sliceMeasurable (s : ℝ) : Measurable (integrand s) := by
    have sectionMeasurable : Measurable
        (fun w : HardSphere.CollisionNormal d × Velocity d => (s, w)) :=
      measurable_const.prodMk measurable_id
    have composed := integrandMeasurable.comp sectionMeasurable
    exact composed
  have pointwise (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) :
      integrand s w ≤ c := by
    by_cases zero : H (angularJoint s w) = 0
    · simp only [integrand, zero, mul_zero]
      exact bot_le
    · have speed : ‖w.2‖ ≤ R := (original_support s w zero).2.1
      have inner_bound : |⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ| ≤ ‖z₁.2 - w.2‖ := by
        simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
          abs_real_inner_le_norm (z₁.2 - w.2) (w.1 : Velocity d)
      have flux : -min ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ 0 ≤ ‖z₁.2‖ + R := by
        rw [← max_neg_neg, neg_zero]
        exact max_le
          (((neg_le_abs _).trans inner_bound).trans
            ((norm_sub_le _ _).trans (add_le_add le_rfl speed)))
          (add_nonneg (norm_nonneg _) hR)
      have fixedSpeed : ‖z₁.2‖ ≤ R := (original_support s w zero).2.2
      have fluxUniform : -min ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ 0 ≤ 2 * R :=
        flux.trans (by linarith)
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal fluxUniform)
        (profile_bound (angularJoint s w))
  have slice_bound (s : ℝ) :
      (∫⁻ w, integrand s w ∂mu) ≤ window.indicator (fun _ => c * V) s := by
    by_cases good : s ∈ window
    · rw [Set.indicator_of_mem good]
      have supported (w : HardSphere.CollisionNormal d × Velocity d)
          (nonzero : integrand s w ≠ 0) : w ∈ event := by
        have profileNonzero : H (angularJoint s w) ≠ 0 := by
          intro zero
          exact nonzero (by simp only [integrand, zero, mul_zero])
        have speed := (original_support s w profileNonzero).2.1
        exact ⟨Set.mem_univ _, by
          simpa only [Metric.mem_closedBall, dist_zero_right] using speed⟩
      have majorant := lintegral_le_const_mul_of_support mu event (integrand s) c
        (pointwise s) supported
      simpa only [event_volume] using majorant
    · have vanishes (w : HardSphere.CollisionNormal d × Velocity d) :
          H (angularJoint s w) = 0 := by
        by_contra nonzero
        exact good (original_support s w nonzero).1
      simp only [integrand, vanishes, mul_zero, lintegral_zero]
      exact bot_le
  have reorderedMeasurable : Measurable
      (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
        integrand p.1.2 (p.2, p.1.1)) := by
    have permutationMeasurable : Measurable
        (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
          (p.1.2, (p.2, p.1.1))) :=
      (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))
    have composed := integrandMeasurable.comp permutationMeasurable
    exact composed
  have timeVelocityMeasurable : Measurable
      (fun p : Velocity d × ℝ => ∫⁻ omega : HardSphere.CollisionNormal d,
        integrand p.2 (omega, p.1) ∂HardSphere.collisionSphereMeasure d) :=
    reorderedMeasurable.lintegral_prod_right'
  have windowMeasurable : MeasurableSet window := measurableSet_Icc
  have windowVolume : volume window = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    dsimp only [definition75AtomLayerLowerTime, definition75AtomLayerUpperTime]
    ring
  have angularSource := lintegral_retainedFixedTopKernel_normalized_O_serial_angular
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
    secondBond fixed_shape noEmpty schedule hO hd he fixed hP
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, P state ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      integrand s (omega, v₂) ∂HardSphere.collisionSphereMeasure d at angularSource
  have lowerBound :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, P state ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) ≤
      (c * V) * ENNReal.ofReal (tau.1 : ℝ) := by
    rw [angularSource]
    calc
      _ = ∫⁻ s : ℝ, ∫⁻ v₂ : Velocity d, ∫⁻ omega : HardSphere.CollisionNormal d,
          integrand s (omega, v₂) ∂HardSphere.collisionSphereMeasure d :=
        lintegral_lintegral_swap timeVelocityMeasurable.aemeasurable
      _ = ∫⁻ s : ℝ, ∫⁻ w, integrand s w ∂mu := by
        apply lintegral_congr
        intro s
        exact (lintegral_prod_symm (integrand s) (sliceMeasurable s).aemeasurable).symm
      _ ≤ ∫⁻ s : ℝ, window.indicator (fun _ => c * V) s := lintegral_mono slice_bound
      _ = (c * V) * volume window := lintegral_indicator_const windowMeasurable (c * V)
      _ = _ := by rw [windowVolume]
  let source := retainedFixedTopKernel schedule hp presentations epsilon fixed
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let K := (c * V) * ENNReal.ofReal (tau.1 : ℝ)
  have finiteBound : K ≠ ∞ := by
    have sphereFinite : HardSphere.collisionSphereMeasure d Set.univ ≠ ∞ :=
      measure_ne_top _ _
    have ballFinite : volume (Metric.closedBall (0 : Velocity d) R) ≠ ∞ :=
      measure_closedBall_lt_top.ne
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top sphereFinite ballFinite)) ENNReal.ofReal_ne_top
  have positiveFactor : 0 < factor := zpow_pos he _
  have normalizedFinite := lt_of_le_of_lt lowerBound (lt_top_iff_ne_top.mpr finiteBound)
  have rawFinite : (∫⁻ state, ENNReal.ofReal |Q state| ∂source) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalizedFinite.ne
      (ENNReal.ofReal_ne_zero_iff.mpr positiveFactor)
  have integrable : Integrable Q source := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using rawFinite
  refine ⟨integrable, lowerBound, ?_⟩
  change |factor * ∫ state, Q state ∂source| ≤ K.toReal
  calc
    _ ≤ (ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source)).toReal := by
      rw [abs_mul, abs_of_pos positiveFactor, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal positiveFactor.le]
      apply mul_le_mul_of_nonneg_left _ positiveFactor.le
      simpa only [Real.norm_eq_abs] using (norm_integral_le_lintegral_norm (μ := source) Q)
    _ ≤ K.toReal := ENNReal.toReal_mono finiteBound lowerBound

end

end Boltzmann.Molecule.OriginalTwoTopOSerialCrudeSourceBound
