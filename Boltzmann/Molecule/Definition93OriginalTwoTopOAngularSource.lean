module

public import Boltzmann.Molecule.Definition93OriginalTwoTopActualPairSource
public import Boltzmann.Molecule.Definition93OriginalTwoTopNormalization
public import Boltzmann.Molecule.Definition91FixedFirstPositionSurface
public import Boltzmann.Molecule.Definition73FixedTopContactSurface

/-!
# Original normalized two-top O source in unreflected angular coordinates



Locked arXiv:2408.07818v3, Proposition 9.3(1), printed pages 78--79.
The original fixed labels are F.top0 and G.top1, with F.bottom1=G.top0.
For F=O, its actual backward law is the regular O contact kernel. Its
ordered bottom and top pairs coincide, so the existing first-fixed sphere
formula applies directly, without reflecting any phase or signed clock.

The SAME full original raw test and terminal decoder retain the dependent
actual G backward law, for either kind of G. The native complementary phase
volume and unnormalized sphere are unchanged. The single surface-radius
factor cancels the proved original epsilon normalization. All integrals may
be infinite; no support, contact, profile-measurability, integrability or
source-law premise is added. This is not an analytic gain, a change of fixed
flags, a molecule-wide reversal or an unrestricted Delta identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopOAngularSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open CollisionJointReversal FixedTopContactSurface
open scoped ENNReal InnerProductSpace

noncomputable section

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

/-- The original retained-TOP O source has unreflected incoming angular
coordinates at every original fixed tuple. Both original F pairs equal
the displayed pair; the complete decoder and dependent G law are retained. -/
theorem lintegral_retainedFixedTopKernel_normalized_O_angular
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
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
              ((joint.2.1.2, fixed fixedG), backG.1)),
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
              ((angularJoint v₂ time omega).2.1.2, fixed fixedG))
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
  let boundary := fun joint : ContactJoint d => (joint.2.1.2, fixed fixedG)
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
    measurable_snd.fst.snd.prodMk measurable_const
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
  have expansion := OriginalTwoTopActualPairSource.lintegral_retainedFixedTopKernel_two_contact_pair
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

end

end Boltzmann.Molecule.OriginalTwoTopOAngularSource
