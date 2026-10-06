module

public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialActualCSurface
public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedDecoder
public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedSurfaceIntegral
public import Boltzmann.Molecule.Definition93OriginalTwoTopNormalization

/-!
# Original serial-bond normalized source in local reflected angular coordinates

Locked arXiv:2408.07818v3, Proposition9.3(1),
printed78--79, the same-original-test source step toward (9.26).

Compose the actual original F.top0/G.top1 source with its genuine first-C
surface, the exact local reflected parameter substitution, and the proved
original incidence normalization. Only the local integration variables
are reflected; original fixed labels, complete Q, raw decoder and the
dependent G backward kernel are retained. Its first phase is the FIRST
F bottom phase, on the literal serial bond F.bottom0=G.top0. G may be
either C or O; the local reflected decoder keeps both ordered outputs.

The single epsilon^(d-1) surface factor cancels the actual original inverse
factor. The signed clock and both original pairs are explicit in the joint
passed to the terminal decoder. All integrals may be infinite. No source,
alignment, measurable-profile, integrability or global reversal premise is
added. This is not an analytic gain or unrestricted Delta identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialActualAngularSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual original normalization cancels exactly one surface radius
factor. The SAME full raw test and actual dependent G kernel remain in the
angular integrand, at every original fixed tuple. -/
theorem lintegral_retainedFixedTopKernel_normalized_reflected_angular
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
    (hC : data.incidence.atomKind F = .C) (hd : 0 < d)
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
    let angularJoint := fun (v₂ : Velocity d) (s : ℝ)
        (omega : HardSphere.CollisionNormal d) =>
      let reflected : PhasePoint d := ((fixed fixedF).1, -(fixed fixedF).2)
      let partner : PhasePoint d :=
        (reflected.1 + s • (reflected.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      (-s, (reversePair (definition73SerialOutput .C epsilon (s, (reflected, partner))),
        (fixed fixedF, (partner.1, -partner.2))))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, Q state
        ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
      ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ENNReal.ofReal (-min ⟪-(fixed fixedF).2 - v₂, (omega : Velocity d)⟫_ℝ 0) *
          (∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q (decode (angularJoint v₂ s omega) backG)
            ∂backward (data.incidence.atomKind G)
              ((angularJoint v₂ s omega).2.1.1, fixed fixedG))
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
  let angularJoint := fun (v₂ : Velocity d) (s : ℝ)
      (omega : HardSphere.CollisionNormal d) =>
    let reflected : PhasePoint d := ((fixed fixedF).1, -(fixed fixedF).2)
    let partner : PhasePoint d :=
      (reflected.1 + s • (reflected.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    (-s, (reversePair (definition73SerialOutput .C epsilon (s, (reflected, partner))),
      (fixed fixedF, (partner.1, -partner.2))))
  have source := OriginalTwoTopSerialActualCSurface.lintegral_retainedFixedTopKernel_two_contact_surface
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
    secondBond fixed_shape noEmpty schedule hC hd he fixed hQ
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ parameters : SurfaceParameters d,
      H (slotSurfaceDecoder epsilon 0 (fixed fixedF) parameters)
      ∂surfaceParameterMeasure epsilon (fixed fixedF) at source
  have angular := OriginalTwoTopReflectedSurfaceIntegral.lintegral_surfaceParameterMeasure_eq_reflected
    he (fixed fixedF) (hH.comp (measurable_slotSurfaceDecoder epsilon 0 (fixed fixedF)))
  simp only [Function.comp_def] at angular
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
    ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      ENNReal.ofReal (-min ⟪-(fixed fixedF).2 - v₂, (omega : Velocity d)⟫_ℝ 0) *
        H (angularJoint v₂ s omega) ∂HardSphere.collisionSphereMeasure d
  rw [normalization, source, angular, ← mul_assoc, cancel, one_mul]
  apply lintegral_congr
  intro v₂
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro omega
  rw [OriginalTwoTopReflectedDecoder.slotSurfaceDecoder_first_reflected]

end

end Boltzmann.Molecule.OriginalTwoTopSerialActualAngularSource
