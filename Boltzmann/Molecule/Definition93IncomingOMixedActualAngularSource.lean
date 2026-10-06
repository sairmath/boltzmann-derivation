module

public import Boltzmann.Molecule.Definition93IncomingOMixedActualCSurface
public import Boltzmann.Molecule.Definition93IncomingOMixedNormalization
public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedDecoder
public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedSurfaceIntegral

/-!
# Original incoming mixed normalized density in reflected angular coordinates



Locked arXiv:2408.07818v3, Definition 7.3, equations (7.4)--(7.6),
printed pages 64--65, and Proposition 9.3(1), complete printed pages 78--79.

Compose the native original mixed density with the actual first-top C
surface, the exact local reflected parameter substitution and the proved
original incidence normalization. The ORIGINAL fixed labels remain
F.top0/G.bottom1. Both F bond slots and the actual dependent G=O kernel
are retained, with the SAME complete raw test and terminal decoder.

Only local integration variables are reflected. The displayed original
F clock is -s, while the actual G clock remains its drawn signed clock.
No negated original domain or molecule-wide reversal is asserted. The
single epsilon^(d-1) surface factor cancels exactly the original inverse
factor, including when the lower integrals are infinite. No source,
profile measurability, contact, alignment, integrability or AE premise
is added. This is a normalized formula for the proved native density,
not an analytic gain, every-physical-fiber law or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedActualAngularSource

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor RegularJointBackwardAssembly
open TerminalFixedTopRawSurface CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual original normalization cancels one surface radius factor.
The full original test and dependent O contact law remain unchanged. -/
theorem lintegral_backward_density_normalized_reflected_angular
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    let fixedPair := fixedChart fixed
    let backwardG := (definition73RegularContactKernel d .O).comap
      (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
      (measurable_const.prodMk measurable_id)
    let decode := fun (joint : ContactJoint d) (backG : ℝ × (PhasePoint d × PhasePoint d)) =>
      let top := topChart.symm (fixedPair.1, (joint.2.2.2, fixedPair.2))
      let previous := Function.update (Function.update top lastOwners.1 joint.2.1.1)
        lastOwners.2 joint.2.1.2
      terminalRawChart schedule hp presentations last two.symm
        (definition73GrowingHistoryAppend 1
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hp
              (Function.update (Function.update previous firstOwners.1 backG.2.1)
                firstOwners.2 backG.2.2),
              ((definition73PhasePairAtSlot joint.2.1 slot, fixedPair.2), backG.1)),
            (joint.2.2, joint.1)))
    let angularJoint := fun (v₂ : Velocity d) (s : ℝ)
        (omega : HardSphere.CollisionNormal d) =>
      let reflected : PhasePoint d := (fixedPair.1.1, -fixedPair.1.2)
      let partner : PhasePoint d :=
        (reflected.1 + s • (reflected.2 - v₂) - epsilon • (omega : Velocity d), v₂)
      (-s, (reversePair (definition73SerialOutput .C epsilon (s, (reflected, partner))),
        (fixedPair.1, (partner.1, -partner.2))))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          (topChart.symm (fixedPair.1, (free, fixedPair.2)))
        ∂(volume : Measure (PhasePoint d))) =
      ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
        ENNReal.ofReal (-min ⟪-fixedPair.1.2 - v₂, (omega : Velocity d)⟫_ℝ 0) *
          (∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q (decode (angularJoint v₂ s omega) backG)
            ∂backwardG
              (definition73PhasePairAtSlot (angularJoint v₂ s omega).2.1 slot, fixedPair.2))
        ∂HardSphere.collisionSphereMeasure d := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let fixedPair := fixedChart fixed
  let backwardG := (definition73RegularContactKernel d .O).comap
    (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
    (measurable_const.prodMk measurable_id)
  let top := fun joint : ContactJoint d =>
    topChart.symm (fixedPair.1, (joint.2.2.2, fixedPair.2))
  let previous := fun joint : ContactJoint d =>
    Function.update (Function.update (top joint) lastOwners.1 joint.2.1.1)
      lastOwners.2 joint.2.1.2
  let boundary := fun joint : ContactJoint d =>
    (definition73PhasePairAtSlot joint.2.1 slot, fixedPair.2)
  let decode := fun (joint : ContactJoint d) (backG : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update (previous joint) firstOwners.1 backG.2.1)
              firstOwners.2 backG.2.2),
            (boundary joint, backG.1)),
          (joint.2.2, joint.1)))
  have topCoordinatesMeasurable : Measurable (fun joint : ContactJoint d =>
      (fixedPair.1, (joint.2.2.2, fixedPair.2))) :=
    measurable_const.prodMk (measurable_snd.snd.snd.prodMk measurable_const)
  have topMeasurable := topChart.symm.measurable.comp topCoordinatesMeasurable
  change Measurable top at topMeasurable
  have previousMeasurable : Measurable previous :=
    measurable_update'.comp
      ((measurable_update'.comp (topMeasurable.prodMk measurable_snd.fst.fst)).prodMk
        measurable_snd.fst.snd)
  have boundaryMeasurable : Measurable boundary := by
    unfold boundary definition73PhasePairAtSlot
    split_ifs
    · exact measurable_snd.fst.fst.prodMk measurable_const
    · exact measurable_snd.fst.snd.prodMk measurable_const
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
  have testMeasurable := hQ.comp decodedMeasurable
  change Measurable (fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    Q (decode input.1 input.2)) at testMeasurable
  letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
    isSFiniteKernel_definition73RegularContactKernel d .O
  letI : IsSFiniteKernel backwardG := by dsimp only [backwardG]; infer_instance
  let conditional := backwardG.comap boundary boundaryMeasurable
  letI : IsSFiniteKernel conditional := by dsimp only [conditional]; infer_instance
  let H := fun joint : ContactJoint d =>
    ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d), Q (decode joint backG) ∂conditional joint
  have hH : Measurable H := testMeasurable.lintegral_kernel_prod_right' (κ := conditional)
  let angularJoint := fun (v₂ : Velocity d) (s : ℝ)
      (omega : HardSphere.CollisionNormal d) =>
    let reflected : PhasePoint d := (fixedPair.1.1, -fixedPair.1.2)
    let partner : PhasePoint d :=
      (reflected.1 + s • (reflected.2 - v₂) - epsilon • (omega : Velocity d), v₂)
    (-s, (reversePair (definition73SerialOutput .C epsilon (s, (reflected, partner))),
      (fixedPair.1, (partner.1, -partner.2))))
  have source := IncomingOMixedActualCSurface.lintegral_backward_density_eq_two_contact_surface
    data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond firstBond
    secondBond fixed_shape noEmpty schedule hC hO hd he fixed hQ
  change (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
      ∂backwardRegularStateKernel schedule hp presentations epsilon
        (topChart.symm (fixedPair.1, (free, fixedPair.2)))
      ∂(volume : Measure (PhasePoint d))) =
    ∫⁻ parameters : SurfaceParameters d,
      H (slotSurfaceDecoder epsilon 0 fixedPair.1 parameters)
      ∂surfaceParameterMeasure epsilon fixedPair.1 at source
  have angular := OriginalTwoTopReflectedSurfaceIntegral.lintegral_surfaceParameterMeasure_eq_reflected
    he fixedPair.1 (hH.comp (measurable_slotSurfaceDecoder epsilon 0 fixedPair.1))
  simp only [Function.comp_def] at angular
  have normalization := IncomingOMixedNormalization.associatedEpsilonFactor_eq_inv_pow
    d data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    fixed_shape noEmpty epsilon
  have cancel : ENNReal.ofReal ((epsilon ^ (d - 1))⁻¹) *
      ENNReal.ofReal (epsilon ^ (d - 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg he.le _)),
      inv_mul_cancel₀ (pow_ne_zero _ he.ne'), ENNReal.ofReal_one]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          (topChart.symm (fixedPair.1, (free, fixedPair.2)))
        ∂(volume : Measure (PhasePoint d))) =
    ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      ENNReal.ofReal (-min ⟪-fixedPair.1.2 - v₂, (omega : Velocity d)⟫_ℝ 0) *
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

end Boltzmann.Molecule.IncomingOMixedActualAngularSource
