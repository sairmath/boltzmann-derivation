module

public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialActualPairSource
public import Boltzmann.Molecule.Definition73FixedTopSlotSurface

/-!
# Actual serial-bond two-top source through the first-top C surface

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the same-original-test source step toward (9.26).

For the original fixed F.top0/G.top1 orientation and G.top0=F.bottom0,
the actual complementary phase and reverse F=C kernel are replaced by
the existing independent first-top contact surface. Its ordered bottom
pair, ordered top pair and signed clock feed the SAME full terminal raw
decoder. The actual G backward kernel remains dependent on that decoded
F.bottom0 and the supplied original G.top1, for either kind of G.

Joint measurability of the inner test is proved from literal measurable
top assembly, line updates, history appends and the terminal chart, then
the actual s-finite G kernel. No source, profile-measurability, contact,
alignment, integrability or AE premise is supplied. The existing surface
law requires positive dimension and radius; no additional positivity is
used. No normalization, analytic gain or molecule-wide reversal is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialActualCSurface

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open OriginalTwoTopSerialActualPairSource
open scoped ENNReal

noncomputable section

/-- The SAME complete original test is integrated over the genuine
first-fixed-top C surface and the dependent actual G backward fiber.
Every original fixed tuple is retained, without normalizing either law. -/
theorem lintegral_retainedFixedTopKernel_two_contact_surface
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
    (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
      ∫⁻ parameters : SurfaceParameters d,
        let joint := slotSurfaceDecoder epsilon 0 (fixed fixedF) parameters
        ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d), Q (decode joint backG)
          ∂backward (data.incidence.atomKind G) (joint.2.1.1, fixed fixedG)
        ∂surfaceParameterMeasure epsilon (fixed fixedF) := by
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
  have expansion := lintegral_retainedFixedTopKernel_two_contact_pair data wellFormed F G
    different exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
    noEmpty schedule epsilon fixed hQ
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ phase : PhasePoint d, ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
      H (backF.1, (backF.2, (fixed fixedF, phase)))
      ∂backward (data.incidence.atomKind F) (fixed fixedF, phase) ∂volume at expansion
  have sourceToH : (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ phase : PhasePoint d, ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
      H (backF.1, (backF.2, (fixed fixedF, phase)))
      ∂reverseContactKernel d epsilon (fixed fixedF, phase) ∂volume := by
    simpa only [hC, backward] using expansion
  have surface := lintegral_reverseContact_atSlot_surface hd he 0 (fixed fixedF) hH
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ parameters : SurfaceParameters d,
      H (slotSurfaceDecoder epsilon 0 (fixed fixedF) parameters)
      ∂surfaceParameterMeasure epsilon (fixed fixedF)
  exact sourceToH.trans (by simpa only [topAtSlot, ite_true] using surface)

end

end Boltzmann.Molecule.OriginalTwoTopSerialActualCSurface
