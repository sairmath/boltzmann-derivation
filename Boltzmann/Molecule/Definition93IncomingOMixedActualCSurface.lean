module

public import Boltzmann.Molecule.Definition93IncomingOMixedActualPairReadback
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume
public import Boltzmann.Molecule.Definition93TwoAtomBackwardPairExpansion
public import Boltzmann.Molecule.Definition73FixedTopSlotSurface

/-!
# The original incoming mixed density through the first-top C surface



Locked arXiv:2408.07818v3, Definition 7.3, equations (7.4)--(7.6),
printed pages 64--65, and Proposition 9.3(1), complete printed pages 78--79.

The ORIGINAL fixed labels remain F.top0 and G.bottom1, with F=C and G=O.
At each original native fixed tuple, the proved density integrates one
free original top phase and the existing full backward raw-state kernel.
Its two actual pair inputs are read from the native top chart and literal
F owner updates. The free phase and reverse F contact are then replaced
by the genuine first-fixed-top C surface, without changing either clock.

The actual G O kernel still sees the selected F bottom slot and the
supplied second boundary phase. Both bond slots are retained, as are
the SAME arbitrary original test and the complete terminal decoder.
Joint measurability is derived from the actual charts, updates, appends
and s-finite kernel. No source law, profile measurability, contact,
alignment, L1 or AE premise is supplied. This is a formula for the proved
native density, not an every-physical-fiber identity, fixed-flag retagging,
normalization, angular gain or unrestricted Delta claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedActualCSurface

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume IncomingOMixedActualPairReadback
open OrientedTwoAtomSchedule TwoAtomBackwardPairExpansion
open BackwardPrefixBase BackwardPrefixSuccessor RegularJointBackwardAssembly
open TerminalFixedTopRawSurface CollisionJointReversal FixedTopContactSurface FixedTopSlotSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The SAME original native backward density equals its actual first-top
C surface integral with the dependent original G=O contact law. -/
theorem lintegral_backward_density_eq_two_contact_surface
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
    (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
      ∂backwardRegularStateKernel schedule hp presentations epsilon
        (topChart.symm (fixedPair.1, (free, fixedPair.2)))
      ∂(volume : Measure (PhasePoint d))) =
      ∫⁻ parameters : SurfaceParameters d,
        let joint := slotSurfaceDecoder epsilon 0 fixedPair.1 parameters
        ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d), Q (decode joint backG)
          ∂backwardG (definition73PhasePairAtSlot joint.2.1 slot, fixedPair.2)
        ∂surfaceParameterMeasure epsilon fixedPair.1 := by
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
  have sourceToH :
      (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          (topChart.symm (fixedPair.1, (free, fixedPair.2)))
        ∂(volume : Measure (PhasePoint d))) =
      ∫⁻ free : PhasePoint d, ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
        H (backF.1, (backF.2, (fixedPair.1, free)))
        ∂reverseContactKernel d epsilon (fixedPair.1, free) ∂volume := by
    apply lintegral_congr
    intro free
    let initial := topChart.symm (fixedPair.1, (free, fixedPair.2))
    have readers := schedule_and_actual_pair_readbacks data wellFormed F G different
      exhaustive presentations slot bond bondForm uniqueBond firstBond secondBond noEmpty
      schedule (fixedPair.1, (free, fixedPair.2))
    have firstAtom : schedule.atomAt first = G := readers.1
    have lastAtom : schedule.atomAt last = F := readers.2.1
    have lastRead : actualTopOutputPair schedule presentations last initial =
        (fixedPair.1, free) := readers.2.2.1
    have firstRead (bottomF : PhasePoint d × PhasePoint d) :
        actualTopOutputPair schedule presentations first
          (Function.update (Function.update initial lastOwners.1 bottomF.1)
            lastOwners.2 bottomF.2) =
          (definition73PhasePairAtSlot bottomF slot, fixedPair.2) := readers.2.2.2 bottomF
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    have expansion := lintegral_backwardRegularStateKernel_two_pair
      schedule hp presentations two epsilon initial hQ
    change (∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon initial) =
      ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
        let prior := Function.update (Function.update initial lastOwners.1 backF.2.1)
          lastOwners.2 backF.2.2
        ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
          Q (terminalRawChart schedule hp presentations last two.symm
            (definition73GrowingHistoryAppend 1
              (definition73GrowingHistoryAppend 0
                (backwardZeroHistory hp
                  (Function.update (Function.update prior firstOwners.1 backG.2.1)
                    firstOwners.2 backG.2.2),
                  (actualTopOutputPair schedule presentations first prior, backG.1)),
                (actualTopOutputPair schedule presentations last initial, backF.1))))
          ∂backward (data.incidence.atomKind (schedule.atomAt first))
            (actualTopOutputPair schedule presentations first prior)
        ∂backward (data.incidence.atomKind (schedule.atomAt last))
          (actualTopOutputPair schedule presentations last initial) at expansion
    simp only [lastAtom, firstAtom, lastRead, hC, hO, backward] at expansion
    refine expansion.trans ?_
    apply lintegral_congr
    intro backF
    simp only [H, conditional, Kernel.comap_apply, decode, boundary, previous, top,
      firstRead backF.2]
    rfl
  have surface := lintegral_reverseContact_atSlot_surface hd he 0 fixedPair.1 hH
  change (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
      ∂backwardRegularStateKernel schedule hp presentations epsilon
        (topChart.symm (fixedPair.1, (free, fixedPair.2)))
      ∂(volume : Measure (PhasePoint d))) =
    ∫⁻ parameters : SurfaceParameters d,
      H (slotSurfaceDecoder epsilon 0 fixedPair.1 parameters)
      ∂surfaceParameterMeasure epsilon fixedPair.1
  exact sourceToH.trans (by simpa only [topAtSlot, ite_true] using surface)

end

end Boltzmann.Molecule.IncomingOMixedActualCSurface
