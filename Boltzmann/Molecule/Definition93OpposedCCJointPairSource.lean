module

public import Boltzmann.Molecule.Definition93IncomingOMixedRawReadback
public import Boltzmann.Molecule.Definition93TwoAtomBackwardPairExpansion
public import Boltzmann.Molecule.Definition73FixedTopContactSurface

/-!
# The original serial opposed C/C joint source in two backward pairs



Locked arXiv:2408.07818v3, Definition 7.3, printed pages 64--65,
and Proposition 9.3(2), Case 1, printed pages 79--80, (9.30)--(9.34).
The literal unique bond is F.bottom0 = G.top0. Native original top
volume is the ordered triple F.top0, F.top1, G.top1. The actual backward
source first draws F's previous pair and then draws G's previous pair
at the dependent input (F.bottom0, G.top1). The complete terminal chart
retains the SAME original raw-state test, every edge and both signed
clocks. The actual schedule and both pair inputs are derived.

The named measurable decoder is defined for arbitrary proposed contact
joints; the source identity itself supplies their actual shared input.
No alignment, source law, contact support, measurable-profile or L1
premise is added. Original fixed flags are not altered or used: this is
an unconditioned original-joint identity, not an every-fixed mixed fiber
law. Neither a surface substitution nor a physical Delta limit is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OpposedCCJointPairSource

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedActualPairReadback
open OrientedTwoAtomSchedule TwoAtomBackwardPairExpansion
open BackwardPrefixBase BackwardPrefixSuccessor
open RegularJointBackwardAssembly TerminalFixedTopRawSurface CollisionJointReversal
open FixedTopContactSurface
open scoped ENNReal ProbabilityTheory

noncomputable section

section Decoder

variable {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization)

/-- The literal existing terminal history, seeded by the three original
top phases and updated by the two proposed bottom pairs. Both complete
top pairs and the two unchanged signed clocks are stored in the history. -/
def terminalPairDecoder (joints : ContactJoint d × ContactJoint d) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let top := (originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d).symm
      (joints.1.2.2.1, (joints.1.2.2.2, joints.2.2.2.2))
  let previous := Function.update (Function.update top lastOwners.1 joints.1.2.1.1)
    lastOwners.2 joints.1.2.1.2
  terminalRawChart schedule hp presentations last two.symm
    (definition73GrowingHistoryAppend 1
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hp
          (Function.update (Function.update previous firstOwners.1 joints.2.2.1.1)
            firstOwners.2 joints.2.2.1.2),
          (joints.2.2.2, joints.2.1)),
        (joints.1.2.2, joints.1.1)))

/-- Joint measurability follows from the actual top chart, explicit owner
updates, zero-history constructor and the two terminal-history appends. -/
theorem measurable_terminalPairDecoder :
    Measurable (terminalPairDecoder (d := d) data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty schedule) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let top := fun joints : ContactJoint d × ContactJoint d =>
    topChart.symm (joints.1.2.2.1, (joints.1.2.2.2, joints.2.2.2.2))
  have inputMeasurable : Measurable (fun joints : ContactJoint d × ContactJoint d =>
      (joints.1.2.2.1, (joints.1.2.2.2, joints.2.2.2.2))) := by fun_prop
  have topMeasurable : Measurable top := topChart.symm.measurable.comp inputMeasurable
  let previous := fun joints : ContactJoint d × ContactJoint d =>
    Function.update (Function.update (top joints) lastOwners.1 joints.1.2.1.1)
      lastOwners.2 joints.1.2.1.2
  have previousMeasurable : Measurable previous :=
    measurable_update'.comp
      ((measurable_update'.comp
        (topMeasurable.prodMk measurable_fst.snd.fst.fst)).prodMk
          measurable_fst.snd.fst.snd)
  let bottom := fun joints : ContactJoint d × ContactJoint d =>
    Function.update (Function.update (previous joints) firstOwners.1 joints.2.2.1.1)
      firstOwners.2 joints.2.2.1.2
  have bottomMeasurable : Measurable bottom :=
    measurable_update'.comp
      ((measurable_update'.comp
        (previousMeasurable.prodMk measurable_snd.snd.fst.fst)).prodMk
          measurable_snd.snd.fst.snd)
  let past := fun joints : ContactJoint d × ContactJoint d =>
    definition73GrowingHistoryAppend 0
      (backwardZeroHistory hp (bottom joints), (joints.2.2.2, joints.2.1))
  have pastMeasurable : Measurable past :=
    (measurable_definition73GrowingHistoryAppend 0).comp
      (((measurable_backwardZeroHistory hp).comp bottomMeasurable).prodMk
        (measurable_snd.snd.snd.prodMk measurable_snd.fst))
  let full := fun joints : ContactJoint d × ContactJoint d =>
    definition73GrowingHistoryAppend 1 (past joints, (joints.1.2.2, joints.1.1))
  have fullMeasurable : Measurable full :=
    (measurable_definition73GrowingHistoryAppend 1).comp
      (pastMeasurable.prodMk (measurable_fst.snd.snd.prodMk measurable_fst.fst))
  have decodedMeasurable :=
    (terminalRawChart schedule hp presentations last two.symm).measurable.comp fullMeasurable
  exact decodedMeasurable

end Decoder

/-- The SAME arbitrary measurable whole-state test under the original
scheduled joint source is integrated over native top triple volume and
the two actual dependent reverse C kernels, with scalar one. -/
theorem lintegral_joint_eq_three_top_two_reverse
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {T : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    (∫⁻ state, T state
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            T (terminalPairDecoder data wellFormed F G different exhaustive presentations
              bond bondForm uniqueBond secondBond noEmpty schedule
              ((backF.1, (backF.2, (phases.1, phases.2.1))),
                (backG.1, (backG.2, (backF.2.1, phases.2.2)))))
            ∂reverseContactKernel d epsilon (backF.2.1, phases.2.2)
          ∂reverseContactKernel d epsilon (phases.1, phases.2.1)
        ∂((volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  have preserving := measurePreserving_originalTopTripleChart data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d
  calc
    _ = ∫⁻ top : Definition73LinePhaseConfiguration d data.incidence,
        ∫⁻ state, T state
          ∂backwardRegularStateKernel schedule hp presentations epsilon top ∂volume := by
      rw [regularJointMeasure_eq_backwardRegularStateKernel_comp
        schedule hp presentations hd he]
      exact Measure.lintegral_bind
        (backwardRegularStateKernel schedule hp presentations epsilon).aemeasurable
        hT.aemeasurable
    _ = ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
        ∫⁻ state, T state
          ∂backwardRegularStateKernel schedule hp presentations epsilon (topChart.symm phases)
        ∂((volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) :=
      MeasurePreserving.lintegral_map_equiv
        (fun top => ∫⁻ state, T state
          ∂backwardRegularStateKernel schedule hp presentations epsilon top)
        topChart.symm (preserving.symm topChart)
    _ = _ := by
      apply lintegral_congr
      intro phases
      let top := topChart.symm phases
      have readers := schedule_and_actual_pair_readbacks data wellFormed F G different
        exhaustive presentations 0 bond bondForm uniqueBond firstBond secondBond noEmpty
        schedule phases
      have firstAtom : schedule.atomAt first = G := readers.1
      have lastAtom : schedule.atomAt last = F := readers.2.1
      have lastRead : actualTopOutputPair schedule presentations last top =
          (phases.1, phases.2.1) := readers.2.2.1
      have firstRead (bottomF : PhasePoint d × PhasePoint d) :
          actualTopOutputPair schedule presentations first
            (Function.update (Function.update top lastOwners.1 bottomF.1)
              lastOwners.2 bottomF.2) = (bottomF.1, phases.2.2) := by
        simpa only [definition73PhasePairAtSlot_zero] using readers.2.2.2 bottomF
      have expansion := lintegral_backwardRegularStateKernel_two_pair
        schedule hp presentations two epsilon top hT
      change (∫⁻ state, T state
          ∂backwardRegularStateKernel schedule hp presentations epsilon top) =
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          let previous := Function.update (Function.update top lastOwners.1 backF.2.1)
            lastOwners.2 backF.2.2
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            T (terminalRawChart schedule hp presentations last two.symm
              (definition73GrowingHistoryAppend 1
                (definition73GrowingHistoryAppend 0
                  (backwardZeroHistory hp
                    (Function.update (Function.update previous firstOwners.1 backG.2.1)
                      firstOwners.2 backG.2.2),
                    (actualTopOutputPair schedule presentations first previous, backG.1)),
                  (actualTopOutputPair schedule presentations last top, backF.1))))
            ∂backward (data.incidence.atomKind (schedule.atomAt first))
              (actualTopOutputPair schedule presentations first previous)
          ∂backward (data.incidence.atomKind (schedule.atomAt last))
            (actualTopOutputPair schedule presentations last top) at expansion
      simp only [lastAtom, firstAtom, lastRead, hCF, hCG] at expansion
      refine expansion.trans ?_
      apply lintegral_congr
      intro backF
      simp only [firstRead backF.2, terminalPairDecoder]
      rfl

end

end Boltzmann.Molecule.OpposedCCJointPairSource
