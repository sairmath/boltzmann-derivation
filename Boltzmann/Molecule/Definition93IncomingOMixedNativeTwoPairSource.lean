module

public import Boltzmann.Molecule.Definition93IncomingOMixedActualPairReadback
public import Boltzmann.Molecule.Definition93IncomingOMixedNativeFixedDisintegration
public import Boltzmann.Molecule.Definition93TwoAtomBackwardPairExpansion

/-!
# Two actual backward contacts over the original incoming mixed boundary



Locked arXiv:2408.07818v3, Definition7.3(4), printed64--65, and
Proposition9.3(1), complete printed78--79. The original mixed ALL-fixed
joint disintegration is expanded at each supplied tuple and free phase
using the existing two-step backward pair law. The native top readers
prove the F input and the dependent G input after the literal F update.
Both original atom labels, both signed clocks, the full terminal decoder
and the SAME arbitrary boundary/state test are retained.

G is O only for the original mixed-boundary joint-source identification.
No F kind, alignment, contact, source-law, L1 or finite-mass premise is
introduced. The formula is an integrated original-joint-source identity,
not an equality with an independently defined physical fiber at every
fixed tuple or a global reversal of the original clock domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedNativeTwoPairSource

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume
open IncomingOMixedActualPairReadback IncomingOMixedNativeFixedDisintegration
open OrientedTwoAtomSchedule TwoAtomBackwardPairExpansion
open BackwardPrefixBase BackwardPrefixSuccessor
open RegularJointBackwardAssembly TerminalFixedTopRawSurface CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Native original ALL-fixed volume and one free phase feed the actual
dependent backward F and G kernels, preserving the entire original test. -/
theorem lintegral_joint_allFixed_test_eq_native_fixed_two_backward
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
    (hO : data.incidence.atomKind G = .O) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    {T : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ free : PhasePoint d,
          let top := topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2))
          ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
            let previous := Function.update (Function.update top lastOwners.1 backF.2.1)
              lastOwners.2 backF.2.2
            ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
              T (fixed, terminalRawChart schedule wellFormed.linePathWellFormed
                presentations last two.symm
                (definition73GrowingHistoryAppend 1
                  (definition73GrowingHistoryAppend 0
                    (backwardZeroHistory wellFormed.linePathWellFormed
                      (Function.update (Function.update previous firstOwners.1 backG.2.1)
                        firstOwners.2 backG.2.2),
                      ((definition73PhasePairAtSlot backF.2 slot, (fixedChart fixed).2), backG.1)),
                    (((fixedChart fixed).1, free), backF.1))))
              ∂backward (data.incidence.atomKind G)
                (definition73PhasePairAtSlot backF.2 slot, (fixedChart fixed).2)
            ∂backward (data.incidence.atomKind F) ((fixedChart fixed).1, free)
          ∂(volume : Measure (PhasePoint d))
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ free : PhasePoint d, ∫⁻ state, T (fixed, state)
          ∂backwardRegularStateKernel schedule hp presentations epsilon
            (topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2)))
          ∂(volume : Measure (PhasePoint d)) ∂volume :=
      lintegral_joint_allFixed_test_eq_native_fixed_backward data wellFormed F G
        different exhaustive presentations bond bondForm uniqueBond secondBond
        fixed_shape noEmpty schedule hO hd he hT
    _ = _ := by
      apply lintegral_congr
      intro fixed
      apply lintegral_congr
      intro free
      let top := topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2))
      have readers := schedule_and_actual_pair_readbacks data wellFormed F G different
        exhaustive presentations slot bond bondForm uniqueBond firstBond secondBond noEmpty
        schedule ((fixedChart fixed).1, (free, (fixedChart fixed).2))
      have firstAtom : schedule.atomAt first = G := readers.1
      have lastAtom : schedule.atomAt last = F := readers.2.1
      have lastRead : actualTopOutputPair schedule presentations last top =
          ((fixedChart fixed).1, free) := readers.2.2.1
      have firstRead (bottomF : PhasePoint d × PhasePoint d) :
          actualTopOutputPair schedule presentations first
            (Function.update (Function.update top lastOwners.1 bottomF.1)
              lastOwners.2 bottomF.2) =
            (definition73PhasePairAtSlot bottomF slot, (fixedChart fixed).2) :=
        readers.2.2.2 bottomF
      have hTest : Measurable (fun state => T (fixed, state)) :=
        hT.comp (measurable_const.prodMk measurable_id)
      have expansion := lintegral_backwardRegularStateKernel_two_pair
        schedule hp presentations two epsilon top hTest
      change (∫⁻ state, T (fixed, state)
          ∂backwardRegularStateKernel schedule hp presentations epsilon top) =
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          let previous := Function.update (Function.update top lastOwners.1 backF.2.1)
            lastOwners.2 backF.2.2
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            T (fixed, terminalRawChart schedule hp presentations last two.symm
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
      simp only [lastAtom, firstAtom, lastRead] at expansion
      refine expansion.trans ?_
      apply lintegral_congr
      intro backF
      dsimp only
      rw [firstRead backF.2]

end

end Boltzmann.Molecule.IncomingOMixedNativeTwoPairSource
