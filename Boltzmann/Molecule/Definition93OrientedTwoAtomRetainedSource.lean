module

public import Boltzmann.Molecule.Definition93OrientedFirstReversePairReadback
public import Boltzmann.Molecule.Definition93OrientedRetainedTopPairIntegral
public import Boltzmann.Molecule.Definition93TwoAtomBackwardPairExpansion
public import Boltzmann.Molecule.Definition93OrientedTopAssemblyReadback

/-!
# The oriented two-atom retained-top source in native contact coordinates

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the literal j=2 carrier behind (9.26).

At EVERY supplied original fixed-TOP tuple, integrate the existing source
over its genuine complementary F top-pair volume, then the actual F and
G backward contact laws. Their kinds remain the original atom kinds.
The G input is exactly (the recovered second F bottom phase, the supplied
fixed G.top1 phase), derived from G.top0 = F.bottom1 and the literal full
line update. No independent bond phase or conditional source is assumed.

The SAME Q is evaluated on the existing original terminal raw chart, with
both original owner-line updates, the full original zero-history seed,
the two ordered output pairs, and both signed contact clocks. Explicit
no-empty geometry is retained for the complementary pair-volume chart.
There is no positivity, all-C, contact, almost-everywhere alignment or
measure-identity premise.

This remains a retained-TOP source formula: it does NOT condition the
original fixed F.bottom0, identify the two actual cut-output raw kernels,
or establish the full mixed-fixed cutting identity (9.26).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedTwoAtomRetainedSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OrientedOriginalTopComplement
open OrientedTwoAtomSchedule OrientedTopAssemblyReadback OrientedFirstReversePairReadback
open OrientedRetainedTopPairIntegral TwoAtomBackwardPairExpansion
open BackwardPrefixBase BackwardPrefixSuccessor
open RegularJointBackwardAssembly TerminalFixedTopRawSurface CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Exact native ordered two-contact formula at every original fixed-TOP
tuple in the literal G.top0 = F.bottom1 orientation. Both original C/O
choices and the complete original decoder are retained. -/
theorem lintegral_retainedFixedTopKernel_two_contact_pair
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
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
    (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
      0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty d
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
      presentations epsilon fixed) =
      ∫⁻ topF : PhasePoint d × PhasePoint d,
        let top := (topSplit wellFormed.linePathWellFormed).symm (fixed, chart.symm topF)
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          let previous := Function.update (Function.update top lastOwners.1 backF.2.1)
            lastOwners.2 backF.2.2
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q (terminalRawChart schedule wellFormed.linePathWellFormed presentations last two.symm
              (definition73GrowingHistoryAppend 1
                (definition73GrowingHistoryAppend 0
                  (backwardZeroHistory wellFormed.linePathWellFormed
                    (Function.update (Function.update previous firstOwners.1 backG.2.1)
                      firstOwners.2 backG.2.2),
                    ((backF.2.2, fixed fixedG), backG.1)),
                  (topF, backF.1))))
            ∂backward (data.incidence.atomKind G) (backF.2.2, fixed fixedG)
          ∂backward (data.incidence.atomKind F) topF
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let chart := complementTopPairChart data wellFormed F G different exhaustive presentations
    0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  have scheduleRead := schedule_indices_and_atoms hp schedule F G different exhaustive
    presentations 0 (secondBond.trans firstBond.symm)
  have firstAtom : schedule.atomAt first = G := scheduleRead.2.2.1
  have lastAtom : schedule.atomAt last = F := scheduleRead.2.2.2
  calc
    _ = ∫⁻ topF : PhasePoint d × PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          ((topSplit hp).symm (fixed, chart.symm topF))
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) :=
      lintegral_retainedFixedTopKernel_eq_topPair data wellFormed F G different exhaustive
        presentations 0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty
        schedule epsilon fixed hQ
    _ = _ := by
      apply lintegral_congr
      intro topF
      let top := (topSplit hp).symm (fixed, chart.symm topF)
      have lastRead : actualTopOutputPair schedule presentations last top = topF :=
        actualTopOutputPair_assembled_last data wellFormed F G different exhaustive
          presentations 0 1 bond bondForm uniqueBond secondBond fixed_shape noEmpty
          schedule firstBond fixed topF
      have firstRead (bottomF : PhasePoint d × PhasePoint d) :
          actualTopOutputPair schedule presentations first
            (Function.update (Function.update top lastOwners.1 bottomF.1)
              lastOwners.2 bottomF.2) = (bottomF.2, fixed fixedG) :=
        actualTopOutputPair_first_after_last_update data wellFormed F G different exhaustive
          presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
          schedule fixed topF bottomF
      have expansion := lintegral_backwardRegularStateKernel_two_pair
        schedule hp presentations two epsilon top hQ
      change (∫⁻ state, Q state
          ∂backwardRegularStateKernel schedule hp presentations epsilon top) =
        ∫⁻ backF : ℝ × (PhasePoint d × PhasePoint d),
          let previous := Function.update (Function.update top lastOwners.1 backF.2.1)
            lastOwners.2 backF.2.2
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q (terminalRawChart schedule hp presentations last two.symm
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

end Boltzmann.Molecule.OrientedTwoAtomRetainedSource
