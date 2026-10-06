module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomRetainedSource
public import Boltzmann.Molecule.Definition93MixedTwoContactDependentReversal

/-!
# Forward F contact in the actual oriented retained-top source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the original j=2 dependent-contact step toward (9.26).

Apply the proved native dependent two-contact reversal to the actual
retained-TOP source formula. Its F top-pair volume and actual F reverse
law become F bottom-pair volume and the original F regular law. The G
law remains conditioned on the SAME second F bottom phase and supplied
original fixed G.top1, with its original C/O kind and signed clock.

The joint test is not an extra measurability assumption: its measurability
is proved from the original top chart, both literal full-line updates,
original zero-history seed, two appends and terminal raw chart. The SAME
original Q retains every original coordinate and both real contact times.
Positive dimension/radius are used only by the established C reversal.

This integrates over BOTH F bottom phases. It does not identify a source
at every fixed F.bottom0, the two actual cut-output kernels, or the full
mixed-fixed identity (9.26). The explicit oriented/no-empty geometry is
unchanged; neither independent bond sampling nor a source law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedTwoAtomForwardRetainedSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OrientedOriginalTopComplement OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open OrientedTwoAtomRetainedSource MixedTwoContactDependentReversal CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original retained-TOP source with F in its actual forward law,
integrated against native bottom-pair volume. G keeps the exact dependent
input `(bottomF.2,z7)` and the complete original raw decoder is unchanged. -/
theorem lintegral_retainedFixedTopKernel_forward_pair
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
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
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
      ∫⁻ bottomF : PhasePoint d × PhasePoint d,
        ∫⁻ forwardF : ℝ × (PhasePoint d × PhasePoint d),
          let top := (topSplit wellFormed.linePathWellFormed).symm
            (fixed, chart.symm forwardF.2)
          let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
            lastOwners.2 bottomF.2
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q (terminalRawChart schedule wellFormed.linePathWellFormed presentations last two.symm
              (definition73GrowingHistoryAppend 1
                (definition73GrowingHistoryAppend 0
                  (backwardZeroHistory wellFormed.linePathWellFormed
                    (Function.update (Function.update previous firstOwners.1 backG.2.1)
                      firstOwners.2 backG.2.2),
                    ((bottomF.2, fixed fixedG), backG.1)),
                  (forwardF.2, forwardF.1))))
            ∂backward (data.incidence.atomKind G) (bottomF.2, fixed fixedG)
          ∂definition73RegularContactKernel d (data.incidence.atomKind F) (epsilon, bottomF)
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
  let assembled : (PhasePoint d × PhasePoint d) →
      Definition73LinePhaseConfiguration d data.incidence := fun topF =>
    (topSplit hp).symm (fixed, chart.symm topF)
  have assembled_measurable : Measurable assembled :=
    (topSplit hp).symm.measurable.comp
      ((measurable_prodMk_left (x := fixed)).comp chart.symm.measurable)
  have update_measurable (owners : data.incidence.Line × data.incidence.Line) :
      Measurable (fun input : Definition73LinePhaseConfiguration d data.incidence ×
          (PhasePoint d × PhasePoint d) =>
        Function.update (Function.update input.1 owners.1 input.2.1) owners.2 input.2.2) := by
    fun_prop
  let live : (ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d))) ×
      (ℝ × (PhasePoint d × PhasePoint d)) →
      Definition73LinePhaseConfiguration d data.incidence := fun joint =>
    Function.update
      (Function.update
        (Function.update
          (Function.update (assembled joint.1.2.2) lastOwners.1 joint.1.2.1.1)
          lastOwners.2 joint.1.2.1.2)
        firstOwners.1 joint.2.2.1)
      firstOwners.2 joint.2.2.2
  have live_measurable : Measurable live :=
    (update_measurable firstOwners).comp
      (((update_measurable lastOwners).comp
        ((assembled_measurable.comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst)))).prodMk
        (measurable_snd.comp measurable_snd))
  let test : (ℝ × ((PhasePoint d × PhasePoint d) × (PhasePoint d × PhasePoint d))) ×
      (ℝ × (PhasePoint d × PhasePoint d)) → ℝ≥0∞ := fun joint =>
    Q (terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp (live joint), ((joint.1.2.1.2, fixed fixedG), joint.2.1)),
          (joint.1.2.2, joint.1.1))))
  have test_measurable : Measurable test :=
    hQ.comp ((terminalRawChart schedule hp presentations last two.symm).measurable.comp
      ((measurable_definition73GrowingHistoryAppend (d := d) (M := data.incidence) 1).comp
        (((measurable_definition73GrowingHistoryAppend (d := d) (M := data.incidence) 0).comp
          (((measurable_backwardZeroHistory (d := d) hp).comp live_measurable).prodMk
            (((measurable_snd.comp (measurable_fst.comp
                (measurable_snd.comp measurable_fst))).prodMk measurable_const).prodMk
              (measurable_fst.comp measurable_snd)))).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
            (measurable_fst.comp measurable_fst)))))
  have source := lintegral_retainedFixedTopKernel_two_contact_pair data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule epsilon fixed hQ
  change (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ topF : PhasePoint d × PhasePoint d, ∫⁻ backF, ∫⁻ backG,
      test ((backF.1, (backF.2, topF)), backG)
        ∂backward (data.incidence.atomKind G) (backF.2.2, fixed fixedG)
        ∂backward (data.incidence.atomKind F) topF at source
  change (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ bottomF : PhasePoint d × PhasePoint d, ∫⁻ forwardF, ∫⁻ backG,
      test ((forwardF.1, (bottomF, forwardF.2)), backG)
        ∂backward (data.incidence.atomKind G) (bottomF.2, fixed fixedG)
        ∂definition73RegularContactKernel d (data.incidence.atomKind F) (epsilon, bottomF)
  exact source.trans (lintegral_mixed_twoContact_dependent_joint_reversal hd he
    (data.incidence.atomKind F) (data.incidence.atomKind G) (fixed fixedG) test_measurable)

end

end Boltzmann.Molecule.OrientedTwoAtomForwardRetainedSource
