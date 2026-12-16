module

public import Boltzmann.Molecule.Definition93IncomingOMixedTopChart
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume
public import Boltzmann.Molecule.Definition73ScheduledOriginalOSerialReadback
public import Boltzmann.Molecule.Definition73BackwardRawTopReadback

/-!
# Original incoming mixed-O boundary and native backward joint source



Locked arXiv:2408.07818v3, Definition7.3(4), printed64--65, and
Proposition9.3(1), complete printed78--79. The ORIGINAL fixed labels
are F.top0/G.bottom1, while G.top0 is the unique bond. The actual original
joint source gives G.bottom1=G.top1 for G=O. That equality is used ONLY
on this source before the actual backward joint disintegration, retaining
the SAME complete raw state and signed clocks in every joint test.

Native original top-line volume is then expressed through its exact
three-phase chart. The original ALL-fixed boundary remains the literal
mixed fixedPairChart inverse; no fixed flag is retagged. No contact,
alignment, source-law, L1 or finite-mass premise is introduced. Positive
dimension/radius are precisely those of the existing backward assembly.
This is a genuine arbitrary-joint-test identity, not a pointwise mixed
fixed-fiber formula or unrestricted physical Delta identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedJointBoundary

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume
open ScheduledOriginalOSerialReadback BackwardRawTopReadback RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original mixed ALL-fixed/state joint test equals its actual
backward raw-kernel integral over three native original top phases. -/
theorem lintegral_joint_allFixed_test_eq_three_top_backward
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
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
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
        ∫⁻ state, T (fixedChart.symm (phases.1, phases.2.2), state)
          ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
            presentations epsilon (topChart.symm phases)
        ∂((volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) := by
  let hp := wellFormed.linePathWellFormed
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let Lines := Definition73LinePhaseConfiguration d data.incidence
  let State := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let backward := backwardRegularStateKernel (d := d) schedule hp presentations epsilon
  letI : IsSFiniteKernel backward :=
    isSFiniteKernel_backwardRegularStateKernel schedule hp presentations epsilon
  letI : SigmaFinite (volume : Measure Lines) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let boundary := fun top : Lines =>
    fixedChart.symm ((topChart top).1, (topChart top).2.2)
  let test : Lines × State → ℝ≥0∞ := fun pair => T (boundary pair.1, pair.2)
  have boundaryMeasurable : Measurable boundary :=
    fixedChart.symm.measurable.comp
      ((measurable_fst.comp topChart.measurable).prodMk
        (measurable_snd.comp (measurable_snd.comp topChart.measurable)))
  have testMeasurable : Measurable test :=
    hT.comp ((boundaryMeasurable.comp measurable_fst).prodMk measurable_snd)
  have graphMeasurable : Measurable (fun state : State => (originalTopReader hp state, state)) :=
    (measurable_originalTopReader hp).prodMk measurable_id
  have fixedReader (state : State) :
      definition73RestrictFixedPhase d data.incidence state.1 =
        fixedChart.symm (state.1 ((presentations F).topEdgeAtSlot 0),
          state.1 ((presentations G).bottomEdgeAtSlot 1)) := by
    apply fixedChart.injective
    rw [fixedChart.apply_symm_apply]
    exact fixedPairChart_restrict data wellFormed F G presentations fixed_shape d state.1
  have joint : source.map (fun state : State => (originalTopReader hp state, state)) =
      (volume : Measure Lines) ⊗ₘ backward :=
    regularJointMeasure_top_joint_eq_backwardRegularStateKernel schedule hp presentations hd he
  have preserving := measurePreserving_originalTopTripleChart data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d
  calc
    _ = ∫⁻ state, test (originalTopReader hp state, state) ∂source := by
      apply lintegral_congr_ae
      filter_upwards [ae_top_phase_eq_bottom_of_O schedule hp presentations epsilon G hO]
        with state serial
      change T (definition73RestrictFixedPhase d data.incidence state.1, state) =
        T (fixedChart.symm ((topChart (originalTopReader hp state)).1,
          (topChart (originalTopReader hp state)).2.2), state)
      rw [fixedReader state,
        originalTopTripleChart_originalTopReader data wellFormed F G different exhaustive
          presentations bond bondForm uniqueBond secondBond noEmpty d state,
        serial 1]
    _ = ∫⁻ pair, test pair ∂((volume : Measure Lines) ⊗ₘ backward) := by
      rw [← lintegral_map testMeasurable graphMeasurable, joint]
    _ = ∫⁻ top : Lines, ∫⁻ state, test (top, state) ∂backward top ∂volume :=
      Measure.lintegral_compProd testMeasurable
    _ = ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
        ∫⁻ state, test (topChart.symm phases, state) ∂backward (topChart.symm phases)
        ∂((volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) :=
      MeasurePreserving.lintegral_map_equiv
        (fun top : Lines => ∫⁻ state, test (top, state) ∂backward top)
        topChart.symm (preserving.symm topChart)
    _ = _ := by
      apply lintegral_congr
      intro phases
      apply lintegral_congr
      intro state
      change T (fixedChart.symm ((topChart (topChart.symm phases)).1,
        (topChart (topChart.symm phases)).2.2), state) = _
      rw [topChart.apply_symm_apply]

end

end Boltzmann.Molecule.IncomingOMixedJointBoundary
