module

public import Boltzmann.Molecule.Section14BackwardFixedTopPointwise
public import Boltzmann.Molecule.Section14InputFixedTopTwist

/-!
# Proposition 14.2: the literal signed input at every fixed top

The whole backward bottom/time equality applies to positive, negative and
absolute parts of the printed (14.1) input. This gives signed equality at
every literal fixed-top tuple, without an L1 premise. For the highest
outsider, construct the actual last-atom schedule and derive both free
selected tops from the original unique-fixed-root boundary. Multiplication
by the proved opposite overlap signs gives cancellation of the two terms.

These are the existing regular retained kernels. Physical prescribed-flow
identification and descent of actual integral values to the original
molecule classes remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory BackwardPrefixSuccessor RetainedFixedTopDisintegration
open TerminalFixedTopRawSurface

noncomputable section

private theorem real_integral_eq_of_parts {X : Type*} [MeasurableSpace X]
    {mu nu : Measure X} {f : X → ℝ} (hf : StronglyMeasurable f)
    (positive : (∫⁻ x, ENNReal.ofReal (f x) ∂mu) = ∫⁻ x, ENNReal.ofReal (f x) ∂nu)
    (negative : (∫⁻ x, ENNReal.ofReal (-f x) ∂mu) = ∫⁻ x, ENNReal.ofReal (-f x) ∂nu)
    (absolute : (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂mu) = ∫⁻ x, ENNReal.ofReal ‖f x‖ ∂nu) :
    (∫ x, f x ∂mu) = ∫ x, f x ∂nu := by
  have integrableIff : Integrable f mu ↔ Integrable f nu := by
    simp only [Integrable, hf.aestronglyMeasurable, true_and,
      hasFiniteIntegral_iff_norm, absolute]
  by_cases integrable : Integrable f mu
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part integrable,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableIff.mp integrable),
      positive, negative]
  · rw [integral_undef integrable, integral_undef (fun h => integrable (integrableIff.mpr h))]

private theorem real_fixed_top_eq {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (current : M.Atom)
    (last : (schedule.indexOf current).val + 1 = M.atomCount)
    (firstFree : (path.lineEnds.topEndOf
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).1).1 ∉ M.fixedEndEdges)
    (secondFree : (path.lineEnds.topEndOf
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).2).1 ∉ M.fixedEndEdges)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (fixed : FixedTopPhase d M)
    {Q : Definition73BottomEndPhaseConfiguration d M × (M.Atom → ℝ) → ℝ}
    (hQ : Measurable Q) :
    (∫ state, Q (definition73BottomEndPhaseRestriction state.1, state.2)
      ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
      ∫ state, Q (definition73BottomEndPhaseRestriction state.1, state.2)
      ∂retainedFixedTopKernel (schedule.section14Twist current)
        (M.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) epsilon fixed := by
  have posPart := section14_backward_fixed_top_bottom_time_twist schedule path presentations
    current last firstFree secondFree hd positiveEpsilon fixed
    (ENNReal.measurable_ofReal.comp hQ)
  have negPart := section14_backward_fixed_top_bottom_time_twist schedule path presentations
    current last firstFree secondFree hd positiveEpsilon fixed
    (ENNReal.measurable_ofReal.comp hQ.neg)
  have absPart := section14_backward_fixed_top_bottom_time_twist schedule path presentations
    current last firstFree secondFree hd positiveEpsilon fixed
    (ENNReal.measurable_ofReal.comp hQ.norm)
  have hraw : StronglyMeasurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        Q (definition73BottomEndPhaseRestriction state.1, state.2)) :=
    (hQ.comp ((measurable_definition73BottomEndPhaseRestriction.comp
      measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  exact real_integral_eq_of_parts
    (mu := retainedFixedTopKernel schedule path presentations epsilon fixed)
    (nu := retainedFixedTopKernel (schedule.section14Twist current)
      (M.section14TwistAt_linePath path current)
      (fun atom => (presentations atom).section14Twist current) epsilon fixed)
    hraw posPart negPart absPart

namespace MoleculeData

private def bottomTimeInput {d : ℕ} (data : MoleculeData) (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ)
    (state : Definition73BottomEndPhaseConfiguration d data.incidence × (data.incidence.Atom → ℝ)) : ℝ :=
  if state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau then
    ∏ edge : data.incidence.BottomEnd,
      g ((state.1 edge).1 +
          (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) • (state.1 edge).2,
        (state.1 edge).2)
  else 0

private theorem bottomTimeInput_measurable {d : ℕ} (data : MoleculeData)
    (tau : PositiveLayerWidth) {g : PhasePoint d → ℝ} (hg : Measurable g) :
    Measurable (bottomTimeInput data tau g) := by
  unfold bottomTimeInput
  apply Measurable.ite
    ((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd)
  · apply Finset.measurable_prod
    intro edge _
    exact hg.comp (by fun_prop)
  · exact measurable_const

/-- The actual signed (14.1) input agrees at EVERY fixed-top tuple for a
last scheduled changed atom with two free tops. No L1 or AE premise. -/
theorem section14InputQ_pointwise_fixedTop_integral_twist_eq {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (path : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (current : data.incidence.Atom)
    (last : (schedule.indexOf current).val + 1 = data.incidence.atomCount)
    (firstFree : (path.lineEnds.topEndOf
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).1).1 ∉ data.incidence.fixedEndEdges)
    (secondFree : (path.lineEnds.topEndOf
      (actualBottomOwnerPair schedule presentations (schedule.indexOf current)).2).1 ∉ data.incidence.fixedEndEdges)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (fixed : FixedTopPhase d data.incidence)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) :
    (∫ state, data.section14InputQ tau g state
      ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
      ∫ state, (data.section14TwistAt current).section14InputQ tau g state
      ∂retainedFixedTopKernel (schedule.section14Twist current)
        (data.incidence.section14TwistAt_linePath path current)
        (fun atom => (presentations atom).section14Twist current) epsilon fixed :=
  real_fixed_top_eq schedule path presentations current last firstFree secondFree hd
    positiveEpsilon fixed (bottomTimeInput_measurable data tau hg)

/-- For the actual highest outsider, the schedule and free tops are
produced from acyclicity and the original unique-fixed-root boundary.
The two literal signed regular terms cancel at EVERY fixed-top input. -/
theorem section14InputQ_pointwise_highest_fixedTop_pair_cancels {d : ℕ} (data : MoleculeData)
    (wellFormed : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (root current : data.incidence.Atom)
    (highest : data.incidence.IsHighestIn
      (data.incidence.atomFinset \ data.incidence.descendantsOf root) current)
    (rootPort : data.incidence.Port) (rootPort_mem : rootPort ∈ data.incidence.topPortsAt root)
    (uniqueFixed : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = data.incidence.portEdge rootPort)
    (hd : 0 < d) {epsilon : ℝ} (positiveEpsilon : 0 < epsilon)
    (fixed : FixedTopPhase d data.incidence)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) :
    let noParent := (data.incidence.section14_highest_outside_has_no_parent root current highest).2
    let schedule := data.incidence.section14LastAtomSchedule wellFormed.parentAcyclic current noParent
    (-1 : ℝ) ^ data.incidence.overlapAtoms.card *
        (∫ state, data.section14InputQ tau g state
          ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon fixed) +
      (-1 : ℝ) ^ (data.incidence.section14TwistAt current).overlapAtoms.card *
        (∫ state, (data.section14TwistAt current).section14InputQ tau g state
          ∂retainedFixedTopKernel (schedule.section14Twist current)
            (data.incidence.section14TwistAt_linePath wellFormed.linePathWellFormed current)
            (fun atom => (presentations atom).section14Twist current) epsilon fixed) = 0 := by
  dsimp only
  let noParent := (data.incidence.section14_highest_outside_has_no_parent root current highest).2
  let schedule := data.incidence.section14LastAtomSchedule wellFormed.parentAcyclic current noParent
  let path := wellFormed.linePathWellFormed
  have last := data.incidence.section14LastAtomSchedule_last wellFormed.parentAcyclic current noParent
  have free (port : data.incidence.Port) (htop : port ∈ data.incidence.topPortsAt current) :
      data.incidence.portEdge port ∉ data.incidence.fixedEndEdges := by
    have form := data.incidence.section14_highest_outside_topEdge_free path root current highest
      rootPort rootPort_mem uniqueFixed port htop
    rw [data.incidence.mem_fixedEndEdges, form]
    simp
  have firstTop := terminal_topFirst_eq_originalTop schedule path presentations
    (schedule.indexOf current) last
  have secondTop := terminal_topSecond_eq_originalTop schedule path presentations
    (schedule.indexOf current) last
  rw [schedule.atomAt_indexOf] at firstTop secondTop
  have firstFree := firstTop ▸ free (presentations current).topFirst (presentations current).topFirst_mem
  have secondFree := secondTop ▸ free (presentations current).topSecond (presentations current).topSecond_mem
  have equal := data.section14InputQ_pointwise_fixedTop_integral_twist_eq schedule path presentations
    current last firstFree secondFree hd positiveEpsilon fixed tau g hg
  rw [equal, data.incidence.section14TwistAt_sign current]
  ring

end MoleculeData

end

end Boltzmann.Molecule
