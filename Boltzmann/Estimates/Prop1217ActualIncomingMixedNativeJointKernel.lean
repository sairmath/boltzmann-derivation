module

public import Boltzmann.Molecule.Definition93IncomingOMixedNativeFixedDisintegration

/-!
# Explicit native kernel for the opposite mixed fixed-boundary source

The original F.top0 / G.bottom1 fixed flags and the original full backward
state kernel define one s-finite kernel before all tests. Its measure at
EVERY boundary is the literal free-phase volume.bind source used by the
native incoming-O estimates. The entire original boundary/state joint law
is proved for the SAME kernel and arbitrary nonnegative Borel tests.

No native-volume null set is evaluated on another boundary law, and no
arbitrary ancestor or recursive fixed-tail identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The opposite mixed-fixed incoming-O geometry has an explicit native
kernel, its actual measure at every input, and the full original joint law. -/
theorem q1217_actual_incoming_mixed_native_joint_kernel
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
    {epsilon : ℝ} (he : 0 < epsilon) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d data.incidence),
      IsSFiniteKernel K ∧
      (∀ fixed, K fixed = (volume : Measure (PhasePoint d)).bind
        (fun free => backwardRegularStateKernel schedule wellFormed.linePathWellFormed
          presentations epsilon
          (topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2))))) ∧
      (∀ T : Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) := by
  intro topChart fixedChart
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let State := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let backward := backwardRegularStateKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  letI : IsSFiniteKernel backward := isSFiniteKernel_backwardRegularStateKernel
    schedule wellFormed.linePathWellFormed presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let freeSource := Kernel.const Boundary (volume : Measure (PhasePoint d))
  let top := fun input : Boundary × PhasePoint d =>
    topChart.symm ((fixedChart input.1).1, (input.2, (fixedChart input.1).2))
  have htop : Measurable top := topChart.symm.measurable.comp
    ((fixedChart.measurable.comp measurable_fst).fst.prodMk
      (measurable_snd.prodMk (fixedChart.measurable.comp measurable_fst).snd))
  let stateSource := backward.comap top htop
  letI : IsSFiniteKernel stateSource := by dsimp only [stateSource]; infer_instance
  let K : Kernel Boundary State := (freeSource ⊗ₖ stateSource).map Prod.snd
  letI : IsSFiniteKernel K := by dsimp only [K, freeSource]; infer_instance
  have formula (Q : State → ℝ≥0∞) (hQ : Measurable Q) (fixed : Boundary) :
      (∫⁻ state, Q state ∂K fixed) = ∫⁻ free, ∫⁻ state, Q state
        ∂backward (top (fixed, free)) ∂(volume : Measure (PhasePoint d)) := by
    dsimp only [K]
    rw [Kernel.lintegral_map _ measurable_snd _ hQ]
    exact Kernel.lintegral_compProd freeSource stateSource fixed (hQ.comp measurable_snd)
  have fiber (fixed : Boundary) : K fixed = (volume : Measure (PhasePoint d)).bind
      (fun free => backward (top (fixed, free))) := by
    apply Measure.ext_of_lintegral
    intro Q hQ
    have hinput : Measurable (fun free => top (fixed, free)) :=
      htop.comp (measurable_const.prodMk measurable_id)
    exact (formula Q hQ fixed).trans
      (Measure.lintegral_bind (backward.measurable.comp hinput).aemeasurable hQ.aemeasurable).symm
  refine ⟨K, inferInstance, fiber, ?_⟩
  intro T hT
  have joint := IncomingOMixedNativeFixedDisintegration.lintegral_joint_allFixed_test_eq_native_fixed_backward
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    secondBond fixed_shape noEmpty schedule hO hd he hT
  refine joint.trans ?_
  apply lintegral_congr
  intro fixed
  exact (formula (fun state => T (fixed, state))
    (hT.comp (measurable_const.prodMk measurable_id)) fixed).symm

end

end Boltzmann.HardSphere
