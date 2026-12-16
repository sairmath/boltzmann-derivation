module

public import Boltzmann.Molecule.Section14TwistFixedTopIntegral
public import Boltzmann.Molecule.Section14InputWholeRawTwist

/-!
# Proposition 14.2: the literal signed input in actual fixed-top fibers

Apply the existing regular fixed-top twist identity to the positive,
negative and absolute parts of a retained real test. The absolute-part
identity proves equivalence of integrability; outside L1 both original
Bochner integrals have the same totalized value. Thus no extra L1 premise
is imposed. Specialize to the original (14.1) input, retaining signed g,
the plus shift and the complete strict time domain, and then use the
highest outsider's proved free-top geometry and overlap sign reversal.

The conclusion is almost everywhere in the original fixed-top volume,
for this input g. It concerns the existing regular kernel and does not
claim a pointwise physical-root operator identity or class-sum closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration

noncomputable section

private theorem ae_fixedTop_integral_eq
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current)
    (integrated : (presentations current).Definition73TopEdgesIntegrated)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : (({edge : M.Edge // edge ∉ (presentations current).outgoingEdgeSupport} →
        PhasePoint d) × (M.Atom → ℝ)) → ℝ) (measurableQ : Measurable Q) :
    ∀ᵐ fixed ∂(volume : Measure (FixedTopPhase d M)),
      (∫ state, Q ((presentations current).section14RetainOtherEdges state)
        ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
      ∫ state : Definition73AllEdgeRealAssociatedVariables d (M.section14TwistAt current),
        Q ((presentations current).section14RetainOtherEdges state)
        ∂retainedFixedTopKernel (schedule.section14Twist current)
          (M.section14TwistAt_linePath path current)
          (fun atom => (presentations atom).section14Twist current) epsilon fixed := by
  have posPart := schedule.section14Twist_ae_fixedTop_lintegral_eq path presentations current
    noParent integrated hd positive (fun retained => ENNReal.ofReal (Q retained))
    (ENNReal.measurable_ofReal.comp measurableQ)
  have negPart := schedule.section14Twist_ae_fixedTop_lintegral_eq path presentations current
    noParent integrated hd positive (fun retained => ENNReal.ofReal (-Q retained))
    (ENNReal.measurable_ofReal.comp measurableQ.neg)
  have absPart := schedule.section14Twist_ae_fixedTop_lintegral_eq path presentations current
    noParent integrated hd positive (fun retained => ENNReal.ofReal ‖Q retained‖)
    (ENNReal.measurable_ofReal.comp measurableQ.norm)
  filter_upwards [posPart, negPart, absPart] with fixed posEq negEq absEq
  have htwisted : StronglyMeasurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d (M.section14TwistAt current) =>
        Q ((presentations current).section14RetainOtherEdges state)) :=
    (measurableQ.comp
      ((presentations current).section14Twist current).section14RetainOtherEdges_measurable).stronglyMeasurable
  have integrableIff :
      Integrable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        Q ((presentations current).section14RetainOtherEdges state))
        (retainedFixedTopKernel schedule path presentations epsilon fixed) ↔
      Integrable (fun state : Definition73AllEdgeRealAssociatedVariables d (M.section14TwistAt current) =>
        Q ((presentations current).section14RetainOtherEdges state))
        (retainedFixedTopKernel (schedule.section14Twist current)
          (M.section14TwistAt_linePath path current)
          (fun atom => (presentations atom).section14Twist current) epsilon fixed) := by
    simp only [Integrable, htwisted.aestronglyMeasurable, true_and,
      hasFiniteIntegral_iff_norm, absEq]
  by_cases integrable : Integrable
      (fun state => Q ((presentations current).section14RetainOtherEdges state))
      (retainedFixedTopKernel schedule path presentations epsilon fixed)
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part integrable,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableIff.mp integrable),
      posEq, negEq]
  · rw [integral_undef integrable, integral_undef (fun h => integrable (integrableIff.mpr h))]

private def restoreOtherEdges {d : ℕ} {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom)
    (retained : ({edge : M.Edge // edge ∉ p.outgoingEdgeSupport} → PhasePoint d) ×
      (M.Atom → ℝ)) : Definition73AllEdgeRealAssociatedVariables d M :=
  (fun edge => if outside : edge ∉ p.outgoingEdgeSupport then retained.1 ⟨edge, outside⟩ else 0,
    retained.2)

private theorem restoreOtherEdges_measurable {d : ℕ} {M : RawIncidence} {atom : M.Atom}
    (p : M.Definition73AtomBranchPresentation atom) :
    Measurable (restoreOtherEdges (d := d) p) := by
  unfold restoreOtherEdges
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.of_eval
  intro edge
  by_cases outside : edge ∉ p.outgoingEdgeSupport
  · simp only [dite_eq_left outside]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [dite_eq_right outside]
    exact measurable_const

namespace MoleculeData

/-- The actual original signed (14.1) integrals agree almost everywhere in
the existing fixed-top fibers, with no full-molecule or L1 premise. -/
theorem section14InputQ_ae_fixedTop_integral_twist_eq {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (path : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (current : data.incidence.Atom)
    (noParent : ∀ parent : data.incidence.Atom, ¬ data.incidence.Parent parent current)
    (integrated : (presentations current).Definition73TopEdgesIntegrated)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) :
    ∀ᵐ fixed ∂(volume : Measure (FixedTopPhase d data.incidence)),
      (∫ state, data.section14InputQ tau g state
        ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
      ∫ state : Definition73AllEdgeRealAssociatedVariables d (data.incidence.section14TwistAt current),
        (data.section14TwistAt current).section14InputQ tau g state
        ∂retainedFixedTopKernel (schedule.section14Twist current)
          (data.incidence.section14TwistAt_linePath path current)
          (fun atom => (presentations atom).section14Twist current) epsilon fixed := by
  let p := presentations current
  let test := fun retained => data.section14InputQ tau g (restoreOtherEdges p retained)
  have measurableTest : Measurable test :=
    (data.section14InputQ_measurable tau g hg).comp (restoreOtherEdges_measurable p)
  have factor (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      test (p.section14RetainOtherEdges state) = data.section14InputQ tau g state := by
    refine data.section14InputQ_eq_of_bottom_and_times tau g _ _ ?_ rfl
    intro edge
    have outside : edge.1 ∉ p.outgoingEdgeSupport := by
      intro member
      simp only [RawIncidence.Definition73AtomBranchPresentation.outgoingEdgeSupport,
        Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with first | second
      · apply p.not_isBottomEnd_topEdgeAtSlot path 0
        simpa only [p.topEdgeAtSlot_zero, ← first] using edge.2
      · apply p.not_isBottomEnd_topEdgeAtSlot path 1
        simpa only [p.topEdgeAtSlot_one, ← second] using edge.2
    exact dite_eq_left outside
  filter_upwards [ae_fixedTop_integral_eq schedule path presentations current noParent
    integrated hd positive test measurableTest] with fixed equal
  have originalTest : (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      test ((presentations current).section14RetainOtherEdges state)) =
      data.section14InputQ tau g := by
    funext state
    exact factor state
  rw [originalTest] at equal
  simpa only [data.section14InputQ_twist_eq current tau g] using equal

/-- The two original signed regular fixed-top terms cancel for the actual
highest outsider, whose no-parent and free-top facts are derived here. -/
theorem section14InputQ_ae_highest_fixedTop_pair_cancels {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (path : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (root current : data.incidence.Atom)
    (highest : data.incidence.IsHighestIn
      (data.incidence.atomFinset \ data.incidence.descendantsOf root) current)
    (rootPort : data.incidence.Port) (rootPort_mem : rootPort ∈ data.incidence.topPortsAt root)
    (uniqueFixed : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .nonemptyEnd .fixed → edge = data.incidence.portEdge rootPort)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g) :
    ∀ᵐ fixed ∂(volume : Measure (FixedTopPhase d data.incidence)),
      (-1 : ℝ) ^ data.incidence.overlapAtoms.card *
          (∫ state, data.section14InputQ tau g state
            ∂retainedFixedTopKernel schedule path presentations epsilon fixed) +
        (-1 : ℝ) ^ (data.incidence.section14TwistAt current).overlapAtoms.card *
          (∫ state : Definition73AllEdgeRealAssociatedVariables d (data.incidence.section14TwistAt current),
            (data.section14TwistAt current).section14InputQ tau g state
            ∂retainedFixedTopKernel (schedule.section14Twist current)
              (data.incidence.section14TwistAt_linePath path current)
              (fun atom => (presentations atom).section14Twist current) epsilon fixed) = 0 := by
  have noParent := (data.incidence.section14_highest_outside_has_no_parent root current highest).2
  have integrated := data.incidence.section14_highest_outside_topEdgesIntegrated
    path root current highest rootPort rootPort_mem uniqueFixed (presentations current)
  filter_upwards [data.section14InputQ_ae_fixedTop_integral_twist_eq schedule path presentations
    current noParent integrated hd positive tau g hg] with fixed equal
  rw [equal, data.incidence.section14TwistAt_sign current]
  ring

end MoleculeData

end

end Boltzmann.Molecule
