module

public import Boltzmann.Estimates.OriginalFreeUpsilonLogBoundarySourceGain
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The actual original logarithmic marginal at every printed exponent


Locked Proposition9.3(2), printed78--82, especially Case3 (9.44)--(9.45).
Measurable indicator tests in C1428's genuine whole boundary-source bound
give domination of the SAME original absolute-Q weighted ALL-fixed
marginal. The original fixed flags F.top0/G.bottom1, bond F.bottom1/G.top0,
scheduled source, signed clocks and separation support are unchanged.

The positive threshold is chosen after d, the reference normal and layer
width, BEFORE epsilon, every real 0 < upsilon < 1/(6*d), original geometry,
real Cstar and Q. No canonical exponent or extra scale restriction remains.
The gain is literally epsilon^upsilon * |log epsilon|^(4*Cstar+1).

The RN inequality is derived from unconditional setLIntegral_rnDeriv_le
and sigma-finiteness of native ALL-fixed volume, which is proved here.
No finite source/marginal, global L1, supplied density/absolute continuity
or source-law premise is used. The two short measure arguments are local;
no existing theorem requires a visibility change.
This is actual measure domination and a native-volume-AE RN bound, not a
prescribed physical-fiber law, profile limit or full P9.3/Section6 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalFreeUpsilonActualLogMarginalGain

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

private theorem weighted_map_apply_eq_indicator_integral
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (P : α → ℝ≥0∞) (reader : α → β)
    (hreader : Measurable reader) (s : Set β) (hs : MeasurableSet s) :
    (μ.withDensity P).map reader s =
      ∫⁻ x, P x * s.indicator (fun _ => (1 : ℝ≥0∞)) (reader x) ∂μ := by
  rw [Measure.map_apply hreader hs, withDensity_apply P (hs.preimage hreader),
    ← lintegral_indicator (hs.preimage hreader)]
  apply lintegral_congr
  intro x
  by_cases member : reader x ∈ s
  · rw [Set.indicator_of_mem (show x ∈ reader ⁻¹' s from member),
      Set.indicator_of_mem member, mul_one]
  · rw [Set.indicator_of_notMem (show x ∉ reader ⁻¹' s from member),
      Set.indicator_of_notMem member, mul_zero]

private theorem normalized_rnDeriv_le_of_measure_domination
    {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [SigmaFinite ν]
    (factor gain : ℝ≥0∞) (domination : factor • μ ≤ gain • ν) :
    ∀ᵐ x ∂ν, factor * μ.rnDeriv ν x ≤ gain := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (measurable_const.mul (μ.measurable_rnDeriv ν))
  intro s _ _
  change (∫⁻ x in s, factor * μ.rnDeriv ν x ∂ν) ≤ ∫⁻ x in s, gain ∂ν
  rw [lintegral_const_mul factor (μ.measurable_rnDeriv ν), setLIntegral_const]
  exact (mul_le_mul_right (Measure.setLIntegral_rnDeriv_le (μ := μ) (ν := ν) s)
    factor).trans (by
      simpa only [Measure.smul_apply, smul_eq_mul] using domination s)

/-- One scale before the free printed exponent gives normalized RN and
measure bounds for the SAME original absolute real test and fixed reader. -/
theorem exists_positive_scale_normalized_rnDeriv_le_and_marginal_le_log
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)) →
      ∀ (data : MoleculeData) (_wellFormed : data.WellFormed)
        (F G : data.incidence.Atom) (_different : F ≠ G)
        (_exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (bond : data.incidence.Edge)
        (_bondForm : data.incidence.edgeForm bond = .bond)
        (_uniqueBond : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge = .bond → edge = bond)
        (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
        (_secondBond : (presentations G).topEdgeAtSlot 0 = bond)
        (_fixed_shape : ∀ edge : data.incidence.Edge,
          edge ∈ data.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1)
        (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hCF : data.incidence.atomKind F = .C) (_hCG : data.incidence.atomKind G = .C)
        (Cstar : ℝ)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (_hQ : Measurable Q) (_bound : ∀ originalState, |Q originalState| ≤ 1)
        (_support : ∀ originalState, Q originalState ≠ 0 →
          originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge : data.incidence.Edge,
            ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ upsilon ≤
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)),
        let marginal :=
          ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity
            (fun state => ENNReal.ofReal |Q state|)).map
              (fun state => definition73RestrictFixedPhase d data.incidence state.1)
        let nativeVolume :=
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
        let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
        let gain := ENNReal.ofReal (epsilon ^ upsilon *
          |Real.log epsilon| ^ (4 * Cstar + 1))
        (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ gain) ∧
          factor • marginal ≤ gain • nativeVolume := by
  obtain ⟨epsilon0, positive, atMostOne, sourceGain⟩ :=
    OriginalFreeUpsilonLogBoundarySourceGain.exists_positive_scale_log_boundary_source_le
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small upsilon hupsilon data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q hQ bound support
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  have pBound (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      P state ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (bound state)
  have pSupport (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (nonzero : P state ≠ 0) := support state (by
        intro zero
        exact nonzero (by simp only [P, zero, abs_zero, ENNReal.ofReal_zero]))
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hreader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  let marginal := (source.withDensity P).map reader
  let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  let gain := ENNReal.ofReal (epsilon ^ upsilon *
    |Real.log epsilon| ^ (4 * Cstar + 1))
  have domination : factor • marginal ≤ gain • nativeVolume := by
    apply Measure.le_iff.mpr
    intro s hs
    have actual := sourceGain epsilon he small upsilon hupsilon data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
      schedule hCF hCG Cstar P hP pBound pSupport
      (s.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hs)
    have marginalApply := weighted_map_apply_eq_indicator_integral source P reader hreader s hs
    change marginal s = _ at marginalApply
    change factor * (∫⁻ state, P state *
      s.indicator (fun _ => (1 : ℝ≥0∞)) (reader state) ∂source) ≤
      gain * ∫⁻ fixed, s.indicator (fun _ => (1 : ℝ≥0∞)) fixed ∂nativeVolume at actual
    rw [← marginalApply, lintegral_indicator_const hs, one_mul] at actual
    simpa only [Measure.smul_apply, smul_eq_mul] using actual
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite nativeVolume := by
    change SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  exact ⟨normalized_rnDeriv_le_of_measure_domination marginal nativeVolume factor gain domination,
    domination⟩

end

end Boltzmann.Molecule.OriginalFreeUpsilonActualLogMarginalGain
