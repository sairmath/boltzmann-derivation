module

public import Boltzmann.Molecule.ActualFortyFourTwoTopMarks
public import Boltzmann.Estimates.OriginalTwoTopStrongCloseJointBound
public import Boltzmann.Molecule.FixedEndMarkOriginalTimeDomain
public import Boltzmann.Molecule.FixedEndMarkNormalization

/-!
# The original whole-{44} two-top strong-close joint bound

Locked arXiv:2408.07818v3, Proposition 9.3(3), equation (9.24),
printed pages 78--79, and its proof on printed page 83.

For the literal orientation F.bottom1=G.top0, the original whole-{44}
shape proves that F.top0 and G.top1 are distinct free ends. The existing
admissible marking constructs a well-formed molecule with exactly those
fixed labels. It retains the original layers, branch presentations, atom
order and all-edge/signed-time state. No fullness, marked fixed shape or
source identity is assumed.

Apply the actual marked two-top joint estimate, then transfer it through
the proved equality of the original and marked JOINT sources. The strict
original time domain is unchanged. Undoing the two marks retains the exact
inverse factor epsilon^(-2*(d-1)); it is not silently treated as one.
Raw joint L1, the normalized absolute lower bound and the signed bound all
concern the SAME original Q. The velocity and endpoint-box radii remain
separate, and no gained-case or time-gap premise is used.

The two-atom unique-bond/no-empty source scope remains explicit. This is
the original JOINT estimate in this two-top orientation, not a physical
Delta identification or the completed {44} estimate in every orientation.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourTwoTopStrongCloseBound

open Classical MeasureTheory
open FixedEndMarkMoleculeData FixedEndMarkRegularSource
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

/-- The literal original whole-{44} joint source inherits the marked
two-top strong-close bound with its exact inverse two-end normalization.
All actual marking, time-domain and source identities are proved internally. -/
theorem integrable_and_abs_original_jointIntegral_le_marked_pair_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (center : Position d) (Rbox r Rv B : ℝ)
    (hRv : 0 ≤ Rv)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ Rv ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ Rv)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).topEdgeAtSlot 0),
        state.1 ((presentations G).topEdgeAtSlot 1)) ∈ pairRegion d center Rbox r) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
    let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
    let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
      (pairRegion d center Rbox r)
    Integrable Q source ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        ENNReal.ofReal ratio * (K * regionVolume) ∧
      |factor * ∫ state, Q state ∂source| ≤
        (ENNReal.ofReal ratio * (K * regionVolume)).toReal := by
  obtain ⟨firstFree, lastFree, endDifferent⟩ :=
    ActualFortyFourTwoTopMarks.two_top_free_and_distinct
      data wellFormed shape F G different presentations bond uniqueBond secondBond
  obtain ⟨free, markedWF, fixedShape⟩ :=
    ActualFortyFourTwoTopMarks.exists_markedData_wellFormed_and_fixed_shape
      data wellFormed shape F G different presentations bond uniqueBond secondBond
  let marks : Finset data.incidence.Edge :=
    {(presentations F).topEdgeAtSlot 0, (presentations G).topEdgeAtSlot 1}
  let marked := markedData data marks free
  let markedPresentations : marked.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => markedPresentation marks (presentations atom)
  let markedOrder : marked.incidence.Definition73AtomLinearization :=
    markedSchedule marks free schedule
  have bondIff (edge : data.incidence.Edge) :
      marked.incidence.edgeForm edge = .bond ↔ data.incidence.edgeForm edge = .bond := by
    change (if edge ∈ marks then EdgeForm.nonemptyEnd .fixed else data.incidence.edgeForm edge) =
      .bond ↔ data.incidence.edgeForm edge = .bond
    by_cases member : edge ∈ marks
    · simp only [ite_eq_left member, free edge member, reduceCtorEq]
    · simp only [ite_eq_right member]
  have markedBond : marked.incidence.edgeForm bond = .bond :=
    (bondIff bond).mpr bondForm
  have markedUnique : ∀ edge : marked.incidence.Edge,
      marked.incidence.edgeForm edge = .bond → edge = bond :=
    fun edge form => uniqueBond edge ((bondIff edge).mp form)
  have markedNoEmpty : ∀ edge : marked.incidence.Edge,
      marked.incidence.edgeForm edge ≠ .emptyEnd := by
    intro edge
    change (if edge ∈ marks then EdgeForm.nonemptyEnd .fixed else data.incidence.edgeForm edge) ≠
      .emptyEnd
    by_cases member : edge ∈ marks
    · simp only [ite_eq_left member, ne_eq, reduceCtorEq, not_false_eq_true]
    · simpa only [ite_eq_right member] using noEmpty edge
  have markedSupport : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain marked.layers tau ∧
      ‖(state.1 ((markedPresentations F).topEdgeAtSlot 0)).2‖ ≤ Rv ∧
      ‖(state.1 ((markedPresentations F).topEdgeAtSlot 1)).2‖ ≤ Rv := by
    intro state nonzero
    have original := support state nonzero
    refine ⟨?_, original.2⟩
    rw [FixedEndMarkOriginalTimeDomain.realTimeDomain_eq data marks free tau]
    exact original.1
  have markedFacts :=
    OriginalTwoTopStrongCloseJointBound.integrable_and_abs_normalized_jointIntegral_le_pair_volume
      marked markedWF F G different exhaustive markedPresentations bond markedBond markedUnique
      firstBond secondBond fixedShape markedNoEmpty markedOrder hd he tau center Rbox r Rv B
      hRv Q hQ bound markedSupport pairSupport
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d)
    presentations epsilon
  have sourceEq :
      markedOrder.definition73ScheduledRegularJointMeasure markedPresentations epsilon =
        source :=
    scheduledRegularJointMeasure_eq marks free schedule presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let markedFactor := definition73AssociatedEpsilonFactor d marked.incidence epsilon
  let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
  let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
  let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
    (pairRegion d center Rbox r)
  have actualFacts : Integrable Q source ∧
      ENNReal.ofReal markedFactor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        K * regionVolume ∧
      |markedFactor * ∫ state, Q state ∂source| ≤ (K * regionVolume).toReal := by
    rw [← sourceEq]
    exact markedFacts
  have normalization : factor = ratio * markedFactor :=
    FixedEndMarkNormalization.twoFreeEnds_originalFactor_eq d data.incidence
      ((presentations F).topEdgeAtSlot 0) ((presentations G).topEdgeAtSlot 1)
      endDifferent firstFree lastFree he.ne'
  have ratioPositive : 0 < ratio := zpow_pos he _
  refine ⟨actualFacts.1, ?_, ?_⟩
  · change ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
      ENNReal.ofReal ratio * (K * regionVolume)
    rw [normalization, ENNReal.ofReal_mul ratioPositive.le, mul_assoc]
    exact mul_le_mul_right actualFacts.2.1 (ENNReal.ofReal ratio)
  · change |factor * ∫ state, Q state ∂source| ≤
      (ENNReal.ofReal ratio * (K * regionVolume)).toReal
    calc
      _ = ratio * |markedFactor * ∫ state, Q state ∂source| := by
        rw [normalization, mul_assoc, abs_mul, abs_of_pos ratioPositive]
      _ ≤ ratio * (K * regionVolume).toReal :=
        mul_le_mul_of_nonneg_left actualFacts.2.2 ratioPositive.le
      _ = _ := by simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ratioPositive.le]

end

end Boltzmann.Molecule.ActualFortyFourTwoTopStrongCloseBound
