module

public import Boltzmann.Molecule.Definition93OriginalCrossTopBoundaryMarginal
public import Boltzmann.Estimates.OriginalCrossTopNativeLogDensity

/-!
# The actual original cross-top logarithmic marginal gain


Locked arXiv:2408.07818v3, Proposition 9.3(2), printed pages79--81,
(9.23) and (9.35)--(9.40), with the stated symmetry of the cases.
The weight is the absolute value of the SAME original real test on the
actual scheduled regular joint source. The original bond1/1 geometry,
F.top0/G.bottom1 fixed reader, and signed original clocks are unchanged.

The auxiliary presentation is constructed internally by the proved
boundary-source theorem, before its analytic parameters. Its actual
density law and the coefficient-one pointwise logarithmic density bound
give native-volume AE RN control and normalized measure domination.
The threshold precedes upsilon, Cstar and Q and retains the exact native
perpendicular ball and sphere coefficient, including dimension two.
Arbitrary real Cstar is retained.

No source law, auxiliary presentation, density bound, finite mass, global
integrability, or every-prescribed physical conditional-fiber premise is
supplied. This is an absolute weighted marginal result, not a signed
pairing or unrestricted Delta identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCrossTopActualLogMarginalGain

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The SAME original absolute weighted reflected Case 2 marginal obeys
the coefficient-one native logarithmic RN and measure bounds. -/
theorem normalized_rnDeriv_le_and_marginal_le_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 1 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hCF : data.incidence.atomKind F = .C) (hCG : data.incidence.atomKind G = .C)
    (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (omega0 : HardSphere.CollisionNormal d) (tau : PositiveLayerWidth)
    (hsmall :
      let unitVolume :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ)
          (Metric.closedBall 0 1)
      let S :=
        (volume : Measure (Submodule.span ℝ {(omega0 : Velocity d)})ᗮ).toSphere Set.univ
      let K : ℝ := (2 : ℝ) ^ (d - 1) * unitVolume.toReal * S.toReal * 4 * (tau.1 : ℝ) ^ 2
      epsilon ≤ min (1 / 64) (Real.exp (-(max 1 K))))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ originalState, |Q originalState| ≤ 1)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
      (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
        edge ≠ edge' →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)) :
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity
        (fun state => ENNReal.ofReal |Q state|)).map
          (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
    let gain := ENNReal.ofReal (epsilon ^ upsilon *
      |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1))
    (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ gain) ∧
      factor • marginal ≤ gain • nativeVolume := by
  obtain ⟨swapped, sameAway, exchanged, _swappedFirstBond, swappedSecondBond, nativeLaw⟩ :=
    OriginalCrossTopBoundaryMarginal.exists_swapped_presentation_and_native_marginal
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty hCF hCG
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
  have actual := nativeLaw d hd schedule epsilon he omega0 P hP
  let density := OriginalCrossTopActualDensityGain.nativeBoundaryDensity
    data wellFormed F G different exhaustive presentations swapped bond bondForm uniqueBond
    swappedSecondBond fixed_shape noEmpty schedule epsilon omega0 P
  let marginal :=
    ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity P).map
      (fun state => definition73RestrictFixedPhase d data.incidence state.1)
  let nativeVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  let gain := ENNReal.ofReal (epsilon ^ upsilon *
    |Real.log epsilon| ^ ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1))
  have hDensity : Measurable density := actual.1
  have marginalLaw : marginal = nativeVolume.withDensity density := actual.2.1
  have rnLaw : marginal.rnDeriv nativeVolume =ᵐ[nativeVolume] density := actual.2.2.1
  have densityBound (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      factor * density fixed ≤ gain :=
    OriginalCrossTopNativeLogDensity.normalized_nativeBoundaryDensity_le_log
      data wellFormed F G different exhaustive presentations swapped bond bondForm uniqueBond
      swappedSecondBond fixed_shape noEmpty schedule firstBond secondBond
      (sameAway F different) exchanged hd he omega0 tau hsmall upsilon hupsilon
      Cstar P pBound pSupport fixed
  change (∀ᵐ fixed ∂nativeVolume, factor * marginal.rnDeriv nativeVolume fixed ≤ gain) ∧
    factor • marginal ≤ gain • nativeVolume
  constructor
  · filter_upwards [rnLaw] with fixed equal
    rw [equal]
    exact densityBound fixed
  · rw [marginalLaw, ← withDensity_smul factor hDensity, ← withDensity_const]
    apply withDensity_mono
    exact Filter.Eventually.of_forall densityBound

end

end Boltzmann.Molecule.OriginalCrossTopActualLogMarginalGain
