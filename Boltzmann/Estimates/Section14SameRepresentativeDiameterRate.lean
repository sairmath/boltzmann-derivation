module

public import Boltzmann.Estimates.Section14NormalizedInputDifferenceRate
public import Boltzmann.Estimates.Section14SameRepresentativeInput
public import Boltzmann.Estimates.Section14ActualScaleDiameter

/-! # P14.5 for the same genuine solution and the literal real paper cutoff -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical Kinetic MeasureTheory RetainedFixedTopDisintegration
open scoped ENNReal BigOperators
noncomputable section

/-- A numerical diameter threshold precedes all tree, input and solution
choices. The actual real Lambda cutoff supplies n*epsilon<=1; the SAME
representative supplies its true derivative and both input norms. The
final-time clock test is removed using the ORIGINAL whole domain D.
Consumer: the leading input comparison in P14.5, then P6.1/Theorem 1. -/
theorem section14_exists_sameRepresentative_fullInput_diameter_rate
    (d L : ℕ) (hd : 0 < d) (positiveLayers : 0 < L)
    (beta T : ℝ) (betaPositive : 0 < beta) (largeLayers : beta ≤ 40*(L : ℝ))
    (tau : PositiveLayerWidth) (timeBudget : (L : ℝ)*(tau.val : ℝ) ≤ T)
    (R : ℝ≥0∞) (finite : R ≠ ⊤) :
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon₀ →
      ∀ (M : LabeledMolecule)
        (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
        (connected : ∀ line : M.data.incidence.Line,
          HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
            HardSphere.definition57ExactComponentOfLine M line)
        (hasAtom : Nonempty M.data.incidence.Atom)
        (allDescendants : M.data.incidence.descendantsOf
          (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
        (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
        (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
        (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily),
      ∀ (_singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
        (previous : ℕ) (_inRange : previous+1 ≤ L),
      (M.data.incidence.atomCount : ℝ) ≤
        (Section10.RealScaleSequence.ofParameters d L epsilon).Lambda (previous+1) →
      ∀ (initial : NonnegativePhaseDensity d) (q : TimeDependentDensity d),
      FiniteIntervalClassicalBoltzmannSolution T initial q →
      (∀ s ∈ paperSolutionTimeInterval T, ∀ z : PhasePoint d,
        DifferentiableAt ℝ (fun x : Position d => (q s (x,z.2)).toReal) z.1) →
      (∀ s ∈ paperSolutionTimeInterval T,
        bolNorm beta (q s) + bolNorm beta (fun z : PhasePoint d => ENNReal.ofReal
          ‖gradient (fun x : Position d => (q s (x,z.2)).toReal) z.1‖) ≤ R) →
      let B := M.section14RootBoundary uniqueRoot connected hasAtom
      let input := fun z : PhasePoint d => (q ((previous : ℝ)*(tau.val : ℝ)) z).toReal
      bolNormReal (section14IntermediateBeta L beta previous) (fun phase =>
        definition73AssociatedEpsilonFactor d B.data.incidence epsilon *
          (∫ state : Definition73AllEdgeRealAssociatedVariables d B.data.incidence,
            if state.2 ∈ definition73RealAssociatedTimeDomain B.data.layers tau
              then ∏ edge : B.data.incidence.BottomEnd, input (state.1 edge.val) else 0
            ∂retainedFixedTopKernel schedule B.wellFormed.linePathWellFormed presentations epsilon
              (fun _ => freeTransport (-(tau.val : ℝ)) phase)) -
        M.section14ZeroTreeInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          tau (tau.val : ℝ) (fun _ => input) (freeTransport (-(tau.val : ℝ)) phase)) ≤
        ENNReal.ofReal (Real.sqrt epsilon *
          (section14DiameterTreeConstant d T beta R * Real.sqrt (tau.val : ℝ)) ^ M.data.incidence.atomCount) := by
  obtain ⟨epsilon₀,positive,budget⟩ := section14_exists_actualScale_diameter_budget d L hd
  refine ⟨epsilon₀,positive,?_⟩
  intro epsilon he small M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    singleLayer previous inRange cutoff initial q solution differentiable jointBound B input
  obtain ⟨measurable,derivative,inputBound,gradientBound⟩ :=
    section14_sameRepresentative_input_bounds betaPositive.le tau timeBudget previous inRange
      solution differentiable jointBound
  have diameter := budget epsilon he small (previous+1) inRange M.data.incidence.atomCount cutoff
  have raw := M.section14_normalized_input_difference_half_rate uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations hd positiveLayers betaPositive largeLayers tau timeBudget singleLayer previous inRange
    he diameter input measurable derivative R finite inputBound gradientBound (tau.val : ℝ)
  have finalClock (times : Definition73RealAtomTimes B.data.incidence)
      (member : times ∈ definition73RealAssociatedTimeDomain B.data.layers tau) :
      ∀ atom, times atom < (tau.val : ℝ) := by
    intro atom
    have layer : (B.data.layers.atomLayer atom).val = 1 := singleLayer atom
    simpa only [layer, Nat.cast_one, one_mul] using (member.1 atom).2
  have whole : (fun state : Definition73AllEdgeRealAssociatedVariables d B.data.incidence =>
      if state.2 ∈ definition73RealAssociatedTimeDomain B.data.layers tau ∧
        ∀ atom, state.2 atom < (tau.val : ℝ) then ∏ edge : B.data.incidence.BottomEnd, input (state.1 edge.val) else 0) =
      (fun state : Definition73AllEdgeRealAssociatedVariables d B.data.incidence =>
        if state.2 ∈ definition73RealAssociatedTimeDomain B.data.layers tau
          then ∏ edge : B.data.incidence.BottomEnd, input (state.1 edge.val) else 0) := by
    funext state
    by_cases member : state.2 ∈ definition73RealAssociatedTimeDomain B.data.layers tau
    · rw [ite_eq_left ⟨member,finalClock state.2 member⟩, ite_eq_left member]
    · rw [ite_eq_right (not_and.mpr (fun h => (member h).elim)), ite_eq_right member]
  dsimp only [B] at whole
  simpa only [whole] using raw

end
end Boltzmann.Molecule
