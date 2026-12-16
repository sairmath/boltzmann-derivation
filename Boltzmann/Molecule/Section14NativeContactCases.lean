module

public import Boltzmann.Molecule.Section14RootSegmentOriginalInput
public import Boltzmann.Molecule.Definition73FixedTopContactSupport
public import Boltzmann.Molecule.Cutting.Prop122FourTree

/-!
# Actual copied contact support and the Choice 2 near/far integrals

The existing good certificates are on the image of the original contact
set under Point 4's literal state copy. Recover-after-copy identifies that
image by measurable equations. Every actual native fixed-root measure is
supported there. The finite near/far partition therefore decomposes the
actual integral exactly, including zero and infinite values.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical MeasureTheory RetainedFixedTopDisintegration RawIncidence
open scoped ENNReal
noncomputable section

private theorem measurable_copied_contact {M : RawIncidence} {d : ℕ}
    (root : FixedTopEdge M) (original : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasurableSet (stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}) := by
  have image : stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon} =
      {state | stateCopy root (stateRecover root state) = state ∧
        ∀ atom, stateRecover root state ∈ (original atom).definition73RegularContactStateSet epsilon} := by
    ext state
    constructor
    · rintro ⟨before, contact, rfl⟩
      change stateCopy root (stateRecover root (stateCopy root before)) = stateCopy root before ∧ _
      rw [stateRecover_stateCopy]
      exact ⟨rfl, contact⟩
    · rintro ⟨same, contact⟩
      exact ⟨stateRecover root state, contact, same⟩
  rw [image, Set.ofPred_and]
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun ((measurable_stateCopy root d).comp (measurable_stateRecover root d)) measurable_id
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (original atom).measurableSet_definition73RegularContactStateSet epsilon |>.preimage (measurable_stateRecover root d)

private theorem measurable_near_far {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (edges : M.Edge × M.Edge) (j : Fin 2) :
    MeasurableSet (nearFarCases d M epsilon edges.1 edges.2 j) := by
  have distance : Measurable (fun state : Definition94Variables d M =>
      dist (state.1 edges.1).1 (state.1 edges.2).1) := by fun_prop
  fin_cases j
  · exact measurableSet_le distance measurable_const
  · exact measurableSet_lt measurable_const distance

/-- The actual native integral splits into exactly the jointly indexed
Choice 2 near/far tests on the copied original contact support. The same
functions work at every supplied original root tuple. -/
theorem native_contact_case_decomposition {M : RawIncidence} {d : ℕ}
    (root : FixedTopEdge M) (originalSchedule : M.Definition73AtomLinearization)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (original : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    {Q : Type} [Fintype Q] [DecidableEq Q]
    (pairs : Q → (incidence root).Edge × (incidence root).Edge)
    (q : Definition73AllEdgeRealAssociatedVariables d (incidence root) → ℝ≥0∞)
    (measurableQ : Measurable q) :
    let support := stateCopy root ''
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        ∀ atom, state ∈ (original atom).definition73RegularContactStateSet epsilon}
    ∃ qCase : (Q → Fin 2) → Definition73AllEdgeRealAssociatedVariables d (incidence root) → ℝ≥0∞,
      (∀ branch, Measurable (qCase branch)) ∧
      (∀ branch state, qCase branch state ≤ q state) ∧
      (∀ branch state, qCase branch state ≠ 0 → state ∈ support ∧
        ∀ index, state ∈ nearFarCases d (incidence root) epsilon (pairs index).1 (pairs index).2 (branch index)) ∧
      ∀ fixed : FixedTopPhase d M,
        (∫⁻ state, q state ∂retainedFixedTopKernel (schedule root originalSchedule)
          (incidence_linePathWellFormed root path acyclic) (presentations root original)
          epsilon (fun _ => fixed root)) =
        ∑ branch : Q → Fin 2,
          ∫⁻ state, qCase branch state ∂retainedFixedTopKernel (schedule root originalSchedule)
            (incidence_linePathWellFormed root path acyclic) (presentations root original)
            epsilon (fun _ => fixed root) := by
  intro support
  let region : (Q → Fin 2) → Set (Definition73AllEdgeRealAssociatedVariables d (incidence root)) :=
    fun branch => support ∩ {state | ∀ index,
      state ∈ nearFarCases d (incidence root) epsilon (pairs index).1 (pairs index).2 (branch index)}
  let qCase := fun branch => (region branch).indicator q
  have measurableRegion (branch) : MeasurableSet (region branch) := by
    apply (measurable_copied_contact root original epsilon).inter
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun index => measurable_near_far epsilon (pairs index) (branch index)
  have measurableCase (branch) : Measurable (qCase branch) := measurableQ.indicator (measurableRegion branch)
  have partition (state) (member : state ∈ support) : q state = ∑ branch, qCase branch state := by
    have unique (index : Q) := nearFarCases_wellFormed d (incidence root) epsilon
      (pairs index).1 (pairs index).2 state
    let chosen : Q → Fin 2 := fun index => (unique index).choose
    have occurs (index) : state ∈ nearFarCases d (incidence root) epsilon
        (pairs index).1 (pairs index).2 (chosen index) := (unique index).choose_spec.1
    have alone (branch : Q → Fin 2) (inRegion : state ∈ region branch) : branch = chosen := by
      funext index
      exact (unique index).choose_spec.2 (branch index) (inRegion.2 index)
    rw [Finset.sum_eq_single chosen]
    · exact (Set.indicator_of_mem (show state ∈ region chosen from ⟨member, occurs⟩) q).symm
    · intro branch _ different
      exact Set.indicator_of_notMem (fun inRegion => different (alone branch inRegion)) q
    · simp
  refine ⟨qCase, measurableCase, ?_, ?_, ?_⟩
  · intro branch state
    by_cases member : state ∈ region branch
    · exact (Set.indicator_of_mem member q).le
    · rw [show qCase branch state = 0 from Set.indicator_of_notMem member q]
      exact zero_le
  · intro branch state nonzero
    by_contra outside
    exact nonzero (Set.indicator_of_notMem (show state ∉ region branch from outside) q)
  · intro fixed
    have nativeContact : ∀ᵐ state ∂retainedFixedTopKernel (schedule root originalSchedule)
        (incidence_linePathWellFormed root path acyclic) (presentations root original)
        epsilon (fun _ => fixed root), state ∈ support := by
      rw [retainedFixedTopKernel_nativeComparison root originalSchedule path acyclic uniqueFixed original positive fixed]
      apply (ae_map_iff (measurable_stateCopy root d).aemeasurable (measurable_copied_contact root original epsilon)).mpr
      filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
        originalSchedule path original positive fixed] with state contact
      exact ⟨state, contact, rfl⟩
    calc
      _ = ∫⁻ state, ∑ branch, qCase branch state ∂retainedFixedTopKernel (schedule root originalSchedule)
          (incidence_linePathWellFormed root path acyclic) (presentations root original)
          epsilon (fun _ => fixed root) :=
        lintegral_congr_ae (nativeContact.mono fun state member => partition state member)
      _ = _ := lintegral_finsetSum _ (fun branch _ => measurableCase branch)

end
end Boltzmann.Molecule.Section14RootSegment
