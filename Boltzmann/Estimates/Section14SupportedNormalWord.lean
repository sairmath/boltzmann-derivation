module

public import Boltzmann.Estimates.Section14SupportedCausalNormal

/-!
# The actual supported normal Two/Three word keeps each Three time factor

The literal supported1191 factors use independently selected genuine
native sources at their actual copied boundaries. Reverse integration
retains earlier factors and the individual coefficient of each step:
Two costs1 and ordinary Three costs tau*GaussianMass(beta/8). No maximum
with1 loses a time power. The complete literal factor product is the test;
no target bound/allocation/source identity is assumed. Consumer: the
normal-factor part of14.28/P6.1 and its all-normal branch. Identifying the
word with the physical source and mixed33A Gaussian payment remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14SupportedNormalWord
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open Section14TerminalTest Section14SelectedNativeIntegration Section14SupportedCausalNormal
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private def foldStep {I X : Type*} {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (mu : (i : I) → X → Measure (Y i)) (replace : (i : I) → X → Y i → X)
    (a : I → ℝ≥0∞) (i : I) (F : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  a i * ∫⁻ y, F (replace i x y) ∂mu i x

private theorem list_product_finite {I X : Type*} (E : I → X → ℝ≥0∞)
    (finite : ∀ i x, E i x ≠ ⊤) (order : List I) (x : X) :
    (order.map (fun i => E i x)).prod ≠ ⊤ := by
  induction order with
  | nil => simp only [List.map_nil, List.prod_nil, ne_eq, ENNReal.one_ne_top, not_false_eq_true]
  | cons i order ih =>
    exact ENNReal.mul_ne_top (finite i x) ih

private theorem ordered_fold_le {I X : Type*} {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (rank : I → ℕ) (mu : (i : I) → X → Measure (Y i))
    (replace : (i : I) → X → Y i → X) (a : I → ℝ≥0∞)
    (E : I → X → ℝ≥0∞) (finite : ∀ i x, E i x ≠ ⊤)
    (causal : ∀ i j, rank i < rank j → ∀ x y, E i (replace j x y) = E i x)
    (B : I → ℝ≥0∞) (finiteB : ∀ i, B i ≠ ⊤)
    (gain : ∀ i x, a i * (∫⁻ y, E i (replace i x y) ∂mu i x) ≤ B i)
    (order : List I) :
    order.Pairwise (fun i j => rank i < rank j) →
      ∀ (F : X → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ⊤ →
        (∀ x, F x ≤ C * (order.map (fun i => E i x)).prod) →
        ∀ x, order.foldr (foldStep mu replace a) F x ≤ C * (order.map B).prod := by
  induction order using List.reverseRecOn with
  | nil =>
    intro _ F C _ dominates x
    simpa only [List.foldr_nil, List.map_nil, List.prod_nil, mul_one]
      using dominates x
  | append_singleton order i ih =>
    intro ordered F C finiteC dominates x
    have previous := (List.pairwise_append.mp ordered).1
    have before : ∀ j ∈ order, rank j < rank i := by
      intro j member
      exact (List.pairwise_append.mp ordered).2.2 j member i (List.mem_singleton_self i)
    have innerBound (value : X) :
        foldStep mu replace a i F value ≤ (C * B i) * (order.map (fun j => E j value)).prod := by
      let earlier := (order.map (fun j => E j value)).prod
      have finiteEarlier : earlier ≠ ⊤ := list_product_finite E finite order value
      have unchanged (y : Y i) : (order.map (fun j => E j (replace i value y))).prod = earlier := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro j member
        exact causal j i (before j member) value y
      change a i * (∫⁻ y, F (replace i value y) ∂mu i value) ≤ _
      calc
        _ ≤ a i * (∫⁻ y, (C * earlier) * E i (replace i value y) ∂mu i value) := by
          apply mul_le_mul_right
          apply lintegral_mono
          intro y
          have bounded := dominates (replace i value y)
          simpa only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, unchanged, mul_assoc] using bounded
        _ = (C * earlier) * (a i * ∫⁻ y, E i (replace i value y) ∂mu i value) := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top finiteC finiteEarlier)]
          ac_rfl
        _ ≤ (C * earlier) * B i := mul_le_mul_right (gain i value) _
        _ = (C * B i) * earlier := by ac_rfl
    have result := ih previous (foldStep mu replace a i F) (C * B i)
      (ENNReal.mul_ne_top finiteC (finiteB i)) innerBound x
    calc
      _ = order.foldr (foldStep mu replace a) (foldStep mu replace a i F) x := by
        simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
      _ ≤ (C * B i) * (order.map B).prod := result
      _ = C * ((order ++ [i]).map B).prod := by
        simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        ac_rfl

private theorem ordered_enumeration {I : Type*} [Fintype I]
    (rank : I → ℕ) (injective : Function.Injective rank) :
    ∃ order : List I, order.Nodup ∧ (∀ i, i ∈ order) ∧
      order.Pairwise (fun i j => rank i < rank j) ∧ order.length = Fintype.card I := by
  letI : LinearOrder I := LinearOrder.lift' rank injective
  refine ⟨Finset.univ.sort (· ≤ ·), Finset.sort_nodup _ _, ?_, ?_, ?_⟩
  · intro i
    exact (Finset.mem_sort _).mpr (Finset.mem_univ i)
  · exact (Finset.sortedLT_sort (Finset.univ : Finset I)).pairwise
  · rw [Finset.length_sort, Finset.card_univ]


private theorem normal_factory {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (normal two : Finset (TerminalComponent tree))
    (twoShape : ∀ terminal ∈ normal, terminal ∈ two →
      (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ)
    (threeShape : ∀ terminal ∈ normal, terminal ∉ two →
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (i : ↥normal) :
    ∃ p : (terminalData tree i.val).incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d (terminalData tree i.val).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree i.val).incidence),
          IsSFiniteKernel source ∧
          (∀ T : Definition73FixedPhaseConfiguration d (terminalData tree i.val).incidence ×
              Definition73AllEdgeRealAssociatedVariables d (terminalData tree i.val).incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d (terminalData tree i.val).incidence state.1, state)
                ∂((terminalWellFormed tree i.val).parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure p epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          (∀ fixed, ∀ᵐ state ∂source fixed,
            definition73RestrictFixedPhase d (terminalData tree i.val).incidence state.1 = fixed) ∧
          ∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 < beta →
            ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree i.val).incidence epsilon) *
                (∫⁻ state, ENNReal.ofReal |envelope tree d i.val p tau epsilon beta
                  (reassemble tree d fixed inputs i.val state)|
                  ∂source (terminalFixedParameters tree d fixed inputs i.val)) ≤
                if i.val ∈ two then 1 else ENNReal.ofReal (tau.1 : ℝ) * Estimates.collisionLocalizationMass (beta / 8) d := by
  by_cases atTwo : i.val ∈ two
  · obtain ⟨one, p, factory⟩ := terminal_two_supported_causal_normal tree i.val (twoShape i.val i.property atTwo)
    refine ⟨p, ?_⟩
    intro d dimension epsilon positive
    obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
    refine ⟨source, sfinite, joint, readback, ?_⟩
    intro tau beta _ fixed inputs
    simpa only [atTwo, ite_true] using (bound tau beta fixed inputs).2.2.1
  · obtain ⟨one, side, p, factory⟩ := terminal_three_supported_causal_normal tree i.val (threeShape i.val i.property atTwo)
    refine ⟨p, ?_⟩
    intro d dimension epsilon positive
    obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
    refine ⟨source, sfinite, joint, readback, ?_⟩
    intro tau beta betaPositive fixed inputs
    simpa only [atTwo, ite_false] using (bound tau beta betaPositive fixed inputs).2.2.1

/-- Actual Two/Three sources integrate their SAME complete supported
normal-factor word with exact per-component coefficients at every boundary. -/
theorem terminal_supported_normal_ordered_product
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (normal two : Finset (TerminalComponent tree))
    (twoShape : ∀ terminal ∈ normal, terminal ∈ two →
      (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ)
    (threeShape : ∀ terminal ∈ normal, terminal ∉ two →
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ (order : List ↥normal), order.Nodup ∧ (∀ i, i ∈ order) ∧
      order.Pairwise (fun i j => terminalEquivFin tree i.val < terminalEquivFin tree j.val) ∧
      order.length = normal.card ∧
    ∃ p : (i : ↥normal) → (terminalData tree i.val).incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : (i : ↥normal) → Kernel
          (Definition73FixedPhaseConfiguration d (terminalData tree i.val).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree i.val).incidence),
          (∀ i, IsSFiniteKernel (source i)) ∧
          (∀ i, ∀ T : Definition73FixedPhaseConfiguration d (terminalData tree i.val).incidence ×
              Definition73AllEdgeRealAssociatedVariables d (terminalData tree i.val).incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d (terminalData tree i.val).incidence state.1, state)
                ∂((terminalWellFormed tree i.val).parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure (p i) epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source i fixed ∂volume) ∧
          (∀ i fixed, ∀ᵐ state ∂source i fixed,
            definition73RestrictFixedPhase d (terminalData tree i.val).incidence state.1 = fixed) ∧
          ∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 < beta →
            let factors := fun i : ↥normal => envelope tree d i.val (p i) tau epsilon beta
            let Q := fun state => (order.map (fun i => ENNReal.ofReal |factors i state|)).prod
            let coefficient := fun i : ↥normal => if i.val ∈ two then (1 : ℝ≥0∞)
              else ENNReal.ofReal (tau.1 : ℝ) * Estimates.collisionLocalizationMass (beta / 8) d
            ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
              orderedIntegral tree d (fun i : ↥normal => i.val) epsilon source fixed order Q inputs ≤
                (order.map coefficient).prod := by
  let rank := fun i : ↥normal => (terminalEquivFin tree i.val).val
  have injective : Function.Injective rank := by
    intro i j same
    apply Subtype.ext
    apply (terminalEquivFin tree).injective
    exact Fin.ext same
  obtain ⟨order, nodup, covers, ordered, length⟩ := ordered_enumeration rank injective
  have cardinal : Fintype.card ↥normal = normal.card := Fintype.card_coe _
  refine ⟨order, nodup, covers, ordered, length.trans cardinal, ?_⟩
  choose p factories using normal_factory tree normal two twoShape threeShape
  refine ⟨p, ?_⟩
  intro d dimension epsilon positive
  choose source sfinite joint readback bound using fun i : ↥normal => factories i d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau beta betaPositive factors Q coefficient fixed inputs
  let E := fun (i : ↥normal) (value : Inputs tree d) =>
    ENNReal.ofReal |factors i (originalState tree d fixed value)|
  let mu := fun (i : ↥normal) (value : Inputs tree d) =>
    source i (terminalFixedParameters tree d fixed value i.val)
  let replace := fun (i : ↥normal) (value : Inputs tree d) => update tree d value i.val
  let a := fun i : ↥normal => ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d (terminalData tree i.val).incidence epsilon)
  have finiteCoefficient : ∀ i : ↥normal, coefficient i ≠ ⊤ := by
    intro i
    dsimp only [coefficient]
    split_ifs
    · exact ENNReal.one_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Estimates.collisionLocalizationMass_ne_top (div_pos betaPositive (by norm_num)))
  have causal : ∀ i j, rank i < rank j → ∀ value state, E i (replace j value state) = E i value := by
    intro i j before value state
    change ENNReal.ofReal |factors i (reassemble tree d fixed value j.val state)| = _
    have same := envelope_reassemble_later tree d i.val j.val before (p i) tau epsilon beta fixed value state
      (currentState tree d fixed value j.val)
    rw [show factors i (reassemble tree d fixed value j.val state) =
      factors i (reassemble tree d fixed value j.val (currentState tree d fixed value j.val)) from same,
      reassemble_currentState]
  have gain : ∀ i value, a i * (∫⁻ state, E i (replace i value state) ∂mu i value) ≤ coefficient i := by
    intro i value
    simpa only [a, E, replace, mu, coefficient, factors, originalState_update]
      using bound i tau beta betaPositive fixed value
  have result := ordered_fold_le rank mu replace a E (fun _ _ => ENNReal.ofReal_ne_top)
    causal coefficient finiteCoefficient gain order ordered
    (fun value => Q (originalState tree d fixed value)) 1 ENNReal.one_ne_top
    (fun value => by simp only [Q, E, one_mul]; exact le_refl _) inputs
  change order.foldr (foldStep mu replace a) (fun value => Q (originalState tree d fixed value)) inputs ≤ _
  simpa only [one_mul] using result

end
end Boltzmann.Molecule.Section14SupportedNormalWord
