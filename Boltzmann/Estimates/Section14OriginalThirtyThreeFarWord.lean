module

public import Boltzmann.Estimates.Section14OriginalThirtyThreeEndGaussian

/-!
# Actual far33A factors multiply in the original terminal order

Choose the same genuine actual33A sources before beta and all far tests.
Earlier complete original Gaussian/far factors remain fixed during later
native substitution. Reverse integration gives one epsilon gain per
selected actual33A terminal at every inherited copied boundary.
Consumer: the far33A factor word used in14.28/P6.1/Theorem1.
The physical mixed fixed-child source identification is still separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14OriginalThirtyThreeFarWord
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality
open Section14TerminalTest Section14SelectedNativeIntegration Section14OriginalThirtyThreeEndGaussian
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


/-- The actual undamped Gaussian/far product has one original gain per
selected33A, on native kernels chosen before beta and all far masks. -/
theorem terminal_original_thirtyThree_far_ordered_product
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (parts : Finset (TerminalComponent tree))
    (shape : ∀ terminal ∈ parts,
      (terminalData tree terminal).incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (regular : ∀ terminal ∈ parts, (terminalData tree terminal).incidence.IsRegular) :
    ∃ (order : List ↥parts), order.Nodup ∧ (∀ i, i ∈ order) ∧
      order.Pairwise (fun i j => terminalEquivFin tree i.val < terminalEquivFin tree j.val) ∧
      order.length = parts.card ∧
    ∃ (F G : (i : ↥parts) → (terminalData tree i.val).incidence.Atom)
      (firstPort secondPort : (i : ↥parts) → (terminalData tree i.val).incidence.Port),
      (∀ i, F i ≠ G i ∧
        (∀ atom : (terminalData tree i.val).incidence.Atom, atom = F i ∨ atom = G i) ∧
        (terminalData tree i.val).incidence.portAtom (firstPort i) = F i ∧
        (terminalData tree i.val).incidence.portAtom (secondPort i) = G i ∧
        (terminalData tree i.val).incidence.edgeForm ((terminalData tree i.val).incidence.portEdge (firstPort i)) = .nonemptyEnd .fixed ∧
        (terminalData tree i.val).incidence.edgeForm ((terminalData tree i.val).incidence.portEdge (secondPort i)) = .nonemptyEnd .fixed ∧
        (terminalData tree i.val).incidence.portEdge (firstPort i) ≠ (terminalData tree i.val).incidence.portEdge (secondPort i)) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∀ (p : (i : ↥parts) → (terminalData tree i.val).incidence.Definition73AtomBranchPresentationFamily)
          (schedule : (i : ↥parts) → (terminalData tree i.val).incidence.Definition73AtomLinearization),
        ∃ source : (i : ↥parts) → Kernel
          (Definition73FixedPhaseConfiguration d (terminalData tree i.val).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree i.val).incidence),
          (∀ i, IsSFiniteKernel (source i)) ∧
          (∀ i, ∀ T : Definition73FixedPhaseConfiguration d (terminalData tree i.val).incidence ×
              Definition73AllEdgeRealAssociatedVariables d (terminalData tree i.val).incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d (terminalData tree i.val).incidence state.1, state)
                ∂(schedule i).definition73ScheduledRegularJointMeasure (p i) epsilon) =
                ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source i fixed ∂volume) ∧
          (∀ i fixed, ∀ᵐ state ∂source i fixed,
            definition73RestrictFixedPhase d (terminalData tree i.val).incidence state.1 = fixed ∧
              ∀ atom : (terminalData tree i.val).incidence.Atom,
                state ∈ (p i atom).definition73RegularContactStateSet epsilon) ∧
          ∀ (tau : PositiveLayerWidth),
            (∀ i : ↥parts, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
              d (terminalData tree i.val).layers.bounds.ellHi (tau.1 : ℝ)) →
            ∀ (beta : ℝ), 0 ≤ beta → ∀ (upsilon : ℝ), (0 < upsilon ∧ upsilon < 1 / 3) →
            ∀ (Cv radius : ℝ) (centers : (i : ↥parts) → (terminalData tree i.val).incidence.Edge → Position d),
              let factors := fun i : ↥parts => fun state =>
                Section14SupportedCausalNormal.envelope tree d i.val (p i) tau epsilon beta state *
                  Section14CausalFarEnvelope.envelope tree d i.val tau (centers i) radius (|Real.log epsilon| ^ Cv)
                    epsilon upsilon (F i) (G i) (firstPort i) (secondPort i) state
              let Q := fun state => (order.map (fun i => ENNReal.ofReal |factors i state|)).prod
              let bound := epsilon ^ upsilon * |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                orderedIntegral tree d (fun i : ↥parts => i.val) epsilon source fixed order Q inputs ≤
                  (ENNReal.ofReal bound) ^ parts.card := by
  let rank := fun i : ↥parts => (terminalEquivFin tree i.val).val
  have injective : Function.Injective rank := by
    intro i j same
    apply Subtype.ext
    apply (terminalEquivFin tree).injective
    exact Fin.ext same
  obtain ⟨order, nodup, covers, ordered, length⟩ := ordered_enumeration rank injective
  have cardinal : Fintype.card ↥parts = parts.card := Fintype.card_coe _
  have lengthParts := length.trans cardinal
  refine ⟨order, nodup, covers, ordered, lengthParts, ?_⟩
  choose F G firstPort secondPort different exhaustive firstAtom secondAtom firstFixed secondFixed
    fixedDifferent fixedShape factories using fun i : ↥parts =>
      terminal_thirtyThree_original_gaussian_normal_and_far_gain tree i.val (shape i.val i.property) (regular i.val i.property)
  refine ⟨F, G, firstPort, secondPort,
    (fun i => ⟨different i, exhaustive i, firstAtom i, secondAtom i, firstFixed i, secondFixed i, fixedDifferent i⟩), ?_⟩
  intro d dimension epsilon positive p schedule
  choose source sfinite joint contact normal gain using fun i : ↥parts =>
    factories i d dimension epsilon positive (p i) (schedule i)
  refine ⟨source, sfinite, joint, contact, ?_⟩
  intro tau small beta betaNonnegative upsilon range Cv radius centers factors Q bound fixed inputs
  let E := fun (i : ↥parts) (value : Inputs tree d) => ENNReal.ofReal |factors i (originalState tree d fixed value)|
  let mu := fun (i : ↥parts) (value : Inputs tree d) => source i (terminalFixedParameters tree d fixed value i.val)
  let replace := fun (i : ↥parts) (value : Inputs tree d) => update tree d value i.val
  let a := fun i : ↥parts => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree i.val).incidence epsilon)
  let coefficient := fun _ : ↥parts => ENNReal.ofReal bound
  have causal : ∀ i j, rank i < rank j → ∀ value state, E i (replace j value state) = E i value := by
    intro i j before value state
    have normalSame := Section14SupportedCausalNormal.envelope_reassemble_later tree d i.val j.val before (p i)
      tau epsilon beta fixed value state (currentState tree d fixed value j.val)
    have farSame := Section14CausalFarEnvelope.envelope_reassemble_later tree d i.val tau (centers i) radius
      (|Real.log epsilon| ^ Cv) epsilon upsilon (F i) (G i) (firstPort i) (secondPort i) j.val before fixed value
      state (currentState tree d fixed value j.val)
    change ENNReal.ofReal |factors i (reassemble tree d fixed value j.val state)| = _
    dsimp only [factors]
    rw [normalSame, farSame, reassemble_currentState]
  have stepGain : ∀ i value, a i * (∫⁻ state, E i (replace i value state) ∂mu i value) ≤ coefficient i := by
    intro i value
    have result := gain i tau (small i) beta betaNonnegative upsilon range Cv radius (centers i) fixed value
    simpa only [a, E, replace, mu, coefficient, factors, originalState_update] using result.2.1
  have result := ordered_fold_le rank mu replace a E (fun _ _ => ENNReal.ofReal_ne_top) causal coefficient
    (fun _ => ENNReal.ofReal_ne_top) stepGain order ordered
    (fun value => Q (originalState tree d fixed value)) 1 ENNReal.one_ne_top
    (fun value => by simp only [Q, E, one_mul]; exact le_refl _) inputs
  change order.foldr (foldStep mu replace a) (fun value => Q (originalState tree d fixed value)) inputs ≤ _
  have coefficientProduct : (order.map coefficient).prod = (ENNReal.ofReal bound) ^ parts.card := by
    have constantProduct (items : List ↥parts) :
        (items.map (fun _ => ENNReal.ofReal bound)).prod = (ENNReal.ofReal bound) ^ items.length := by
      induction items with
      | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
      | cons i rest ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
          ac_rfl
    simpa only [coefficient, lengthParts] using constantProduct order
  simpa only [one_mul, coefficientProduct] using result

end
end Boltzmann.Molecule.Section14OriginalThirtyThreeFarWord
