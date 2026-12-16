module

public import Boltzmann.Estimates.Section14ThreeGaussianCausalNormal
public import Boltzmann.Molecule.Section14SelectedNativeIntegration

/-!
# Actual ordered integration of the normal Three Gaussian factors

Use the independently selected normal Three native sources at the SAME
actual terminals and their actual copied boundaries. Reverse induction
retains each earlier Gaussian factor while integrating a later one. Its
coefficient is (tau times sphere/Gaussian mass) per normal Three, without
per-Three logarithmic loss. Consumer: the ordinary factors in (14.28)/P6.1.
The complete original test remains inside the dependent word. Identifying
that word with the physical ancestor source and obtaining the global
original-q factor allocation remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14TerminalTest
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality Section14SelectedNativeIntegration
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
    (B : ℝ≥0∞) (finiteB : B ≠ ⊤)
    (gain : ∀ i x, a i * (∫⁻ y, E i (replace i x y) ∂mu i x) ≤ B)
    (order : List I) :
    order.Pairwise (fun i j => rank i < rank j) →
      ∀ (F : X → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ⊤ →
        (∀ x, F x ≤ C * (order.map (fun i => E i x)).prod) →
        ∀ x, order.foldr (foldStep mu replace a) F x ≤ C * B ^ order.length := by
  induction order using List.reverseRecOn with
  | nil =>
    intro _ F C _ dominates x
    simpa only [List.foldr_nil, List.map_nil, List.prod_nil, List.length_nil, pow_zero, mul_one]
      using dominates x
  | append_singleton order i ih =>
    intro ordered F C finiteC dominates x
    have previous := (List.pairwise_append.mp ordered).1
    have before : ∀ j ∈ order, rank j < rank i := by
      intro j member
      exact (List.pairwise_append.mp ordered).2.2 j member i (List.mem_singleton_self i)
    have innerBound (value : X) :
        foldStep mu replace a i F value ≤ (C * B) * (order.map (fun j => E j value)).prod := by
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
        _ ≤ (C * earlier) * B := mul_le_mul_right (gain i value) _
        _ = (C * B) * earlier := by ac_rfl
    have result := ih previous (foldStep mu replace a i F) (C * B)
      (ENNReal.mul_ne_top finiteC finiteB) innerBound x
    calc
      _ = order.foldr (foldStep mu replace a) (foldStep mu replace a i F) x := by
        simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
      _ ≤ (C * B) * B ^ order.length := result
      _ = C * B ^ (order ++ [i]).length := by
        rw [List.length_append, List.length_singleton, pow_succ]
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

/-- Genuine ordered integration of a specified finite family of actual
normal Three terminals. The original test's factor allocation is displayed
explicitly; no physical-source equality is introduced as a premise. -/
theorem terminal_normal_three_ordered_product
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (normal : Finset (TerminalComponent tree))
    (shapes : ∀ terminal ∈ normal,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ (order : List ↥normal), order.Nodup ∧ (∀ i, i ∈ order) ∧
      order.Pairwise (fun i j => terminalEquivFin tree i.val < terminalEquivFin tree j.val) ∧
      order.length = normal.card ∧
    ∃ (one : ∀ i : ↥normal, (terminalData tree i.val).incidence.atomCount = 1)
      (side : ↥normal → Side)
      (presentations : (i : ↥normal) →
        (terminalData tree i.val).incidence.Definition73AtomBranchPresentationFamily),
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∃ source : (i : ↥normal) → Kernel
        (Definition73FixedPhaseConfiguration d (terminalData tree i.val).incidence)
        (Definition73AllEdgeRealAssociatedVariables d (terminalData tree i.val).incidence),
        (∀ i, IsSFiniteKernel (source i)) ∧
        (∀ i, ∀ T : Definition73FixedPhaseConfiguration d (terminalData tree i.val).incidence ×
            Definition73AllEdgeRealAssociatedVariables d (terminalData tree i.val).incidence → ℝ≥0∞,
          Measurable T →
            (∫⁻ state, T (definition73RestrictFixedPhase d (terminalData tree i.val).incidence state.1, state)
              ∂((terminalWellFormed tree i.val).parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure (presentations i) epsilon) =
              ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source i fixed ∂volume) ∧
        (∀ i fixed, ∀ᵐ state ∂source i fixed,
          definition73RestrictFixedPhase d (terminalData tree i.val).incidence state.1 = fixed) ∧
        ∀ (tau : PositiveLayerWidth) (gamma : ℝ), 0 < gamma →
          let atom := fun i : ↥normal =>
            ((terminalWellFormed tree i.val).parentAcyclic.definition73AtomLinearization).atomAt
              (Fin.cast (one i).symm (0 : Fin 1))
          let factors := fun i : ↥normal => Section14ThreeGaussianEnvelope.envelope
            tree d i.val (atom i) (side i) (presentations i) tau gamma
          ∀ (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
            (C : ℝ≥0∞), C ≠ ⊤ →
            (∀ state, Q state ≤ C * (order.map (fun i => ENNReal.ofReal |factors i state|)).prod) →
            ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
              orderedIntegral tree d (fun i : ↥normal => i.val) epsilon source fixed order Q inputs ≤
                C * (ENNReal.ofReal (tau.1 : ℝ) * Estimates.collisionLocalizationMass gamma d) ^ normal.card := by
  let rank := fun i : ↥normal => (terminalEquivFin tree i.val).val
  have injective : Function.Injective rank := by
    intro i j same
    exact Subtype.ext ((terminalEquivFin tree).injective (Fin.ext same))
  obtain ⟨order, nodup, covers, ordered, length⟩ := ordered_enumeration rank injective
  have cardinal : Fintype.card ↥normal = normal.card := Fintype.card_coe _
  refine ⟨order, nodup, covers, ordered, length.trans cardinal, ?_⟩
  choose one side presentations factories using fun i : ↥normal =>
    exists_terminal_three_gaussian_causal_normal tree i.val (shapes i.val i.property)
  refine ⟨one, side, presentations, ?_⟩
  intro d dimension epsilon positive
  choose source sfinite joint readback bound using fun i : ↥normal => factories i d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau gamma gammaPositive atom factors Q C finiteC allocation fixed inputs
  let E := fun (i : ↥normal) (value : Inputs tree d) =>
    ENNReal.ofReal |factors i (originalState tree d fixed value)|
  let mu := fun (i : ↥normal) (value : Inputs tree d) =>
    source i (terminalFixedParameters tree d fixed value i.val)
  let replace := fun (i : ↥normal) (value : Inputs tree d) => update tree d value i.val
  let a := fun i : ↥normal => ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d (terminalData tree i.val).incidence epsilon)
  let B := ENNReal.ofReal (tau.1 : ℝ) * Estimates.collisionLocalizationMass gamma d
  have finiteB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Estimates.collisionLocalizationMass_ne_top gammaPositive)
  have causal : ∀ i j, rank i < rank j → ∀ value state,
      E i (replace j value state) = E i value := by
    intro i j before value state
    change ENNReal.ofReal |factors i (reassemble tree d fixed value j.val state)| = _
    have same := Section14ThreeGaussianEnvelope.envelope_reassemble_later tree d i.val
      (atom i) (side i) (presentations i) tau gamma j.val before fixed value state
      (currentState tree d fixed value j.val)
    rw [show factors i (reassemble tree d fixed value j.val state) =
      factors i (reassemble tree d fixed value j.val (currentState tree d fixed value j.val)) from same,
      reassemble_currentState]
  have gain : ∀ i value, a i * (∫⁻ state, E i (replace i value state) ∂mu i value) ≤ B := by
    intro i value
    simpa only [a, E, replace, mu, B, factors, atom, originalState_update] using
      (bound i tau gamma gammaPositive fixed value).2.1
  have dominated : ∀ value : Inputs tree d,
      Q (originalState tree d fixed value) ≤ C * (order.map (fun i => E i value)).prod :=
    fun value => allocation (originalState tree d fixed value)
  have result := ordered_fold_le rank mu replace a E (fun _ _ => ENNReal.ofReal_ne_top)
    causal B finiteB gain order ordered
    (fun value => Q (originalState tree d fixed value)) C finiteC dominated inputs
  change order.foldr (foldStep mu replace a) (fun value => Q (originalState tree d fixed value)) inputs ≤ _
  simpa only [B, length, cardinal] using result

end
end Boltzmann.Molecule.Section14TerminalTest
