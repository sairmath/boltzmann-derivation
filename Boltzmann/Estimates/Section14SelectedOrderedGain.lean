import Boltzmann.Molecule.Section14SelectedNativeIntegration
import Boltzmann.Estimates.Section14SelectedCausalGainFamily
import Boltzmann.Estimates.Section14PhysicalTerminalGainCount

/-!
# Genuine ordered integration of the actual selected native gain family

The reverse induction retains every earlier causal indicator and integrates
one later event using its genuine native bound. It gives a bound for the
selected dependent-kernel integral, with all unselected coordinates still
parameters. Identifying this operator with the corresponding part of the
whole ancestor source remains separate. Consumer: (14.28)/P6.1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical MeasureTheory ProbabilityTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality ActualTerminalAtomPartition ActualTerminalLocalLaws
open Section14TerminalTest Section14SelectedNativeIntegration
open scoped ENNReal BigOperators
noncomputable section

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

/-- The actual selected dependent native kernels have a genuine ordered
integral bound with the original physical recollision exponent. The order
is constructed from the SAME terminal ranks before all analytic inputs;
unselected terminal coordinates remain supplied parameters. -/
theorem physical_choice_two_selected_ordered_gain
    {parameters : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsTRepresentative parameters M)
    (hasAtom : Nonempty M.data.incidence.Atom) :
    let data := M.section14RegularizedData member.2.2.2.1
      (section14_exact_T_connected member) hasAtom member.2.2.1
    let wf := M.section14RegularizedData_wellFormed member.2.2.2.1
      (section14_exact_T_connected member) hasAtom member.2.2.1 (member.1.trans member.2.1.symm)
    let I := {cluster : M.data.ExactLayerCluster M.data.layers.bounds.top //
      0 < M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster}
    ∀ {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run)
      (T : data.incidence.proposition1217Tally), T.start = Finset.univ →
      T.steps = (List.ofFn fun i => (blocks i).steps).flatten →
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
      ∀ (index : I ↪ Fin n)
        (first second : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps),
        (∀ i, ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge (first i).port)
          (data.incidence.portEdge (second i).port)) →
      ∀ (pairs : (i : I) → Section14FirstPairWitness data.incidence (blocks (index i)).steps
          (first i).port (second i).port)
        (original : data.incidence.Definition73AtomBranchPresentationFamily),
      let tree := q1217ActualNativeCutSpine data wf (T.steps.map Prod.snd)
      let rho := (M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ : ℝ)
      ∃ refs : (i : I) → Section14FreeReference data.incidence (blocks (index i)).steps,
      ∀ branch : I → Fin 2,
        let chosen := fun i => terminalOfOriginalAtom tree
          (if branch i = 0 then (refs i).creator else (pairs i).firstAtom)
        Function.Injective chosen ∧ (Finset.univ.image chosen).card = Fintype.card I ∧
          rho / (10 * (parameters.recollisionCap : ℝ)) ≤ ((Finset.univ.image chosen).card : ℝ) ∧
      ∃ order : List I, order.Nodup ∧ (∀ i, i ∈ order) ∧
        order.Pairwise (fun i j => terminalEquivFin tree (chosen i) < terminalEquivFin tree (chosen j)) ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∃ (presentations : (i : I) → (terminalData tree (chosen i)).incidence.Definition73AtomBranchPresentationFamily)
        (source : (i : I) → Kernel
          (Definition73FixedPhaseConfiguration d (terminalData tree (chosen i)).incidence)
          (Definition73AllEdgeRealAssociatedVariables d (terminalData tree (chosen i)).incidence)),
      (∀ i : I,
        let target := terminalData tree (chosen i)
        let schedule := (terminalWellFormed tree (chosen i)).parentAcyclic.definition73AtomLinearization
        IsSFiniteKernel (source i) ∧
        (∀ test : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable test →
          (∫⁻ state, test (definition73RestrictFixedPhase d target.incidence state.1, state)
            ∂schedule.definition73ScheduledRegularJointMeasure (presentations i) epsilon) =
            ∫⁻ fixed, ∫⁻ state, test (fixed, state) ∂source i fixed ∂volume) ∧
        (∀ fixed, ∀ᵐ state ∂source i fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed)) ∧
      ∀ (tau : PositiveLayerWidth), epsilon ≤ Real.exp (-1) →
        epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
          (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
        (∀ i, epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d (terminalData tree (chosen i)).layers.bounds.ellHi (tau.1 : ℝ)) →
      ∀ (Cx Cv : ℝ) (centers : (i : I) → (terminalData tree (chosen i)).incidence.Edge → Position d)
        (q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ),
        Measurable q → (∀ state, 0 ≤ q state ∧ |q state| ≤ 1) →
        (∀ i state, q state ≠ 0 →
          let value := Section14CausalNearEnvelope.originalRead tree d (chosen i) state
          value.2 ∈ definition73RealAssociatedTimeDomain (terminalData tree (chosen i)).layers tau ∧
            ∀ edge, ‖(value.1 edge).1 - centers i edge‖ ≤ |Real.log epsilon| ^ Cx ∧
              ‖(value.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
        (∀ state, q state ≠ 0 → ∀ atom,
          state ∈ (original atom).definition73RegularContactStateSet epsilon) →
        (∀ i state, q state ≠ 0 → state ∈ nearFarCases d data.incidence epsilon
          (data.incidence.portEdge (first i).port) (data.incidence.portEdge (second i).port) (branch i)) →
      ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
        orderedIntegral tree d chosen epsilon source fixed order (fun state => ENNReal.ofReal |q state|) inputs ≤
          ENNReal.ofReal (epsilon ^ (initialLinkUpsilon d * rho / (10 * (parameters.recollisionCap : ℝ))) *
            |Real.log epsilon| ^ ((((d : ℝ) + 1) * max 0 Cv + 4) * Fintype.card I)) := by
  intro data wf I n blocks T start record shapes index first second notSame pairs original tree rho
  have regular := M.section14RegularizedData_isRegular member.2.2.2.1
    (section14_exact_T_connected member) hasAtom member.2.2.1
  obtain ⟨refs, family⟩ := exists_distinct_reference_causal_gain_family data wf regular blocks T start record
    shapes index first second notSame pairs original
  refine ⟨refs, ?_⟩
  intro branch chosen
  obtain ⟨distinct, cardinal, factory⟩ := family branch
  have counted := physical_choice_two_terminal_gain_count M member hasAtom blocks T start record shapes
    index refs (fun i => (first i).port) (fun i => (second i).port) pairs branch
  have rankInjective : Function.Injective (fun i : I => (terminalEquivFin tree (chosen i)).val) := by
    intro i j same
    exact distinct ((terminalEquivFin tree).injective (Fin.ext same))
  obtain ⟨order, nodup, covers, ordered, length⟩ := ordered_enumeration _ rankInjective
  refine ⟨distinct, cardinal, counted.2.2.1, order, nodup, covers, ordered, ?_⟩
  intro d dimension epsilon positive
  obtain ⟨presentations, source, law⟩ := factory d dimension epsilon positive
  refine ⟨presentations, source, fun i => ⟨(law i).1, (law i).2.1, (law i).2.2.1⟩, ?_⟩
  intro tau smallLog smallNear smallFar Cx Cv centers q measurableQ bounded support contacts cases fixed inputs
  choose envelope _measurable binary dominates causal gains using fun i =>
    (law i).2.2.2 tau smallLog smallNear (smallFar i) Cx Cv (centers i) q measurableQ bounded
      (fun state nonzero => by
        simpa only [Section14CausalNearEnvelope.originalRead] using support i state nonzero)
      contacts (cases i)
  let E : I → Inputs tree d → ℝ≥0∞ := fun i value =>
    ENNReal.ofReal |envelope i (originalState tree d fixed value)|
  let rank : I → ℕ := fun i => (terminalEquivFin tree (chosen i)).val
  let mu := fun (i : I) (value : Inputs tree d) =>
    source i (terminalFixedParameters tree d fixed value (chosen i))
  let replace := fun (i : I) (value : Inputs tree d) => update tree d value (chosen i)
  let a := fun i : I => ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d (terminalData tree (chosen i)).incidence epsilon)
  let exponent : ℝ := ((d : ℝ) + 1) * max 0 Cv + 4
  let B := ENNReal.ofReal (epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ exponent)
  have preserves : ∀ i j, rank i < rank j → ∀ value state,
      E i (replace j value state) = E i value := by
    intro i j before value state
    change ENNReal.ofReal |envelope i (reassemble tree d fixed value (chosen j) state)| = _
    rw [causal i (chosen j) before fixed value state (currentState tree d fixed value (chosen j)),
      reassemble_currentState]
  have nativeGain : ∀ i value, a i * (∫⁻ state, E i (replace i value state) ∂mu i value) ≤ B := by
    intro i value
    exact (gains i fixed value).2.2
  have wholeBound : ∀ value : Inputs tree d,
      ENNReal.ofReal |q (originalState tree d fixed value)| ≤
        1 * (order.map (fun i => E i value)).prod := by
    intro value
    by_cases zero : q (originalState tree d fixed value) = 0
    · simp only [zero, abs_zero, ENNReal.ofReal_zero, zero_le]
    · have ones (i : I) : E i value = 1 := by
        have one : envelope i (originalState tree d fixed value) = 1 := by
          rcases binary i (originalState tree d fixed value) with vanished | one
          · have leZero := (dominates i (originalState tree d fixed value)).trans_eq vanished
            exact False.elim (zero (abs_eq_zero.mp (le_antisymm leZero (abs_nonneg _))))
          · exact one
        simp only [E, one, abs_one, ENNReal.ofReal_one]
      have product : (order.map (fun i => E i value)).prod = 1 := by
        apply List.prod_eq_one
        intro factor member
        obtain ⟨i, _member, same⟩ := List.mem_map.mp member
        exact same ▸ ones i
      rw [product, mul_one]
      exact ENNReal.ofReal_le_one.mpr (bounded _).2
  have integrated := ordered_fold_le rank mu replace a E (fun _ _ => ENNReal.ofReal_ne_top)
    preserves B ENNReal.ofReal_ne_top nativeGain order ordered
    (fun value => ENNReal.ofReal |q (originalState tree d fixed value)|) 1 ENNReal.one_ne_top wholeBound inputs
  have small : epsilon ≤ 1 := smallLog.trans (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
  have epsilonProduct := counted.2.2.2 d dimension epsilon positive small
  rw [Finset.prod_const, cardinal] at epsilonProduct
  have nonnegative : 0 ≤ epsilon ^ initialLinkUpsilon d * |Real.log epsilon| ^ exponent :=
    mul_nonneg (Real.rpow_nonneg positive.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ B ^ order.length := by
      change order.foldr (foldStep mu replace a)
        (fun value => ENNReal.ofReal |q (originalState tree d fixed value)|) inputs ≤ _
      simpa only [one_mul] using integrated
    _ = ENNReal.ofReal ((epsilon ^ initialLinkUpsilon d) ^ Fintype.card I *
        |Real.log epsilon| ^ (exponent * Fintype.card I)) := by
      dsimp only [B]
      rw [length, ← ENNReal.ofReal_pow nonnegative, mul_pow, ← Real.rpow_mul_natCast (abs_nonneg _) exponent]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right epsilonProduct (Real.rpow_nonneg (abs_nonneg _) _))

end
end Boltzmann.Molecule.Section14ClusterPieces
