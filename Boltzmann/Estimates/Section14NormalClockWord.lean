module

public import Boltzmann.Estimates.Section14ThreeClockGaussian
public import Boltzmann.Molecule.Section14TerminalWitnessReadback
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# The supported normal word retains all its original Three clocks

The actual Two and clock-preserving Three factories are chosen before
the test. Reverse integration retains the entire measurable clock test,
including its original parent constraints. Two clocks are projected out;
each Three contributes its Gaussian mass and one Lebesgue coordinate.
Consumer: the original projected-clock budget in14.28/P6.1. Identification
with the physical source and mixed33A boundary payment are still separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14NormalClockWord
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality ActualTerminalCoordinateChart
open Section14TerminalTest Section14SelectedNativeIntegration Section14CausalNearEnvelope
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private def foldStep {I X : Type*} {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (mu : (i : I) → X → Measure (Y i)) (replace : (i : I) → X → Y i → X)
    (a : I → ℝ≥0∞) (i : I) (F : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  a i * ∫⁻ y, F (replace i x y) ∂mu i x

private theorem product_finite {I X : Type*} (E : I → X → ℝ≥0∞)
    (finite : ∀ i x, E i x ≠ ⊤) (order : List I) (x : X) :
    (order.map (fun i => E i x)).prod ≠ ⊤ := by
  induction order with
  | nil => exact ENNReal.one_ne_top
  | cons i rest ih => exact ENNReal.mul_ne_top (finite i x) ih

private theorem depends_marginal {I : Type*} [DecidableEq I]
    (S A : Finset I) (G : (I → ℝ) → ℝ≥0∞) (depends : DependsOn G A) :
    DependsOn (lmarginal (fun _ : I => (volume : Measure ℝ)) S G) A := by
  intro first second same
  unfold lmarginal
  apply lintegral_congr
  intro value
  apply depends
  intro i member
  by_cases inside : i ∈ S
  · simp only [Function.updateFinset, inside, dite_true]
  · simp only [Function.updateFinset, inside, dite_false]
    exact same i member

private theorem depends_update {I : Type*} [DecidableEq I]
    (A : Finset I) (G : (I → ℝ) → ℝ≥0∞) (depends : DependsOn G A)
    {i : I} (outside : i ∉ A) (clock : I → ℝ) (time : ℝ) :
    G (Function.update clock i time) = G clock := by
  apply depends
  intro j member
  have different : j ≠ i := by
    intro same
    subst j
    exact outside member
  exact Function.update_of_ne different _ _

private theorem clock_fold_le {I X : Type*} [DecidableEq I]
    {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (rank : I → ℕ) (mu : (i : I) → X → Measure (Y i))
    (replace : (i : I) → X → Y i → X) (a : I → ℝ≥0∞)
    (E : I → X → ℝ≥0∞) (finite : ∀ i x, E i x ≠ ⊤)
    (measurableE : ∀ i x, Measurable (fun y => E i (replace i x y)))
    (causal : ∀ i j, rank i < rank j → ∀ x y, E i (replace j x y) = E i x)
    (clock : X → I → ℝ) (time : (i : I) → Y i → ℝ)
    (clockReplace : ∀ i x y, clock (replace i x y) = Function.update (clock x) i (time i y))
    (three : Finset I) (mass : ℝ≥0∞) (finiteMass : mass ≠ ⊤)
    (twoBound : ∀ i, i ∉ three → ∀ x,
      a i * (∫⁻ y, E i (replace i x y) ∂mu i x) ≤ 1)
    (threeBound : ∀ i, i ∈ three → ∀ x (G : ℝ → ℝ≥0∞), Measurable G →
      a i * (∫⁻ y, G (time i y) * E i (replace i x y) ∂mu i x) ≤
        (∫⁻ t : ℝ, G t ∂volume) * mass)
    (order : List I) :
    order.Nodup → order.Pairwise (fun i j => rank i < rank j) →
      ∀ (H : (I → ℝ) → ℝ≥0∞), Measurable H → DependsOn H three →
      ∀ (F : X → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ⊤ →
        (∀ x, F x ≤ C * ((order.map (fun i => E i x)).prod * H (clock x))) →
        ∀ x, order.foldr (foldStep mu replace a) F x ≤
          C * (mass ^ (order.toFinset ∩ three).card *
            lmarginal (fun _ : I => (volume : Measure ℝ)) (order.toFinset ∩ three) H (clock x)) := by
  induction order using List.reverseRecOn with
  | nil =>
      intro _ _ H _ _ F C _ dominates x
      simpa using dominates x
  | append_singleton rest i ih =>
      intro nodup ordered H measurableH dependsH F C finiteC dominates x
      have nodupRest := nodup.of_append_left
      have outside : i ∉ rest.toFinset := by
        intro member
        exact List.disjoint_left.mp nodup.disjoint (List.mem_toFinset.mp member)
          (List.mem_singleton_self i)
      have previous := (List.pairwise_append.mp ordered).1
      have before : ∀ j ∈ rest, rank j < rank i := by
        intro j member
        exact (List.pairwise_append.mp ordered).2.2 j member i (List.mem_singleton_self i)
      have unchanged (value : X) (y : Y i) :
          (rest.map (fun j => E j (replace i value y))).prod =
            (rest.map (fun j => E j value)).prod := by
        apply congrArg List.prod
        apply List.map_congr_left
        intro j member
        exact causal j i (before j member) value y
      let A := rest.toFinset ∩ three
      have iOutside : i ∉ A := fun member => outside (Finset.mem_inter.mp member).1
      by_cases inThree : i ∈ three
      · let H' := lmarginal (fun _ : I => (volume : Measure ℝ)) {i} H
        have measurableH' : Measurable H' :=
          measurableH.lmarginal (μ := fun _ : I => (volume : Measure ℝ)) (s := {i})
        have inner (value : X) :
            foldStep mu replace a i F value ≤
              (C * mass) * ((rest.map (fun j => E j value)).prod * H' (clock value)) := by
          let earlier := (rest.map (fun j => E j value)).prod
          let G := fun t : ℝ => H (Function.update (clock value) i t)
          have measurableG : Measurable G := measurableH.comp (measurable_update (clock value))
          have dominated : ∀ y : Y i,
              F (replace i value y) ≤ (C * earlier) *
                (G (time i y) * E i (replace i value y)) := by
            intro y
            have bounded := dominates (replace i value y)
            simpa only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one, unchanged, clockReplace, G, earlier,
              mul_assoc, mul_comm, mul_left_comm] using bounded
          calc
            _ ≤ a i * (∫⁻ y, (C * earlier) *
                (G (time i y) * E i (replace i value y)) ∂mu i value) :=
              mul_le_mul_right (lintegral_mono dominated) _
            _ = (C * earlier) * (a i * ∫⁻ y,
                G (time i y) * E i (replace i value y) ∂mu i value) := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top finiteC (product_finite E finite rest value))]
              dsimp only [earlier]
              ac_rfl
            _ ≤ (C * earlier) * ((∫⁻ t : ℝ, G t ∂volume) * mass) :=
              mul_le_mul_right (threeBound i inThree value G measurableG) _
            _ = _ := by
              simp only [H', lmarginal_singleton, G, earlier]
              ac_rfl
        have result := ih nodupRest previous H' measurableH'
          (depends_marginal {i} three H dependsH) (foldStep mu replace a i F)
          (C * mass) (ENNReal.mul_ne_top finiteC finiteMass) inner x
        have setEq : (rest ++ [i]).toFinset ∩ three = insert i A := by
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.union_insert, Finset.union_empty]
          exact Finset.insert_inter_of_mem inThree
        have marginal : lmarginal (fun _ : I => (volume : Measure ℝ)) (insert i A) H (clock x) =
            lmarginal (fun _ : I => (volume : Measure ℝ)) A H' (clock x) := by
          rw [Finset.insert_eq, lmarginal_union' (fun _ : I => (volume : Measure ℝ)) H measurableH
            (Finset.disjoint_singleton_left.mpr iOutside)]
        calc
          _ = rest.foldr (foldStep mu replace a) (foldStep mu replace a i F) x := by
            simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
          _ ≤ (C * mass) * (mass ^ A.card *
              lmarginal (fun _ : I => (volume : Measure ℝ)) A H' (clock x)) := result
          _ = _ := by
            rw [setEq, Finset.card_insert_of_notMem iOutside, pow_succ, marginal]
            ac_rfl
      · have inner (value : X) : foldStep mu replace a i F value ≤
            C * ((rest.map (fun j => E j value)).prod * H (clock value)) := by
          let earlier := (rest.map (fun j => E j value)).prod
          have dominated : ∀ y : Y i,
              F (replace i value y) ≤ (C * earlier) *
                (E i (replace i value y) * H (clock value)) := by
            intro y
            have bounded := dominates (replace i value y)
            rw [clockReplace, depends_update three H dependsH inThree] at bounded
            simpa only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one, unchanged, earlier, mul_assoc] using bounded
          calc
            _ ≤ a i * (∫⁻ y, (C * earlier) *
                (E i (replace i value y) * H (clock value)) ∂mu i value) :=
              mul_le_mul_right (lintegral_mono dominated) _
            _ = (C * earlier) * ((a i * ∫⁻ y, E i (replace i value y) ∂mu i value) * H (clock value)) := by
              rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top finiteC (product_finite E finite rest value)),
                lintegral_mul_const _ (measurableE i value)]
              dsimp only [earlier]
              ac_rfl
            _ ≤ (C * earlier) * (1 * H (clock value)) := by
              exact mul_le_mul_right (mul_le_mul_left (twoBound i inThree value) _) _
            _ = _ := by simp only [one_mul, earlier]; ac_rfl
        have result := ih nodupRest previous H measurableH dependsH
          (foldStep mu replace a i F) C finiteC inner x
        have setEq : (rest ++ [i]).toFinset ∩ three = A := by
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.union_insert, Finset.union_empty]
          exact Finset.insert_inter_of_notMem inThree
        calc
          _ = rest.foldr (foldStep mu replace a) (foldStep mu replace a i F) x := by
            simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
          _ ≤ _ := by simpa only [setEq] using result

private theorem clock_input_readback {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d)
    (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom) :
    (originalRead tree d terminal (originalState tree d fixed inputs)).2 atom =
      (inputs terminal).2 atom := by
  rw [originalRead, Section14TerminalWitnessReadback.terminal_clock]
  change ((terminalMeasurableEquiv tree d).symm inputs).2
    (ActualTerminalAtomPartition.terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) = _
  have given := Section14TerminalWitnessReadback.terminal_clock tree d fixed
    ((terminalMeasurableEquiv tree d).symm inputs) terminal atom
  change (terminalMeasurableEquiv tree d ((terminalMeasurableEquiv tree d).symm inputs) terminal).2 atom = _ at given
  rw [(terminalMeasurableEquiv tree d).apply_symm_apply] at given
  exact given.symm

private theorem measurable_reassemble {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d)
    (terminal : TerminalComponent tree) : Measurable (reassemble tree d fixed inputs terminal) := by
  have localInput : Measurable (fun state :
      Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence =>
      (definition73RestrictStarPhase d (terminalData tree terminal).incidence state.1, state.2)) :=
    ((measurable_definition73RestrictStarPhase d _).comp measurable_fst).prodMk measurable_snd
  have source := (terminalMeasurableEquiv tree d).symm.measurable.comp
    ((measurable_update inputs).comp localInput)
  exact ((measurable_definition73GlueFixedPhase d data.incidence fixed).comp source.fst).prodMk source.snd

private theorem measurable_factor (data : MoleculeData)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon weight : ℝ) (d : ℕ) :
    Measurable (Section14SupportedTerminalAmplitude.factor (d := d) data p tau epsilon weight) := by
  have contact : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom => (p atom).measurableSet_definition73RegularContactStateSet epsilon
  have amplitude : Measurable (Section14NormalizedTerminalAmplitude.amplitude (d := d) data p weight) := by
    unfold Section14NormalizedTerminalAmplitude.amplitude
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      Real.exp (-weight * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
        ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
        (∏ atom : data.incidence.Atom, ((1 : ℝ) + ‖(state.1 ((p atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((p atom).bottomEdgeAtSlot 1)).2‖)))
    fun_prop
  exact Measurable.ite
    (((measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd).inter contact)
    amplitude measurable_const

private theorem normal_factory {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (two : Finset (TerminalComponent tree))
    (twoShape : ∀ terminal ∈ two,
      (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ)
    (threeShape : ∀ terminal, terminal ∉ two →
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (terminal : TerminalComponent tree) :
    let target := terminalData tree terminal
    let schedule := (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ p : target.incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
                  ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ)
              (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
              let E := fun state => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
                tree d terminal p tau epsilon beta (reassemble tree d fixed inputs terminal state)|
              (terminal ∈ two →
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, E state ∂source (terminalFixedParameters tree d fixed inputs terminal)) ≤ 1) ∧
              (terminal ∉ two → ∀ G : ℝ → ℝ≥0∞, Measurable G →
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * E state
                    ∂source (terminalFixedParameters tree d fixed inputs terminal)) ≤
                    (∫⁻ t : ℝ, G t ∂volume) * Estimates.collisionLocalizationMass (beta / 8) d) := by
  intro target schedule
  by_cases atTwo : terminal ∈ two
  · obtain ⟨one, p, factory⟩ := Section14SupportedCausalNormal.terminal_two_supported_causal_normal
      tree terminal (twoShape terminal atTwo)
    refine ⟨one, p, ?_⟩
    intro d dimension epsilon positive
    obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
    refine ⟨source, sfinite, joint, readback, ?_⟩
    intro tau beta fixed inputs E
    exact ⟨fun _ => (bound tau beta fixed inputs).2.2.1, fun outside => (outside atTwo).elim⟩
  · obtain ⟨one, p, factory⟩ := Section14ThreeClockGaussian.terminal_three_supported_original_clock_test
      tree terminal (threeShape terminal atTwo)
    refine ⟨one, p, ?_⟩
    intro d dimension epsilon positive
    obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d dimension epsilon positive
    refine ⟨source, sfinite, joint, readback, ?_⟩
    intro tau beta fixed inputs E
    refine ⟨fun inside => (atTwo inside).elim, ?_⟩
    intro _ G measurableG
    have given := bound tau beta G measurableG fixed inputs
    dsimp only at given
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
      (∫⁻ state, G ((originalRead tree d terminal (reassemble tree d fixed inputs terminal state)).2
          (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) *
        E state ∂source (terminalFixedParameters tree d fixed inputs terminal)) ≤ _ at given
    have same (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
        (originalRead tree d terminal (reassemble tree d fixed inputs terminal state)).2
            (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) =
          state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) := by
      rw [← originalState_update, clock_input_readback]
      simp only [update, Function.update_self]
    rw [show (fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
      G ((originalRead tree d terminal (reassemble tree d fixed inputs terminal state)).2
        (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) * E state) =
      (fun state => G (state.2 (schedule.atomAt (Fin.cast one.symm (0 : Fin 1)))) * E state) by
        funext state
        rw [same state]] at given
    exact given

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

/-- The genuine all-normal word integrates its SAME supported factors
with the entire original-clock test retained. Only actual Two clocks are
omitted, and each actual Three contributes exactly one Gaussian mass. -/
theorem terminal_supported_normal_original_clock_word
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (two : Finset (TerminalComponent tree))
    (twoShape : ∀ terminal ∈ two,
      (terminalData tree terminal).incidence.PieceIsTwo Finset.univ Finset.univ)
    (threeShape : ∀ terminal, terminal ∉ two →
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ (order : List (TerminalComponent tree)), order.Nodup ∧ (∀ i, i ∈ order) ∧
      order.Pairwise (fun i j => terminalEquivFin tree i < terminalEquivFin tree j) ∧
      order.length = Fintype.card (TerminalComponent tree) ∧
    ∃ one : ∀ terminal, (terminalData tree terminal).incidence.atomCount = 1,
      let atom := fun terminal => (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
        (Fin.cast (one terminal).symm (0 : Fin 1))
      ∃ p : (terminal : TerminalComponent tree) →
        (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily,
        ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : (terminal : TerminalComponent tree) → Kernel
            (Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence)
            (Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence),
            (∀ terminal, IsSFiniteKernel (source terminal)) ∧
            (∀ terminal, ∀ T : Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence ×
                Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1, state)
                  ∂((terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization).definition73ScheduledRegularJointMeasure
                    (p terminal) epsilon) = ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂source terminal fixed ∂volume) ∧
            (∀ terminal fixed, ∀ᵐ state ∂source terminal fixed,
              definition73RestrictFixedPhase d (terminalData tree terminal).incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 < beta →
              ∀ (G : (TerminalComponent tree → ℝ) → ℝ≥0∞), Measurable G →
                DependsOn G (((Finset.univ : Finset (TerminalComponent tree)) \ two :
                  Finset (TerminalComponent tree)) : Set (TerminalComponent tree)) →
                let Q := fun state =>
                  (order.map (fun terminal => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
                    tree d terminal (p terminal) tau epsilon beta state|)).prod *
                    G (fun terminal => (originalRead tree d terminal state).2 (atom terminal))
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                  orderedIntegral tree d id epsilon source fixed order Q inputs ≤
                    Estimates.collisionLocalizationMass (beta / 8) d ^
                        ((Finset.univ : Finset (TerminalComponent tree)) \ two).card *
                      ∫⁻ times : ↥((Finset.univ : Finset (TerminalComponent tree)) \ two) → ℝ,
                        G (Function.updateFinset (fun _ => 0)
                          ((Finset.univ : Finset (TerminalComponent tree)) \ two) times) ∂volume := by
  let rank := fun terminal : TerminalComponent tree => (terminalEquivFin tree terminal).val
  obtain ⟨order, nodup, covers, ordered, length⟩ := ordered_enumeration rank (fun _ _ equal =>
    (terminalEquivFin tree).injective (Fin.ext equal))
  refine ⟨order, nodup, covers, ordered, length, ?_⟩
  choose one p factories using normal_factory tree two twoShape threeShape
  refine ⟨one, p, ?_⟩
  intro d dimension epsilon positive
  choose source sfinite joint readback bound using fun terminal => factories terminal d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau beta betaPositive G measurableG dependsG Q fixed inputs
  let three := (Finset.univ : Finset (TerminalComponent tree)) \ two
  let atom := fun terminal => (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast (one terminal).symm (0 : Fin 1))
  let E := fun terminal (value : Inputs tree d) => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
    tree d terminal (p terminal) tau epsilon beta (originalState tree d fixed value)|
  let mu := fun terminal (value : Inputs tree d) =>
    source terminal (terminalFixedParameters tree d fixed value terminal)
  let replace := fun terminal (value : Inputs tree d) => update tree d value terminal
  let a := fun terminal => ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon)
  let clock := fun value : Inputs tree d => fun terminal => (value terminal).2 (atom terminal)
  let time := fun terminal (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) =>
    state.2 (atom terminal)
  have causal : ∀ i j, rank i < rank j → ∀ value state, E i (replace j value state) = E i value := by
    intro i j before value state
    change ENNReal.ofReal |Section14SupportedCausalNormal.envelope tree d i (p i) tau epsilon beta
      (reassemble tree d fixed value j state)| = _
    have same := Section14SupportedCausalNormal.envelope_reassemble_later tree d i j before (p i)
      tau epsilon beta fixed value state (currentState tree d fixed value j)
    rw [same, reassemble_currentState]
  have measurableE : ∀ terminal value, Measurable (fun state => E terminal (replace terminal value state)) := by
    intro terminal value
    change Measurable (fun state => ENNReal.ofReal |Section14SupportedTerminalAmplitude.factor
      (terminalData tree terminal) (p terminal) tau epsilon (beta / 8)
        (originalRead tree d terminal (reassemble tree d fixed value terminal state))|)
    exact ENNReal.measurable_ofReal.comp (((measurable_factor _ _ _ _ _ _).comp
      ((measurable_originalRead tree d terminal).comp (measurable_reassemble tree d fixed value terminal))).abs)
  have clockReplace : ∀ terminal value state,
      clock (replace terminal value state) = Function.update (clock value) terminal (time terminal state) := by
    intro terminal value state
    funext other
    by_cases same : other = terminal
    · subst other
      simp only [clock, replace, update, Function.update_self, time]
    · simp only [clock, replace, update, Function.update_of_ne same]
  have twoBound : ∀ terminal, terminal ∉ three → ∀ value,
      a terminal * (∫⁻ state, E terminal (replace terminal value state) ∂mu terminal value) ≤ 1 := by
    intro terminal outside value
    have atTwo : terminal ∈ two := by simpa only [three, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using outside
    exact (bound terminal tau beta fixed value).1 atTwo
  have threeBound : ∀ terminal, terminal ∈ three → ∀ value (H : ℝ → ℝ≥0∞), Measurable H →
      a terminal * (∫⁻ state, H (time terminal state) * E terminal (replace terminal value state)
        ∂mu terminal value) ≤ (∫⁻ t : ℝ, H t ∂volume) * Estimates.collisionLocalizationMass (beta / 8) d := by
    intro terminal member value H measurableH
    exact (bound terminal tau beta fixed value).2 (Finset.mem_sdiff.mp member).2 H measurableH
  have orderUniv : order.toFinset = Finset.univ := by
    ext terminal
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact covers terminal
  have result := clock_fold_le rank mu replace a E (fun _ _ => ENNReal.ofReal_ne_top)
    measurableE causal clock time clockReplace three (Estimates.collisionLocalizationMass (beta / 8) d)
    (Estimates.collisionLocalizationMass_ne_top (div_pos betaPositive (by norm_num)))
    twoBound threeBound order nodup ordered G measurableG dependsG
    (fun value => Q (originalState tree d fixed value)) 1 ENNReal.one_ne_top (fun value => by
      simp only [Q, one_mul]
      simp_rw [clock_input_readback]
      exact le_refl _) inputs
  have marginal : lmarginal (fun _ : TerminalComponent tree => (volume : Measure ℝ)) three G (clock inputs) =
      ∫⁻ times : ↥three → ℝ, G (Function.updateFinset (fun _ => 0) three times) ∂volume := by
    unfold lmarginal
    apply lintegral_congr
    intro times
    apply dependsG
    intro terminal member
    change terminal ∈ three at member
    simp only [Function.updateFinset, member, dite_true]
  have converted := result
  rw [orderUniv, Finset.univ_inter, one_mul, marginal] at converted
  exact converted

end
end Boltzmann.Molecule.Section14NormalClockWord
