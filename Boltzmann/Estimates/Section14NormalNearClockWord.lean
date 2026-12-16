module

public import Boltzmann.Estimates.Section14ThreeClockCausalNearGain
public import Boltzmann.Estimates.Section14NormalClockWord

/-!
# Supported normal and near factors retain one original clock test

One actual source is selected for each Two/Three terminal before the
normal/near choice. The supported Gaussian factor is retained in both
branches. Near branches use its actual amplitude bound by one; normal
Three branches retain their original Lebesgue clock coordinate.
Consumer: reserved near gains and the original clock budget in14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule.Section14NormalNearClockWord
open Classical MeasureTheory ProbabilityTheory HardSphere
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalLocalLaws ActualTerminalBoundaryCausality ActualTerminalCoordinateChart
open Section14TerminalTest Section14SelectedNativeIntegration Section14CausalNearEnvelope
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance 900] Fintype.ofFinite

private abbrev sideEdge {M : RawIncidence} (atom : M.Atom) (side : Side)
    (p : M.Definition73AtomBranchPresentationFamily) (slot : Fin 2) : M.Edge :=
  match side with
  | .bottom => (p atom).bottomEdgeAtSlot slot
  | .top => (p atom).topEdgeAtSlot slot

private theorem signed_energy_partner {M : RawIncidence} {d : ℕ}
    (atom : M.Atom) (side : Side) (p : M.Definition73AtomBranchPresentationFamily)
    (path : M.LinePathWellFormed)
    (bottom : ∀ edge, M.IsBottomEnd edge ↔ edge = (p atom).bottomEdgeAtSlot 0 ∨
      edge = (p atom).bottomEdgeAtSlot 1)
    (_top : ∀ edge, M.IsTopEnd edge ↔ edge = (p atom).topEdgeAtSlot 0 ∨
      edge = (p atom).topEdgeAtSlot 1)
    (fixed : ∀ edge, edge ∈ M.fixedEndEdges ↔ edge = sideEdge atom side p 0)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (contact : state ∈ (p atom).definition73RegularContactStateSet epsilon) :
    ((∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ M.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2) =
        ‖(state.1 (sideEdge atom side p 1)).2‖ ^ 2 := by
  have bottoms : M.bottomEndEdges = {(p atom).bottomEdgeAtSlot 0, (p atom).bottomEdgeAtSlot 1} := by
    ext edge
    simpa only [M.mem_bottomEndEdges, RawIncidence.IsBottomEnd, Finset.mem_insert, Finset.mem_singleton] using bottom edge
  have fixedSet : M.fixedEndEdges = {sideEdge atom side p 0} := by
    ext edge
    simpa only [Finset.mem_singleton] using fixed edge
  have bottomDifferent : (p atom).bottomEdgeAtSlot 0 ≠ (p atom).bottomEdgeAtSlot 1 :=
    fun equal => (by decide : (0 : Fin 2) ≠ 1) ((p atom).bottomEdgeAtSlot_injective path equal)
  have energy := ActualRegularLocalEnergy.local_energy_eq_of_regularContact (p atom) epsilon state contact
  rw [bottoms, fixedSet, Finset.sum_pair bottomDifferent, Finset.sum_singleton]
  cases side <;> dsimp only [sideEdge] at *
  · ring
  · linarith

private theorem factor_weighted (data : MoleculeData) (tau : PositiveLayerWidth)
    (epsilon beta : ℝ) (atom : data.incidence.Atom) (side : Side)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (path : data.incidence.LinePathWellFormed)
    (bottom : ∀ edge, data.incidence.IsBottomEnd edge ↔ edge = (p atom).bottomEdgeAtSlot 0 ∨
      edge = (p atom).bottomEdgeAtSlot 1)
    (top : ∀ edge, data.incidence.IsTopEnd edge ↔ edge = (p atom).topEdgeAtSlot 0 ∨
      edge = (p atom).topEdgeAtSlot 1)
    (fixed : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔ edge = sideEdge atom side p 0)
    {d : ℕ} (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    |section14ThreeEndGaussianFactor data tau epsilon beta atom side p state| *
      ((1 : ℝ) + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖) ≤
      Real.exp (-(beta / 8) * ‖(state.1 (sideEdge atom side p 1)).2‖ ^ 2) := by
  unfold section14ThreeEndGaussianFactor
  split_ifs with supported
  · rw [abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (by positivity))]
    change Real.exp (-(beta / 8) * ((∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) -
      ∑ edge ∈ data.incidence.fixedEndEdges, ‖(state.1 edge).2‖ ^ 2)) /
        (1 + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖) *
        (1 + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖) ≤ _
    rw [div_mul_cancel₀ _ (by positivity),
      signed_energy_partner atom side p path bottom top fixed epsilon state supported.2]
  · simp only [abs_zero, zero_mul]
    exact Real.exp_nonneg _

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
    (B : I → ℝ≥0∞) (finiteB : ∀ i, B i ≠ ⊤)
    (unitThree : ∀ i, i ∈ three → B i = 1)
    (twoBound : ∀ i, i ∉ three → ∀ x,
      a i * (∫⁻ y, E i (replace i x y) ∂mu i x) ≤ B i)
    (threeBound : ∀ i, i ∈ three → ∀ x (G : ℝ → ℝ≥0∞), Measurable G →
      a i * (∫⁻ y, G (time i y) * E i (replace i x y) ∂mu i x) ≤
        (∫⁻ t : ℝ, G t ∂volume) * mass)
    (order : List I) :
    order.Nodup → order.Pairwise (fun i j => rank i < rank j) →
      ∀ (H : (I → ℝ) → ℝ≥0∞), Measurable H → DependsOn H three →
      ∀ (F : X → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ⊤ →
        (∀ x, F x ≤ C * ((order.map (fun i => E i x)).prod * H (clock x))) →
        ∀ x, order.foldr (foldStep mu replace a) F x ≤
          C * ((order.map B).prod * (mass ^ (order.toFinset ∩ three).card *
            lmarginal (fun _ : I => (volume : Measure ℝ)) (order.toFinset ∩ three) H (clock x))) := by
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
          _ ≤ (C * mass) * ((rest.map B).prod * (mass ^ A.card *
              lmarginal (fun _ : I => (volume : Measure ℝ)) A H' (clock x))) := result
          _ = _ := by
            rw [setEq, Finset.card_insert_of_notMem iOutside, pow_succ, marginal]
            simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, unitThree i inThree, mul_one]
            ac_rfl
      · have inner (value : X) : foldStep mu replace a i F value ≤
            (C * B i) * ((rest.map (fun j => E j value)).prod * H (clock value)) := by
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
            _ ≤ (C * earlier) * (B i * H (clock value)) := by
              exact mul_le_mul_right (mul_le_mul_left (twoBound i inThree value) _) _
            _ = _ := by dsimp only [earlier]; ac_rfl
        have result := ih nodupRest previous H measurableH dependsH
          (foldStep mu replace a i F) (C * B i) (ENNReal.mul_ne_top finiteC (finiteB i)) inner x
        have setEq : (rest ++ [i]).toFinset ∩ three = A := by
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
            Finset.union_insert, Finset.union_empty]
          exact Finset.insert_inter_of_notMem inThree
        calc
          _ = rest.foldr (foldStep mu replace a) (foldStep mu replace a i F) x := by
            simp only [List.foldr_append, List.foldr_cons, List.foldr_nil]
          _ ≤ (C * B i) * ((rest.map B).prod * (mass ^ A.card *
              lmarginal (fun _ : I => (volume : Measure ℝ)) A H (clock x))) := result
          _ = _ := by
            rw [setEq]
            simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one]
            ac_rfl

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

private theorem supported_three_le_one (target : MoleculeData)
    (path : target.incidence.LinePathWellFormed)
    (p : target.incidence.Definition73AtomBranchPresentationFamily)
    (atom : target.incidence.Atom) (only : ∀ other, other = atom)
    (bottom : ∀ edge, target.incidence.IsBottomEnd edge ↔
      edge = (p atom).bottomEdgeAtSlot 0 ∨ edge = (p atom).bottomEdgeAtSlot 1)
    (top : ∀ edge, target.incidence.IsTopEnd edge ↔
      edge = (p atom).topEdgeAtSlot 0 ∨ edge = (p atom).topEdgeAtSlot 1)
    (side : Side)
    (fixed : ∀ edge, edge ∈ target.incidence.fixedEndEdges ↔ edge = sideEdge atom side p 0)
    (d : ℕ) (tau : PositiveLayerWidth) (epsilon : ℝ) (positive : 0 < epsilon)
    (beta : ℝ) (nonnegative : 0 ≤ beta)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    |Section14SupportedTerminalAmplitude.factor target p tau epsilon (beta / 8) state| ≤ 1 := by
  rw [Section14SupportedTerminalAmplitude.factor_eq_native_one_atom
    target p atom only tau positive beta side state]
  have weighted := factor_weighted target tau epsilon beta atom side p path bottom top fixed state
  calc
    _ = |section14ThreeEndGaussianFactor target tau epsilon beta atom side p state| * 1 := by rw [mul_one]
    _ ≤ |section14ThreeEndGaussianFactor target tau epsilon beta atom side p state| *
        (1 + ‖(state.1 (sideEdge atom side p 0)).2 - (state.1 (sideEdge atom side p 1)).2‖) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)
    _ ≤ Real.exp (-(beta / 8) * ‖(state.1 (sideEdge atom side p 1)).2‖ ^ 2) := weighted
    _ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg nonnegative (by norm_num))) (sq_nonneg _))

private theorem normal_near_factory {data : MoleculeData} {wf : data.WellFormed}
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
      ∃ (p : target.incidence.Definition73AtomBranchPresentationFamily)
        (port : terminal ∉ two → target.incidence.Port),
        (∀ outside : terminal ∉ two, target.incidence.portAtom (port outside) = atom ∧
          ∀ other : target.incidence.Port,
            target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
              other = port outside) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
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
            (∀ (tau : PositiveLayerWidth) (beta : ℝ)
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
                    (∫⁻ t : ℝ, G t ∂volume) * Estimates.collisionLocalizationMass (beta / 8) d)) ∧
            ∀ outside : terminal ∉ two,
              ∀ (tau : PositiveLayerWidth) (beta : ℝ), 0 ≤ beta →
              epsilon ≤ Real.exp (-1) →
              epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
                (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
              ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                (selected : target.incidence.Port), target.incidence.portAtom selected = atom →
              ∀ location : NearLocation tree terminal,
                (match location with
                | .inl other => target.incidence.portAtom other = atom ∧ selected ≠ other ∧
                    (target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt selected other)
                | .inr _ => selected ≠ port outside ∧
                    (target.incidence.atomKind atom = .O → ¬ target.incidence.SerialPortsAt selected (port outside))) →
              ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state,
                    ENNReal.ofReal |Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta
                      (reassemble tree d fixed inputs terminal state)| *
                    ENNReal.ofReal |envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
                      (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
                      selected location (reassemble tree d fixed inputs terminal state)|
                    ∂source (terminalFixedParameters tree d fixed inputs terminal)) ≤
                  ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
                    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  intro target schedule
  by_cases atTwo : terminal ∈ two
  · obtain ⟨one, p, factory⟩ := Section14SupportedCausalNormal.terminal_two_supported_causal_normal
      tree terminal (twoShape terminal atTwo)
    refine ⟨one, p, fun outside => (outside atTwo).elim, ?_, ?_⟩
    · intro outside
      exact (outside atTwo).elim
    · intro d dimension epsilon positive
      obtain ⟨source, sfinite, joint, readback, bound⟩ := factory d (by omega) epsilon positive
      refine ⟨source, sfinite, joint, readback, ?_, ?_⟩
      · intro tau beta fixed inputs E
        exact ⟨fun _ => (bound tau beta fixed inputs).2.2.1, fun outside => (outside atTwo).elim⟩
      · intro outside
        exact (outside atTwo).elim
  · obtain ⟨one, port, p, owner, uniqueFixed, orientation, bottom, top, factory⟩ :=
      exists_three_supported_clock_and_causal_near_gain tree terminal (threeShape terminal atTwo)
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    have onlyAtom (other : target.incidence.Atom) : other = atom := by
      apply schedule.indexOf_injective
      apply Fin.ext
      have first := (schedule.indexOf other).isLt
      have second := (schedule.indexOf atom).isLt
      omega
    refine ⟨one, p, fun _ => port, fun _ => ⟨owner, uniqueFixed⟩, ?_⟩
    intro d dimension epsilon positive
    obtain ⟨source, sfinite, joint, readback, clockBound, nearBound⟩ := factory d dimension epsilon positive
    refine ⟨source, sfinite, joint, readback, ?_, ?_⟩
    · intro tau beta fixed inputs E
      refine ⟨fun inside => (atTwo inside).elim, ?_⟩
      intro _ G measurableG
      have given := clockBound tau beta G measurableG fixed inputs
      dsimp only at given
      have same (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          (originalRead tree d terminal (reassemble tree d fixed inputs terminal state)).2 atom = state.2 atom := by
        rw [← originalState_update, clock_input_readback]
        simp only [update, Function.update_self]
      change ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
        (∫⁻ state, G ((originalRead tree d terminal (reassemble tree d fixed inputs terminal state)).2 atom) *
          E state ∂source (terminalFixedParameters tree d fixed inputs terminal)) ≤ _ at given
      simp_rw [same] at given
      exact given
    · intro _ tau beta nonnegative smallLog small Cx Cv centers selected selectedOwner location admissible fixed inputs
      have result := (nearBound tau smallLog small Cx Cv centers selected selectedOwner
        location admissible fixed inputs).2.2
      have amplitude (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
          |Section14SupportedCausalNormal.envelope tree d terminal p tau epsilon beta state| ≤ 1 := by
        change |Section14SupportedTerminalAmplitude.factor target p tau epsilon (beta / 8)
          (originalRead tree d terminal state)| ≤ 1
        rcases orientation with ⟨_side, _portRead, fixed⟩ | ⟨_side, _portRead, fixed⟩
        · exact supported_three_le_one target (terminalWellFormed tree terminal).linePathWellFormed
            p atom onlyAtom bottom top .top fixed d tau epsilon positive beta nonnegative _
        · exact supported_three_le_one target (terminalWellFormed tree terminal).linePathWellFormed
            p atom onlyAtom bottom top .bottom fixed d tau epsilon positive beta nonnegative _
      apply le_trans (mul_le_mul_right (lintegral_mono (fun state => ?_)) _) result
      calc
        _ ≤ 1 * ENNReal.ofReal |envelope tree d terminal tau centers (|Real.log epsilon| ^ Cx)
            (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d)) selected location
            (reassemble tree d fixed inputs terminal state)| :=
          mul_le_mul_left (by simpa only [ENNReal.ofReal_one] using
            ENNReal.ofReal_le_ofReal (amplitude (reassemble tree d fixed inputs terminal state))) _
        _ = _ := one_mul _

/-- One genuine Two/Three source word retains the supported original
factors in normal and near branches, and the entire retained clock test. -/
theorem terminal_supported_normal_near_original_clock_word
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
      ∃ (p : (terminal : TerminalComponent tree) →
        (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
        (port : (terminal : TerminalComponent tree) → terminal ∉ two →
          (terminalData tree terminal).incidence.Port),
        (∀ terminal (outside : terminal ∉ two),
          (terminalData tree terminal).incidence.portAtom (port terminal outside) = atom terminal ∧
          ∀ other : (terminalData tree terminal).incidence.Port,
            (terminalData tree terminal).incidence.edgeForm
              ((terminalData tree terminal).incidence.portEdge other) = .nonemptyEnd .fixed ↔
                other = port terminal outside) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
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
              epsilon ≤ Real.exp (-1) →
              epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
                (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
              ∀ (Cx Cv : ℝ)
                (centers : (terminal : TerminalComponent tree) → (terminalData tree terminal).incidence.Edge → Position d)
                (near : Finset (TerminalComponent tree)), Disjoint two near →
              ∀ (selected : (terminal : TerminalComponent tree) → (terminalData tree terminal).incidence.Port)
                (location : (terminal : TerminalComponent tree) → NearLocation tree terminal),
                (∀ terminal ∈ near, (terminalData tree terminal).incidence.portAtom (selected terminal) = atom terminal) →
                (∀ terminal ∈ near, ∀ outside : terminal ∉ two,
                  match location terminal with
                  | .inl other => (terminalData tree terminal).incidence.portAtom other = atom terminal ∧
                      selected terminal ≠ other ∧
                      ((terminalData tree terminal).incidence.atomKind (atom terminal) = .O →
                        ¬ (terminalData tree terminal).incidence.SerialPortsAt (selected terminal) other)
                  | .inr _ => selected terminal ≠ port terminal outside ∧
                      ((terminalData tree terminal).incidence.atomKind (atom terminal) = .O →
                        ¬ (terminalData tree terminal).incidence.SerialPortsAt (selected terminal) (port terminal outside))) →
              ∀ (G : (TerminalComponent tree → ℝ) → ℝ≥0∞), Measurable G →
                DependsOn G (((Finset.univ : Finset (TerminalComponent tree)) \ (two ∪ near) :
                  Finset (TerminalComponent tree)) : Set (TerminalComponent tree)) →
                let Q := fun state =>
                  (order.map (fun terminal =>
                    ENNReal.ofReal |Section14SupportedCausalNormal.envelope
                      tree d terminal (p terminal) tau epsilon beta state| *
                    (if terminal ∈ near then
                      ENNReal.ofReal |envelope tree d terminal tau (centers terminal)
                        (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)
                        (epsilon ^ (1 - initialLinkUpsilon d)) (selected terminal) (location terminal) state|
                      else 1))).prod *
                    G (fun terminal => (originalRead tree d terminal state).2 (atom terminal))
                ∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence) (inputs : Inputs tree d),
                  orderedIntegral tree d id epsilon source fixed order Q inputs ≤
                    ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
                      |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) ^ near.card *
                    (Estimates.collisionLocalizationMass (beta / 8) d ^
                        ((Finset.univ : Finset (TerminalComponent tree)) \ (two ∪ near)).card *
                      ∫⁻ times : ↥((Finset.univ : Finset (TerminalComponent tree)) \ (two ∪ near)) → ℝ,
                        G (Function.updateFinset (fun _ => 0)
                          ((Finset.univ : Finset (TerminalComponent tree)) \ (two ∪ near)) times) ∂volume) := by
  let rank := fun terminal : TerminalComponent tree => (terminalEquivFin tree terminal).val
  obtain ⟨order, nodup, covers, ordered, length⟩ := ordered_enumeration rank (fun _ _ equal =>
    (terminalEquivFin tree).injective (Fin.ext equal))
  refine ⟨order, nodup, covers, ordered, length, ?_⟩
  choose one p port geometry factories using normal_near_factory tree two twoShape threeShape
  refine ⟨one, p, port, geometry, ?_⟩
  intro d dimension epsilon positive
  choose source sfinite joint readback bound nearBound using fun terminal => factories terminal d dimension epsilon positive
  refine ⟨source, sfinite, joint, readback, ?_⟩
  intro tau beta betaPositive smallLog small Cx Cv centers near disjoint selected location selectedOwner admissible
    G measurableG dependsG Q fixed inputs
  let three := (Finset.univ : Finset (TerminalComponent tree)) \ (two ∪ near)
  let atom := fun terminal => (terminalWellFormed tree terminal).parentAcyclic.definition73AtomLinearization.atomAt
    (Fin.cast (one terminal).symm (0 : Fin 1))
  let E := fun terminal (value : Inputs tree d) =>
    ENNReal.ofReal |Section14SupportedCausalNormal.envelope
      tree d terminal (p terminal) tau epsilon beta (originalState tree d fixed value)| *
      (if terminal ∈ near then ENNReal.ofReal |envelope tree d terminal tau (centers terminal)
        (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
        (selected terminal) (location terminal) (originalState tree d fixed value)| else 1)
  let mu := fun terminal (value : Inputs tree d) =>
    source terminal (terminalFixedParameters tree d fixed value terminal)
  let replace := fun terminal (value : Inputs tree d) => update tree d value terminal
  let a := fun terminal => ENNReal.ofReal
    (definition73AssociatedEpsilonFactor d (terminalData tree terminal).incidence epsilon)
  let clock := fun value : Inputs tree d => fun terminal => (value terminal).2 (atom terminal)
  let time := fun terminal (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree terminal).incidence) =>
    state.2 (atom terminal)
  let gain := ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
    |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4))
  let B := fun terminal => if terminal ∈ near then gain else 1
  have causal : ∀ i j, rank i < rank j → ∀ value state, E i (replace j value state) = E i value := by
    intro i j before value state
    have normal := Section14SupportedCausalNormal.envelope_reassemble_later tree d i j before (p i)
      tau epsilon beta fixed value state (currentState tree d fixed value j)
    have nearSame := envelope_reassemble_later tree d i j before tau (centers i)
      (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
      (selected i) (location i) fixed value state (currentState tree d fixed value j)
    dsimp only [E, replace]
    rw [originalState_update, normal, nearSame, reassemble_currentState]
  have measurableE : ∀ terminal value, Measurable (fun state => E terminal (replace terminal value state)) := by
    intro terminal value
    have normal : Measurable (fun state => ENNReal.ofReal |Section14SupportedCausalNormal.envelope
        tree d terminal (p terminal) tau epsilon beta (reassemble tree d fixed value terminal state)|) :=
      ENNReal.measurable_ofReal.comp (((measurable_factor _ _ _ _ _ _).comp
        ((measurable_originalRead tree d terminal).comp (measurable_reassemble tree d fixed value terminal))).abs)
    have nearMeasurable := ENNReal.measurable_ofReal.comp
      (((measurable_envelope tree d terminal tau (centers terminal)
        (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv) (epsilon ^ (1 - initialLinkUpsilon d))
        (selected terminal) (location terminal)).comp
        (measurable_reassemble tree d fixed value terminal)).abs)
    dsimp only [E, replace]
    simp only [originalState_update]
    by_cases atNear : terminal ∈ near
    · simpa only [ite_eq_left atNear, Function.comp_apply] using normal.fun_mul nearMeasurable
    · simpa only [ite_eq_right atNear] using normal.mul_const (1 : ℝ≥0∞)
  have clockReplace : ∀ terminal value state,
      clock (replace terminal value state) = Function.update (clock value) terminal (time terminal state) := by
    intro terminal value state
    funext other
    by_cases same : other = terminal
    · subst other
      simp only [clock, replace, update, Function.update_self, time]
    · simp only [clock, replace, update, Function.update_of_ne same]
  have twoBound : ∀ terminal, terminal ∉ three → ∀ value,
      a terminal * (∫⁻ state, E terminal (replace terminal value state) ∂mu terminal value) ≤ B terminal := by
    intro terminal outside value
    by_cases atNear : terminal ∈ near
    · have outsideTwo : terminal ∉ two := fun atTwo => Finset.disjoint_left.mp disjoint atTwo atNear
      simpa only [E, replace, originalState_update, B, ite_eq_left atNear, gain] using
        nearBound terminal outsideTwo tau beta betaPositive.le smallLog small Cx Cv (centers terminal)
          (selected terminal) (selectedOwner terminal atNear) (location terminal)
          (admissible terminal atNear outsideTwo) fixed value
    · have atTwo : terminal ∈ two := by
        by_contra outsideTwo
        exact outside (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          Finset.notMem_union.mpr ⟨outsideTwo, atNear⟩⟩)
      simpa only [E, replace, originalState_update, B, ite_eq_right atNear, mul_one] using
        (bound terminal tau beta fixed value).1 atTwo
  have threeBound : ∀ terminal, terminal ∈ three → ∀ value (H : ℝ → ℝ≥0∞), Measurable H →
      a terminal * (∫⁻ state, H (time terminal state) * E terminal (replace terminal value state)
        ∂mu terminal value) ≤ (∫⁻ t : ℝ, H t ∂volume) * Estimates.collisionLocalizationMass (beta / 8) d := by
    intro terminal member value H measurableH
    have outside := Finset.mem_sdiff.mp member
    have outsideTwo := (Finset.notMem_union.mp outside.2).1
    have outsideNear := (Finset.notMem_union.mp outside.2).2
    simpa only [E, replace, originalState_update, ite_eq_right outsideNear, mul_one] using
      (bound terminal tau beta fixed value).2 outsideTwo H measurableH
  have orderUniv : order.toFinset = Finset.univ := by
    ext terminal
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact covers terminal
  have result := clock_fold_le rank mu replace a E (fun terminal value => by
      dsimp only [E]
      split_ifs <;> exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
    measurableE causal clock time clockReplace three (Estimates.collisionLocalizationMass (beta / 8) d)
    (Estimates.collisionLocalizationMass_ne_top (div_pos betaPositive (by norm_num)))
    B (fun terminal => by dsimp only [B, gain]; split_ifs <;> simp)
    (fun terminal member => ite_eq_right (Finset.notMem_union.mp (Finset.mem_sdiff.mp member).2).2)
    twoBound threeBound order nodup ordered G measurableG dependsG
    (fun value => Q (originalState tree d fixed value)) 1 ENNReal.one_ne_top (fun value => by
      simp only [Q, E, one_mul]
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
  have productB : (order.map B).prod = gain ^ near.card := by
    rw [← List.prod_toFinset B nodup, orderUniv]
    simp only [B, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have converted := result
  rw [orderUniv, Finset.univ_inter, one_mul, productB, marginal] at converted
  exact converted

end
end Boltzmann.Molecule.Section14NormalNearClockWord
