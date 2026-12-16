module

public import Boltzmann.Estimates.Prop97ActualFreeRefinementTransport
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessRhoBudget
public import Boltzmann.Estimates.Prop1217ActualSparseStoppingCoverage
public import Boltzmann.Estimates.Prop1217ActualSparseContextGoodCount
public import Boltzmann.Estimates.Prop1217ActualOutputGoodnessMetadata
public import Boltzmann.Molecule.Cutting.ToyUpFourComponents

/-!
# The actual bounded-rho sparse stopping program on one original leaf

Choose one nonpointwise UP tally. Its actual sparse classifier precedes
the certified refinement on each classifier cell and the final fixed-port
profile. The static source datum uses the literal source links and layers;
all tests read the same physical phases and clocks through the existing
state reader. A filled code keeps its distinct good positions through
this same refinement and profile. This is not the whole (9.51) ledger.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular ActualGeneralFreeFullness

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The same physical datum, with the source's actual static links and
layers. The actual tally supplies its cutting history after this datum. -/
def q97ActualFreeSparseSourceData (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) : data.incidence.SplittingData d where
  eps := D.eps
  eps_pos := D.eps_pos
  x := D.x
  v := D.v
  t := D.t
  initialLink := fun e f => ∃ first second : data.incidence.BottomEnd,
    first.val = e ∧ second.val = f ∧ Sym2.mk first second ∈ data.links.linkPairFinset
  initialLink_symm := by
    rintro e f ⟨first, second, firstAt, secondAt, linked⟩
    refine ⟨second, first, secondAt, firstAt, ?_⟩
    simpa only [Sym2.eq_swap] using linked
  precedesCut := fun _ _ => False
  freeEndOrBondIn := fun _ _ => False
  layer := fun atom => (data.layers.atomLayer atom).val

private theorem sourceData_link_iff (data : MoleculeData) {d : ℕ}
    (D : data.incidence.SplittingData d) (first second : data.incidence.BottomEnd) :
    (q97ActualFreeSparseSourceData data D).initialLink first.val second.val ↔
      Sym2.mk first second ∈ data.links.linkPairFinset := by
  constructor
  · rintro ⟨a, b, sameA, sameB, linked⟩
    have aEq : a = first := Subtype.ext sameA
    have bEq : b = second := Subtype.ext sameB
    simpa only [aEq, bEq] using linked
  · intro linked
    exact ⟨first, second, rfl, rfl, linked⟩

private theorem full_no_top_fixed (M : RawIncidence) (full : M.IsFull) :
    M.NoCTopFixedEndIn Finset.univ Finset.univ := by
  intro port _member _kind _side fixed
  rw [M.portForm_of_intact (M.segmentIntact_univ _)] at fixed
  exact M.isFull_iff_no_fixedEnd.mp full _ fixed

private theorem compose_certified {M : RawIncidence} {V : Type} [MeasurableSpace V] :
    ∀ (tree : OperationTree M V) (next : tree.Branch → OperationTree M V),
      SplitCertified tree → (∀ branch, SplitCertified (next branch)) →
      SplitCertified (q1217RefinementTreeCompose tree next)
  | .leaf, _, _, certified => certified .leaf
  | .cut _ _ tree, next, certified, tails =>
      compose_certified tree (fun branch => next (.cut branch)) certified
        (fun branch => tails (.cut branch))
  | .split _ _ trees, next, certified, tails =>
      ⟨certified.1, certified.2.1, fun j =>
        compose_certified (trees j) (fun branch => next (.split j branch))
          (certified.2.2 j) (fun branch => tails (.split j branch))⟩

private def profileOperations (F : MoleculeData) (wf : F.WellFormed)
    (mol : F.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    OperationTree F.incidence (Definition94Variables d F.incidence) :=
  .split (q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).numCases
    (fun code => {state | (q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).Part code state})
    (fun _ => .leaf)

private theorem profileOperations_certified (F : MoleculeData) (wf : F.WellFormed)
    (mol : F.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    SplitCertified (profileOperations F wf mol d epsilon) :=
  ⟨(q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).existsUnique_part,
    fun code => (measurableSet_singleton code).preimage
      (q1217_actual_primitive_port_cell_splitting_measurable F wf mol d epsilon),
    fun _ => True.intro⟩

private theorem profileOperations_legal (F : MoleculeData) (wf : F.WellFormed)
    (mol : F.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ)
    (state : OperationTree.State F.incidence (Definition94Variables d F.incidence))
    (branch : (profileOperations F wf mol d epsilon).Branch) : branch.Legal state := by
  cases branch with
  | split _ branch =>
      cases branch
      exact ⟨(q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).existsUnique_part,
        True.intro⟩

private theorem profileOperations_cases (F : MoleculeData) (wf : F.WellFormed)
    (mol : F.incidence.CutMolecule) (d : ℕ) (epsilon : ℝ) :
    (profileOperations F wf mol d epsilon).subCases =
      (q1217ActualPrimitivePortCellSplitting F wf mol d epsilon).numCases := by
  simp only [profileOperations, OperationTree.subCases, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

private theorem elementary_card_le_two {M : RawIncidence} {X : M.CutComponent}
    (elementary : X.IsElementary) : X.atoms.card ≤ 2 := by
  rcases elementary with ⟨n, atoms, _⟩ | ⟨n, atoms, _⟩ | ⟨n, atoms, _⟩ |
    ⟨m, n, different, atoms, _⟩ | ⟨m, n, different, atoms, _⟩
  · rw [atoms]; simp
  · rw [atoms]; simp
  · rw [atoms]; simp
  · rw [atoms, Finset.card_pair different]
  · rw [atoms, Finset.card_pair different]

private theorem tally_small_inventory {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (T : M.proposition1217Tally)
    (noExceptional : ∀ sa ∈ T.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2) :
    ∀ X ∈ q1217TallyComponents T,
      X.atoms.card ≤ 2 ∧ ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour := by
  intro X member
  have elementary := q1217_actual_tally_component_elementary path acyclic regular T member
  obtain ⟨sa, atStep, rfl⟩ := List.mem_map.mp member
  refine ⟨elementary_card_le_two elementary, ?_, ?_⟩
  · intro bad
    exact (noExceptional sa atStep).1
      ((CutComponent.piece_remainderOf_isThirtyThreeB_iff M path acyclic regular sa.1 sa.2).mp bad)
  · intro bad
    exact (noExceptional sa atStep).2
      ((CutComponent.piece_remainderOf_isFortyFour_iff M path acyclic regular sa.1 sa.2).mp bad)

private theorem good_restrict {M : RawIncidence} {d : ℕ} {ctx : GoodnessContext d M}
    {R : Set (Definition94Variables d M)} (subset : R ⊆ ctx.restriction)
    {earlier : M.CutMolecule} {Y : M.CutComponent} (good : ctx.IsGood earlier Y) :
    ({ ctx with restriction := R } : GoodnessContext d M).IsGood earlier Y := by
  rcases good with h | h | h | h | h
  · apply Or.inl
    obtain ⟨shape, n, atoms, e1, fixed, owner, cases⟩ := h
    refine ⟨shape, n, atoms, e1, fixed, owner, ?_⟩
    rcases cases with ⟨n', p, prior, time | rest⟩ | ⟨ei, ej, ends, velocity | position | linked⟩
    · exact Or.inl ⟨n', p, prior, Or.inl (fun z hz => time z (subset hz))⟩
    · obtain ⟨e, free, atN, serial, position | linked⟩ := rest
      · exact Or.inl ⟨n', p, prior, Or.inr ⟨e, free, atN, serial,
          Or.inl (fun z hz => position z (subset hz))⟩⟩
      · exact Or.inl ⟨n', p, prior, Or.inr ⟨e, free, atN, serial, Or.inr linked⟩⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inl (fun z hz => velocity z (subset hz))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inl (fun z hz => position z (subset hz)))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inr linked)⟩
  · apply Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, e, e', fixed, owner, fixed', owner', cases⟩ := h
    refine ⟨shape, n, n', diff, atoms, e, e', fixed, owner, fixed', owner', ?_⟩
    rcases cases with position | velocity | time | layers
    · exact Or.inl (fun z hz => position z (subset hz))
    · exact Or.inr (Or.inl (fun z hz => velocity z (subset hz)))
    · exact Or.inr (Or.inr (Or.inl (fun z hz => time z (subset hz))))
    · exact Or.inr (Or.inr (Or.inr layers))
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, kind, kind', ⟨a, member, ei, ej, ends, velocity⟩, time⟩ := h
    exact ⟨shape, n, n', diff, atoms, kind, kind',
      ⟨a, member, ei, ej, ends, fun z hz => velocity z (subset hz)⟩,
      fun z hz => time z (subset hz)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    obtain ⟨shape, n, n', diff, atoms, e, e', free, owner, free', owner', becomes, position, velocity⟩ := h
    exact ⟨shape, n, n', diff, atoms, e, e', free, owner, free', owner', becomes,
      (fun z hz => position z (subset hz)), fun z hz => velocity z (subset hz)⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    obtain ⟨shape, n, atoms, cases⟩ := h
    refine ⟨shape, n, atoms, ?_⟩
    rcases cases with ⟨n', p, prior, e, free, owner, position | linked⟩ |
      ⟨ei, ej, ends, velocity | position | linked⟩
    · exact Or.inl ⟨n', p, prior, e, free, owner, Or.inl (fun z hz => position z (subset hz))⟩
    · exact Or.inl ⟨n', p, prior, e, free, owner, Or.inr linked⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inl (fun z hz => velocity z (subset hz))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inl (fun z hz => position z (subset hz)))⟩
    · exact Or.inr ⟨ei, ej, ends, Or.inr (Or.inr linked)⟩

private theorem corrected_good_restrict {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) {ctx : GoodnessContext d data.incidence}
    {R : Set (Definition94Variables d data.incidence)} (subset : R ⊆ ctx.restriction)
    {earlier : data.incidence.CutMolecule} {X : data.incidence.CutComponent}
    (good : InitialGainGoodness.Component.IsGood gain ctx earlier X) :
    InitialGainGoodness.Component.IsGood gain ({ ctx with restriction := R }) earlier X := by
  rcases good with old | marked
  · exact Or.inl (good_restrict subset old)
  · exact Or.inr marked

private theorem good_positions_profile_mono {data : MoleculeData} {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (output : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (cell : Set (Definition94Variables d data.incidence)) :
    q1217ActualRefinementGoodPositions gain ctx output ⊆
      q1217ActualRefinementGoodPositions gain ctx ⟨output.molecule, output.restriction ∩ cell⟩ := by
  intro i member
  dsimp only [q1217ActualRefinementGoodPositions] at member ⊢
  obtain ⟨inRange, X, atX, good⟩ := Finset.mem_filter.mp member
  exact Finset.mem_filter.mpr ⟨inRange, X, atX,
    corrected_good_restrict gain Set.inter_subset_left good⟩

private theorem initial_old_good_le_final_corrected
    {data : MoleculeData} {d : ℕ} (gain : InitialGainSet data)
    (ctx : GoodnessContext d data.incidence) (T : data.incidence.proposition1217Tally)
    (output : OperationTree.State data.incidence (Definition94Variables d data.incidence))
    (index : ℕ → ℕ) (increasing : StrictMono index)
    (kept : ∀ j Y, (q1217TallyComponents T)[j]? = some Y →
      InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
        ∃ Z, output.molecule[index j]? = some Z ∧
          InitialGainGoodness.Component.IsGood gain
            ({ ctx with restriction := output.restriction } : GoodnessContext d data.incidence)
            (output.molecule.take (index j)) Z) :
    ctx.goodCount (q1217TallyComponents T) ≤
      (q1217ActualRefinementGoodPositions gain ctx output).card := by
  have imageSubset : (ctx.goodIndices (q1217TallyComponents T)).image index ⊆
      q1217ActualRefinementGoodPositions gain ctx output := by
    intro position member
    obtain ⟨j, goodPosition, rfl⟩ := Finset.mem_image.mp member
    dsimp only [GoodnessContext.goodIndices] at goodPosition
    obtain ⟨Y, atY, oldGood⟩ := (Finset.mem_filter.mp goodPosition).2
    obtain ⟨Z, atZ, corrected⟩ := kept j Y atY
      (InitialGainGoodness.Component.good_of_old gain ctx oldGood)
    dsimp only [q1217ActualRefinementGoodPositions]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp atZ).1, Z, atZ, corrected⟩
  have cardinal := Finset.card_le_card imageSubset
  rw [Finset.card_image_of_injective _ increasing.injective] at cardinal
  exact (ctx.goodCount_eq_card_goodIndices (q1217TallyComponents T)).trans_le cardinal

/-- The original corrected-rho threshold bounds the number of fixed good
witnesses inspected on each actual sparse cell. The chosen tally does not
read a state; each continuation keeps its own literal cell and original
gain restriction. The conclusion supplies the real parent cutting phase,
not a (9.51), whole-word or Four/EMPTY budget. -/
theorem actual_leaf_free_sparse_stopping
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (constants : CombinationConstants) :
    let N := word.target leaf.1
    let wf : N.WellFormed := (word.trace leaf.1).target_wellFormed
    let F := generalCutOutputData N wf A true
    let wfF : F.WellFormed := generalCutOutputData_wellFormed N wf A true
    let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) sourceD
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let R : Set (Definition94Variables d F.incidence) :=
      (q1217ActualOutputState N wf A true d ∘ (word.trace leaf.1).stateTransport) '' originalBase
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    freeD.eps = epsilon ∧ ∃ T : F.incidence.proposition1217Tally,
      T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ F.incidence.bondComponentNumber Finset.univ ∧
      (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
        F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
        F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (let splitting := q1217ActualSparseWitnessSplitting freeD T k
       let cell := fun index : Fin splitting.numCases =>
         R ∩ {state | splitting.Part index state}
       let ctx := fun index : Fin splitting.numCases =>
         (⟨epsilon, cell index, F.links, F.layers⟩ : GoodnessContext d F.incidence)
       splitting.numCases ≤
         (T.start.card * (30 * F.incidence.atomCount ^ 3 * F.incidence.portCount ^ 3) + 1) ^ k ∧
       (∀ index, q1217SparseWitnessCount
           ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) < k →
         ∀ state ∈ cell index,
           T.goodCount (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD state) T) =
             q1217SparseWitnessCount
               ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) ∧
           ∀ sa ∈ T.steps, F.incidence.IsGoodPiece sa.1 sa.2
             (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD state) T) →
             ∃ (slot : Fin k) (step : T.steps.toFinset) (witness : q1217GoodWitness F.incidence),
               ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) slot =
                 some (step, witness) ∧ step.val = sa) ∧
       ∃ refiner : Fin splitting.numCases →
           OperationTree F.incidence (Definition94Variables d F.incidence),
         (∀ index, (refiner index).subCases ≤ 2 ^ Fintype.card F.incidence.Atom ∧
           SplitCertified (refiner index) ∧
           ∀ branch : (refiner index).Branch,
             let output := branch.run ⟨q1217TallyComponents T, cell index⟩
             let outputCtx : GoodnessContext d F.incidence :=
               { ctx index with restriction := output.restriction }
             branch.Legal ⟨q1217TallyComponents T, cell index⟩ ∧ output.molecule.Sound ∧
             output.restriction ⊆ cell index ∧
             (∀ X ∈ output.molecule, X.IsElementary) ∧
             GoodnessContext.fourCount output.molecule = T.fourCount ∧
             (q1217ActualRefinementChargedPositions gain (ctx index)
               ⟨q1217TallyComponents T, cell index⟩).card ≤
                 (q1217ActualRefinementChargedPositions gain (ctx index) output).card ∧
             (∀ (i : ℕ) (X : F.incidence.CutComponent),
               List.get?Internal output.molecule i = some X → X.IsThirtyThreeA →
               ∀ n n', X.atoms = {n, n'} → F.incidence.OvParent n n' →
                 ¬ F.incidence.PrimitivePair F.layers n n' →
                 InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
             (∃ position : ℕ → ℕ, StrictMono position ∧
               ∀ (j : ℕ) (Y : F.incidence.CutComponent),
               List.get?Internal (q1217TallyComponents T) j = some Y →
               InitialGainGoodness.Component.IsGood gain (ctx index)
                 ((q1217TallyComponents T).take j) Y →
                 ∃ Z : F.incidence.CutComponent,
                   List.get?Internal output.molecule (position j) = some Z ∧
                   InitialGainGoodness.Component.IsGood gain outputCtx
                     (output.molecule.take (position j)) Z)) ∧
         (let next := fun index : Fin splitting.numCases =>
            q1217RefinementTreeCompose (refiner index) (fun branch =>
              OperationTree.split
                (q1217ActualPrimitivePortCellSplitting F wfF
                  (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule d epsilon).numCases
                (fun code => {state | (q1217ActualPrimitivePortCellSplitting F wfF
                  (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule d epsilon).Part code state})
                (fun _ => .leaf))
          let program := q1217RefinementTreeCompose
            (OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
              (T.steps.map Prod.snd) 0)
            (fun _ => OperationTree.split splitting.numCases
              (fun index => {state | splitting.Part index state}) next)
          let initialFree : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
            ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩
          (∀ native : program.Branch,
            ∃ index : Fin splitting.numCases, ∃ refined : (refiner index).Branch,
              let refinedOutput := refined.run ⟨q1217TallyComponents T, cell index⟩
              ∃ profile : Fin (q1217ActualPrimitivePortCellSplitting F wfF
                  refinedOutput.molecule d epsilon).numCases,
                let output := native.run initialFree
                output = ⟨refinedOutput.molecule, refinedOutput.restriction ∩
                  {state | (q1217ActualPrimitivePortCellSplitting F wfF
                    refinedOutput.molecule d epsilon).Part profile state}⟩ ∧
                output.restriction ⊆ cell index ∧
                (∀ X ∈ output.molecule, X.atoms.card ≤ 2 ∧
                  ¬ X.IsThirtyThreeB ∧ ¬ X.IsFortyFour) ∧
                (∀ X ∈ output.molecule, X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) ∧
                (output.restriction.Nonempty →
                  q1217SparseWitnessCount
                    ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) = k →
                  constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) <
                    ((q1217ActualRefinementGoodPositions gain (ctx index) output).card : ℝ))) ∧
          (let full := (word.trace leaf.1).target_isFull input.full
           let readAll := q1217ActualOutputState N wf A true d ∘
             definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full
           ∃ phase : CutStaged d (.leaf N wf),
             (CutStaged.normalize phase).subCases = program.subCases ∧
             (CutStaged.normalize phase).subCases ≤
               splitting.numCases * 8 ^ Fintype.card source.molecule.data.incidence.Atom ∧
             SplitCertified (CutStaged.normalize phase) ∧
             ∀ branch : (CutStaged.normalize phase).Branch,
               branch.Legal (initialState (d := d) N) ∧
               ∃ native : program.Branch,
                 native.Legal initialFree ∧
                 OperationTree.P818.Branch.cells branch =
                   readAll ⁻¹' OperationTree.P818.Branch.cells native ∧
                 OperationTree.P818.Branch.cutList branch =
                   (@ite (List (ℕ × Finset (word.target leaf.1).incidence.Atom))
                     ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅)
                     (Classical.propDecidable
                       ((Finset.univ : Finset (word.target leaf.1).incidence.Atom) ≠ ∅))
                     [(0, A)] []) ++
                     (OperationTree.P818.Branch.cutList native).map
                       (fun cut => (cut.1, cut.2.map (outputAtomEmbedding N wf A true)))))) := by
  intro N wf F wfF sourceD nativeD freeD originalBase R gain k
  obtain ⟨full, regular, forest, constant, monotone⟩ :=
    actual_leaf_free_refinement_inputs parameters member input word leaf A
  have fullF := generalCutOutput_free_isFull N wf A full
  have regularF := generalCutOutputData_isRegular N wf A regular true
  have noTwo := q1218_actual_prefix_noTwo (word.trace leaf.1) member.2.noTwoOvSegments
  have noTwoF := p1218_actual_output_noTwoOvSegments N wf noTwo A true
  have noTop := full_no_top_fixed F.incidence fullF
  obtain ⟨steps, fin, T, upTrace, _terminal, whole, recorded, four, _good⟩ :=
    proposition1218_up_exists_complete_tally wfF.linePathWellFormed wfF.parentAcyclic
      regularF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts noTwoF Finset.univ noTop
  have inv : F.incidence.UpInvariant (⟨Finset.univ, ∅, ∅⟩ : UpState F.incidence) :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun atom equal => False.elim ((Finset.singleton_ne_empty atom) equal.symm)⟩
  have mono : F.incidence.MonoProperty (⟨Finset.univ, ∅, ∅⟩ : UpState F.incidence) := by
    constructor
    · intro port belongs
      simp only [Finset.empty_sdiff, Finset.notMem_empty] at belongs
    · simpa only [Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  have fourBound : T.fourCount ≤ F.incidence.bondComponentNumber Finset.univ := by
    rw [four]
    have charged := F.incidence.toyUpTrace_count_le_full_components
      wfF.linePathWellFormed wfF.parentAcyclic regularF wfF.atomsHaveTwoTopPorts
        wfF.atomsHaveTwoBottomPorts upTrace.upTrace inv mono
    exact charged.trans (by
      rw [← F.incidence.def128_card_bondComponent, ← Finset.card_univ]
      exact Finset.card_filter_le _ _)
  have zeroCounters := proposition1218_upRun_tally_exceptionalCounts_eq_zero
    wfF.linePathWellFormed wfF.parentAcyclic regularF wfF.atomsHaveTwoTopPorts
      wfF.atomsHaveTwoBottomPorts noTwoF upTrace inv mono recorded
  have noExceptional := proposition1218_upRun_tally_noExceptional wfF.linePathWellFormed
    wfF.parentAcyclic regularF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts
      noTwoF upTrace inv mono recorded
  have shapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa belongs
    rcases T.elementary sa belongs with two | three | four | pair | fortyFour
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · by_cases pairA : F.incidence.PieceIsThirtyThreeA sa.1 sa.2
      · exact Or.inr (Or.inr (Or.inr pairA))
      · exact ((noExceptional sa belongs).1 ⟨pair, pairA⟩).elim
    · exact ((noExceptional sa belongs).2 fortyFour).elim
  have initialSmall := tally_small_inventory wfF.linePathWellFormed wfF.parentAcyclic regularF T noExceptional
  have epsilonRead : freeD.eps = epsilon := by
    change originalD.eps = epsilon
    exact originalEpsilon
  have nativeLinks : ∀ e f : N.incidence.Edge, nativeD.initialLink e f →
      ∃ first second : N.incidence.BottomEnd, first.val = e ∧ second.val = f ∧
        Sym2.mk first second ∈ N.links.linkPairFinset := by
    rintro e f ⟨first, second, firstAt, secondAt, linked⟩
    refine ⟨first, second, firstAt, secondAt, ?_⟩
    apply (q1218_actual_prefix_splittingData_originalLinks (word.trace leaf.1) sourceD
      (sourceData_link_iff source.molecule.data originalD) first second).mp
    exact ⟨first, second, rfl, rfl, linked⟩
  have nativeLayers : ∀ atom : N.incidence.Atom,
      nativeD.layer atom = (N.layers.atomLayer atom).val := by
    intro atom
    change (source.molecule.data.layers.atomLayer
      ((word.trace leaf.1).retainedAtomEmbedding atom)).val = (N.layers.atomLayer atom).val
    obtain ⟨bounds, read⟩ := (word.trace leaf.1).atomLayer_retainedAtomEmbedding
    simpa only [AtomLayer.val_cast] using (congrArg Subtype.val (read atom)).symm
  have freeLinks : ∀ p q : F.incidence.Port,
      freeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
        LinksEdges F.links (F.incidence.portEdge p) (F.incidence.portEdge q) := by
    intro p q linked
    exact q1217_actual_output_linksEdges N wf A true nativeD nativeLinks _ _ linked
  have freeLayers : ∀ atom : F.incidence.Atom,
      freeD.layer atom = (F.layers.atomLayer atom).val :=
    q1217_actual_output_layer_reader N wf A true nativeD nativeLayers
  refine ⟨epsilonRead, T, whole, zeroCounters.1, zeroCounters.2, fourBound, shapes, ?_⟩
  intro splitting cell ctx
  have cellsSubset (index : Fin splitting.numCases) : cell index ⊆ R := Set.inter_subset_left
  have refinersExist (index : Fin splitting.numCases) :=
    q1217_actual_free_finite_ov_certified_charge_refinement N wf regular full forest A
      freeD epsilon (cell index) gain
      (fun state belongs e f same => constant state (cellsSubset index belongs) e f same)
      (fun state belongs => monotone state (cellsSubset index belongs)) T whole
  choose refiner refinerBound refinerCertified refinerOutputs using refinersExist
  refine ⟨q1217_actual_sparse_witness_splitting_cost freeD T k, ?_,
    refiner, fun index => ⟨refinerBound index, refinerCertified index, refinerOutputs index⟩, ?_⟩
  · intro index unfilled state belongs
    exact q1217_actual_sparse_witness_unfilled_cell_coverage freeD T k index unfilled
      state belongs.2
  intro next program initialFree
  let profiles := fun index : Fin splitting.numCases => fun branch : (refiner index).Branch =>
    profileOperations F wfF (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule d epsilon
  have nextCertified (index : Fin splitting.numCases) : SplitCertified (next index) :=
    compose_certified (refiner index) (profiles index) (refinerCertified index)
      (fun branch => profileOperations_certified F wfF
        (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule d epsilon)
  have nextLegal (index : Fin splitting.numCases) (branch : (next index).Branch) :
      branch.Legal ⟨q1217TallyComponents T, cell index⟩ := by
    obtain ⟨before, after, _same, legal⟩ := q1217_refinement_tree_compose_decode
      (refiner index) (profiles index) branch ⟨q1217TallyComponents T, cell index⟩
    exact legal.mpr ⟨(refinerOutputs index before).1,
      profileOperations_legal F wfF (before.run ⟨q1217TallyComponents T, cell index⟩).molecule
        d epsilon (before.run ⟨q1217TallyComponents T, cell index⟩) after⟩
  have nextCost (index : Fin splitting.numCases) :
      (next index).subCases ≤ 8 ^ Fintype.card F.incidence.Atom := by
    have profileCost : ∀ branch : (refiner index).Branch,
        (profiles index branch).subCases ≤ 4 ^ Fintype.card F.incidence.Atom := by
      intro branch
      rw [profileOperations_cases]
      exact q1217_actual_primitive_port_cell_splitting_cost F wfF
        (branch.run ⟨q1217TallyComponents T, cell index⟩).molecule
        (refinerOutputs index branch).2.1 d epsilon
    calc
      (next index).subCases ≤ (refiner index).subCases * 4 ^ Fintype.card F.incidence.Atom :=
        q1217_refinement_tree_compose_subCases (refiner index) (profiles index) _ profileCost
      _ ≤ 2 ^ Fintype.card F.incidence.Atom * 4 ^ Fintype.card F.incidence.Atom :=
        Nat.mul_le_mul_right _ (refinerBound index)
      _ = 8 ^ Fintype.card F.incidence.Atom := by
        rw [← mul_pow]
        norm_num
  let sparse : OperationTree F.incidence (Definition94Variables d F.incidence) :=
    .split splitting.numCases (fun index => {state | splitting.Part index state}) next
  have sparseCertified : SplitCertified sparse :=
    ⟨splitting.existsUnique_part,
      fun index => (measurableSet_singleton index).preimage
        (q1217_actual_sparse_witness_splitting_measurable freeD T k), nextCertified⟩
  have sparseLegal (branch : sparse.Branch) : branch.Legal ⟨q1217TallyComponents T, R⟩ := by
    dsimp only [sparse] at branch ⊢
    cases branch with
    | split index tail => exact ⟨splitting.existsUnique_part, nextLegal index tail⟩
  have sparseCost : sparse.subCases ≤ splitting.numCases * 8 ^ Fintype.card F.incidence.Atom := by
    change (∑ index : Fin splitting.numCases, (next index).subCases) ≤ _
    calc
      (∑ index : Fin splitting.numCases, (next index).subCases) ≤
          ∑ _index : Fin splitting.numCases, 8 ^ Fintype.card F.incidence.Atom :=
        Finset.sum_le_sum (fun index _ => nextCost index)
      _ = splitting.numCases * 8 ^ Fintype.card F.incidence.Atom := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let tally := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
    (T.steps.map Prod.snd) 0
  obtain ⟨cutting, tallyCases, tallyLegal, tallyRun⟩ :=
    q1217_actual_tally_operation (Definition94Variables d F.incidence) T R
  rw [whole] at tallyLegal tallyRun
  have designated (branch : tally.Branch) :
      branch = OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
        (T.steps.map Prod.snd) 0 :=
    (eq_cuttingBranch tally cutting branch).trans
      (eq_cuttingBranch tally cutting
        (OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
          (T.steps.map Prod.snd) 0)).symm
  have programLegal (branch : program.Branch) : branch.Legal initialFree := by
    obtain ⟨before, after, _same, legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => sparse) branch initialFree
    rw [designated before] at legal
    exact legal.mpr ⟨tallyLegal, by rw [tallyRun]; exact sparseLegal after⟩
  have tallyCertified : SplitCertified tally := splitCertified_of_isCuttingSequence tally cutting
  have programCertified : SplitCertified program :=
    compose_certified tally (fun _ => sparse) tallyCertified (fun _ => sparseCertified)
  have programCost : program.subCases ≤ splitting.numCases * 8 ^ Fintype.card F.incidence.Atom := by
    have bound := q1217_refinement_tree_compose_subCases tally (fun _ => sparse)
      (splitting.numCases * 8 ^ Fintype.card F.incidence.Atom) (fun _ => sparseCost)
    simpa only [program, tally, sparse, tallyCases, one_mul] using bound
  constructor
  · intro native
    obtain ⟨before, after, same, _legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => sparse) native initialFree
    rw [designated before, tallyRun] at same
    dsimp only [sparse] at after same
    cases after with
    | split index tail =>
        obtain ⟨refined, profiled, refinedSame, _refinedLegal⟩ :=
          q1217_refinement_tree_compose_decode (refiner index) (profiles index) tail
            ⟨q1217TallyComponents T, cell index⟩
        dsimp only [profiles, profileOperations] at profiled refinedSame
        cases profiled with
        | split profile last =>
            cases last
            let refinedOutput := refined.run ⟨q1217TallyComponents T, cell index⟩
            let profileCell := {state | (q1217ActualPrimitivePortCellSplitting F wfF
              refinedOutput.molecule d epsilon).Part profile state}
            have outputSame : native.run initialFree =
                ⟨refinedOutput.molecule, refinedOutput.restriction ∩ profileCell⟩ :=
              same.trans refinedSame
            obtain ⟨legal, _sound, restricted, elementary, _four, _charged, _finished,
              position, increasing, kept⟩ := refinerOutputs index refined
            have initialToRefined := initial_old_good_le_final_corrected gain (ctx index) T
              refinedOutput position increasing kept
            have profileMonotone := Finset.card_le_card
              (good_positions_profile_mono gain (ctx index) refinedOutput profileCell)
            have inventory := q1217_actual_legal_small_piece_preservation refined
              ⟨q1217TallyComponents T, cell index⟩ legal initialSmall
            have allowed := q1217_actual_legal_small_piece_allowed_shapes refined
              ⟨q1217TallyComponents T, cell index⟩ legal initialSmall elementary
            refine ⟨index, refined, profile, outputSame, ?_, ?_, ?_, ?_⟩
            · rw [outputSame]
              exact Set.inter_subset_left.trans restricted
            · rw [outputSame]
              exact inventory
            · rw [outputSame]
              exact allowed
            · intro present filled
              obtain ⟨point, belongs⟩ := present
              have pointCell : point ∈ cell index := by
                rw [outputSame] at belongs
                exact restricted belongs.1
              have uniform : ∀ state ∈ cell index,
                  q1217SparseWitnessAdmissible freeD T
                    ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) state :=
                fun state member => q1217_actual_sparse_witness_part_admissible
                  freeD T k index state member.2
              have initialCount := q1217_actual_sparse_count_le_context_good wfF.linePathWellFormed
                wfF.parentAcyclic regularF freeD T (ctx index) epsilonRead.symm freeLinks
                freeLayers shapes
                ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index)
                ⟨point, pointCell⟩ uniform
              rw [filled] at initialCount
              have finalCount : k ≤
                  (q1217ActualRefinementGoodPositions gain (ctx index) (native.run initialFree)).card := by
                rw [outputSame]
                exact initialCount.trans (initialToRefined.trans profileMonotone)
              exact (q97_primitive_port_witness_rho_threshold_gt source constants).trans_le
                (by exact_mod_cast finalCount)
  · intro originalFull readAll
    obtain ⟨phase, exactCases, certified, branches⟩ :=
      actual_free_program_staged_transport N wf originalFull A d R program programCertified programLegal
    let embed := (outputAtomEmbedding N wf A true).trans (word.trace leaf.1).retainedAtomEmbedding
    have atomBound : Fintype.card F.incidence.Atom ≤
        Fintype.card source.molecule.data.incidence.Atom :=
      Fintype.card_le_of_injective embed embed.injective
    refine ⟨phase, exactCases, ?_, certified, ?_⟩
    · rw [exactCases]
      exact programCost.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) atomBound))
    · intro branch
      obtain ⟨legal, native, nativeLegal, cells, cuts⟩ := branches branch
      refine ⟨legal, native, nativeLegal, cells, ?_⟩
      by_cases nonempty : (Finset.univ : Finset N.incidence.Atom) ≠ ∅
      · simpa only [N, ite_eq_left nonempty] using cuts
      · simpa only [N, ite_eq_right nonempty] using cuts

end
end Boltzmann.HardSphere.Proposition97Qualified
