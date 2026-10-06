module

public import Boltzmann.Estimates.Prop1217ChoiceOneActualTally
public import Boltzmann.Estimates.Prop1217OriginalLayerComponentGeometry
public import Boltzmann.Estimates.Prop1217SourcePairActualFree
public import Boltzmann.Estimates.Prop1217ActualTallyOperation
public import Boltzmann.Molecule.ActualOffLayerAuxiliary
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTally
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem prefix_forests {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest trace.source_wellFormed layer) :
    ∀ layer, target.ExactLayerClusterGraphIsForest trace.target_wellFormed layer := by
  revert forest
  induction trace with
  | done data wf => intro forest; exact forest
  | @step source middle target first rest ih =>
    intro forest
    apply ih
    intro layer
    let original := AtomLayer.cast first.bounds_eq.symm layer
    have castBack : AtomLayer.cast first.bounds_eq original = layer := by
      apply Subtype.ext
      simp only [original, AtomLayer.val_cast]
    by_cases same : source.layers.atomLayer first.site.atom = original
    · simpa only [castBack] using
        first.exactLayerClusterGraphIsForest_target original same (forest original)
    · simpa only [castBack] using
        (first.exactLayerClusterGraphIsForest_iff_of_site_ne original same).mp (forest original)

/-- A real original primitive strong pair produces Choice1 on its
actual original layer component. Its one raw44 gain is counted once;
the signed-Q marked44 estimate is a subsequent physical consumer. -/
theorem q1217_original_component_choice_one_tally_of_source_forests
    (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer N.data.layers.bounds)
    (component : N.data.incidence.BondComponent (N.data.layers.atomsAt layer))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d) :
    let A := N.data.incidence.componentOfClass (N.data.layers.atomsAt layer) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    ∀ n n' : N.data.incidence.Atom, n ∈ A → n' ∈ A →
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D n n' →
      N.data.incidence.PrimitivePair N.data.layers n n' →
      ∃ (nativeN nativeN' : F.incidence.Atom) (T : F.incidence.proposition1217Tally),
        (atoms nativeN).val = n ∧ (atoms nativeN').val = n' ∧
        T.start = Finset.univ ∧ 1 ≤ T.goodCount nativeD ∧ T.fourCount = 0 ∧
        T.fortyFourCount = 1 ∧ T.thirtyThreeBCount = 0 ∧
        T.steps.head? = some (Finset.univ, {nativeN, nativeN'}) ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), {point}⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, {point}⟩) := by
  intro A F atoms nativeD point n n' firstIn secondIn strong primitive
  obtain ⟨_nonempty, convex, connected⟩ :=
    q1217_original_layer_component_geometry N.data N.wellFormed layer component
  let nativeN := atoms.symm ⟨n, decide_eq_true firstIn⟩
  let nativeN' := atoms.symm ⟨n', decide_eq_true secondIn⟩
  have firstRead : (atoms nativeN).val = n := congrArg Subtype.val (atoms.apply_symm_apply _)
  have secondRead : (atoms nativeN').val = n' := congrArg Subtype.val (atoms.apply_symm_apply _)
  have nativeEvidence := q1217_source_primitive_strong_actual_free N.data N.wellFormed
    regular A convex D nativeN nativeN'
    (by change N.data.incidence.definition124IsStronglyDegenerate N.data.layers D
          (atoms nativeN).val (atoms nativeN').val
        rw [firstRead, secondRead]; exact strong)
    (by change N.data.incidence.PrimitivePair N.data.layers (atoms nativeN).val (atoms nativeN').val
        rw [firstRead, secondRead]; exact primitive)
  have forests := prefix_forests trace sourceForests
  obtain ⟨T, start, good, four, fortyFour, noB, head⟩ :=
    q1217_actual_free_choice_one_original_tally N.data N.wellFormed forests regular full noTwo
      A convex connected d nativeD nativeN nativeN' nativeEvidence.2 nativeEvidence.1
  refine ⟨nativeN, nativeN', T, firstRead, secondRead, start, good, four, fortyFour, noB, head, ?_⟩
  have operation := q1217_actual_tally_operation (Definition94Variables d F.incidence) T {point}
  simpa only [start] using operation


end Boltzmann.HardSphere
