module

public import Boltzmann.Estimates.Prop1217ActualUniformExceptionRunBudget
public import Boltzmann.Estimates.Prop1217CompletedLayerComponentCap
public import Boltzmann.Estimates.ActualLayerPrefixPreservation
public import Boltzmann.Molecule.InitialGainErrorRepresentative
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses

/-!
# SAME original uniform Choice13 Runs from the original SourceABC fields

The common source inputs are the original auxiliary forests and original
chosen-layer exact-cluster recollision caps. The actual completed prefix
produces its component recollision cap and native rank internally. They
are conclusions of the source proof, not assumptions on the final output.

The necessary literal Choice1 and SELECT closures replay one physical
point on a nonempty original support. Choice3 credits the entire original
support, with the same linked ports, family, selected components and Gamma.
Its result is the existing ActualUniformOriginalChoice13Runs structure.

Both genuine source wrappers supply these original fields. The regular
wrapper reads decorated ClauseA/C. The bounded-error wrapper keeps the
literal prefix strictly below the exceptional top, and reads only its
true lower ClauseA and all-layer ClauseC. Neither asserts old bottom D.
No density, final charge tree, target component cap or final gain budget
is supplied, and the original error top condition and epsilon loss stay
unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section

private theorem temporal_cap_to_raw_layer_component
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (Gamma : ℤ)
    (cap : ∀ component : (data.layerCutMoleculeData wf layer).incidence.MoleculeComponent,
      (data.layerCutMoleculeData wf layer).incidence.moleculeComponentRecollisionNumber
        (data.layerCutMoleculeData_wellFormed wf layer).bondOrientation component ≤ Gamma)
    (c : data.incidence.BondComponent (data.layers.atomsAt layer)) :
    data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.componentOfClass (data.layers.atomsAt layer) c) ≤ Gamma := by
  let M := data.incidence
  let S := data.layers.atomsAt layer
  let cut := data.layerCutMoleculeData wf layer
  let cutWF := data.layerCutMoleculeData_wellFormed wf layer
  let sole := data.layerCutSoleLayer layer
  let localAtoms := cut.layers.atomsAt sole
  let names := data.layerCutAtomEquivIdentity layer
  let anchor : M.AtomIn S := Quotient.out c
  let B := cut.incidence.def128CompOf localAtoms (names anchor)
  let index : cut.incidence.Atom → ℕ := fun b => if b ∈ B then 0 else 1
  have selected : (Finset.univ.filter fun b => index b = 0) = B := by
    ext b
    simp [index]
  have fiber : ActualLayerThinFiberTransport.namedThinFiber data wf layer index 0 =
      M.componentOfClass S c := by
    unfold ActualLayerThinFiberTransport.namedThinFiber
    rw [selected]
    ext x
    constructor
    · intro member
      obtain ⟨b, inB, same⟩ := Finset.mem_image.mp member
      let original : M.AtomIn S := names.symm b
      obtain ⟨_, _, nativePath⟩ :=
        (cut.incidence.def128_mem_compOf localAtoms (names anchor) b).mp inB
      have sourcePath : M.SameBondComponentWithin S original anchor := by
        apply (data.layerCutSameBondComponentWithin_iff wf layer original anchor).mp
        change cut.incidence.SameBondComponentWithin localAtoms
          ⟨names (names.symm b), _⟩ ⟨names anchor, _⟩
        simpa only [Equiv.apply_symm_apply] using nativePath
      rw [← same]
      apply (M.mem_componentOfClass S c _).mpr
      exact ⟨original.property,
        ((M.bondComponentMk_eq_iff S original anchor).mpr sourcePath).trans (Quotient.out_eq c)⟩
    · intro member
      obtain ⟨inS, owner⟩ := (M.mem_componentOfClass S c x).mp member
      let original : M.AtomIn S := ⟨x, inS⟩
      have sourcePath : M.SameBondComponentWithin S original anchor :=
        (M.bondComponentMk_eq_iff S original anchor).mp (owner.trans (Quotient.out_eq c).symm)
      have nativePath := (data.layerCutSameBondComponentWithin_iff wf layer original anchor).mpr sourcePath
      have inB : names original ∈ B := by
        apply (cut.incidence.def128_mem_compOf localAtoms (names anchor) (names original)).mpr
        exact ⟨(data.layerCutLayerAtomEquiv wf layer original).property,
          (data.layerCutLayerAtomEquiv wf layer anchor).property, nativePath⟩
      exact Finset.mem_image.mpr ⟨names original, inB,
        congrArg Subtype.val (names.symm_apply_apply original)⟩
  have allLocal : localAtoms = Finset.univ := by
    exact data.layerCutLayerData_atomsAt_soleLayer wf layer _
  have Bwhole : B = cut.incidence.def128CompOf Finset.univ (names anchor) := by
    dsimp only [B]
    rw [allLocal]
  have rank := ActualLayerThinFiberTransport.layerCutThinFiber_recollisionNumber_eq
    data wf layer index 0
  rw [fiber, selected, Bwhole, cutWF.def128CompOf_univ_eq_moleculeComponentAtoms] at rank
  exact rank.trans_le (cap _)

private theorem completed_source_layer_component_cap
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (sourceCaps : ∀ ell ∈ chosen, ∀ cluster : M.data.ExactLayerCluster ell,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed ell cluster ≤
        (parameters.recollisionCap : ℤ))
    (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (component : N.data.incidence.BondComponent
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) :
    let A := N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) component
    let F := generalCutOutputData N.data N.wellFormed A true
    N.data.incidence.recollisionNumber N.wellFormed.bondOrientation A ≤
        (parameters.recollisionCap : ℤ) ∧
      (F.incidence.bondCount : ℤ) - ((Finset.univ : Finset F.incidence.Atom).card : ℤ) + 1 ≤
        (parameters.recollisionCap : ℤ) := by
  intro A F
  have temporalCap := actualCompletedOriginalLayers_componentRecollision_le M N trace chosen.toList
    completed chosen.nodup_toList (fun ell _ => sourceForests ell)
    (parameters.recollisionCap : ℤ) (Int.natCast_nonneg _)
    (fun ell selected cluster => sourceCaps ell (by simpa using selected) cluster)
  have rawCap := temporal_cap_to_raw_layer_component N.data N.wellFormed
    (AtomLayer.cast trace.bounds_eq layer) (parameters.recollisionCap : ℤ)
    (temporalCap layer (by simpa using present)) component
  exact ⟨rawCap, (q1217_original_component_native_rank_le N.data N.wellFormed
    (AtomLayer.cast trace.bounds_eq layer) component).trans rawCap⟩

private theorem q124_component_choice_one_tally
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
  exact q1217_original_component_choice_one_tally_of_source_forests M N sourceForests
    trace layer component regular full noTwo D

/-- The original component's actual Choice1 tally and its native operation
produce one literal original Run. Its unique initial FortyFour piece is
proved from the original primitive pair; every later piece is normal.
All counters and the operation witness refer to the same generating tally. -/
private theorem q124_component_choice_one_run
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
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    ∀ n n' : N.data.incidence.Atom, n ∈ A → n' ∈ A →
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D n n' →
      N.data.incidence.PrimitivePair N.data.layers n n' →
      ∃ (nativeN nativeN' : F.incidence.Atom) (T : F.incidence.proposition1217Tally)
        (R : N.data.incidence.proposition1217Run),
        decode nativeN = n ∧ decode nativeN' = n' ∧
        T.start = Finset.univ ∧ 1 ≤ T.goodCount nativeD ∧ T.fourCount = 0 ∧
        T.fortyFourCount = 1 ∧ T.thirtyThreeBCount = 0 ∧
        T.steps.head? = some (Finset.univ, {nativeN, nativeN'}) ∧
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = T.steps.map
          (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = T.fourCount ∧ R.fourCount = 0 ∧
        R.steps.head? = some (Finset.univ, {n, n'}) ∧
        N.data.incidence.PieceIsFortyFour Finset.univ {n, n'} ∧
        ((CutComponent.remainderOf N.data.incidence Finset.univ).piece {n, n'}).IsFortyFour ∧
        R.steps.countP (fun sa => decide (N.data.incidence.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
        (∀ sa ∈ R.steps.tail, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps.tail,
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), {point}⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, {point}⟩) := by
  exact q1217_original_component_choice_one_run_of_source_forests M N sourceForests
    trace layer component regular full noTwo D

private theorem original_component_carrier_injective
    (M : RawIncidence) (L : Finset M.Atom) :
    Function.Injective (M.componentOfClass L) := by
  intro c c' same
  have here : (Quotient.out c).val ∈ M.componentOfClass L c :=
    (M.mem_componentOfClass L c _).mpr
      ⟨(Quotient.out c).property, Quotient.out_eq c⟩
  have there : (Quotient.out c).val ∈ M.componentOfClass L c' := same ▸ here
  obtain ⟨_inside, first⟩ := (M.mem_componentOfClass L c _).mp here
  obtain ⟨_inside', last⟩ := (M.mem_componentOfClass L c' _).mp there
  exact first.symm.trans last

/-- Choose one real pair in each original physical fiber, generate its
actual Choice1 Run, and assemble the same Runs on the original incidence.
The exact selected-component count is the actual FortyFour counter.
Each ledger entry retains its original pair and its rebased head. -/
private theorem q124_family_choice_one_run
    (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (trace : ODeletionPrefix M.data N.data)
    (layer : AtomLayer M.data.layers.bounds)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (onLayer : ∀ pr ∈ family,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
      (GoodnessContext.mk D.eps {((fun e => (D.x e, D.v e)), D.t)} N.data.links N.data.layers :
        GoodnessContext d N.data.incidence).ChoiceThreePortPair pr.1 pr.2) :
    let L := N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)
    let Component := N.data.incidence.BondComponent L
    let carrier := N.data.incidence.componentOfClass L
    let ctx : GoodnessContext d N.data.incidence :=
      ⟨D.eps, {((fun e => (D.x e, D.v e)), D.t)}, N.data.links, N.data.layers⟩
    ∃ (selected : Finset Component)
      (fiber : Component → Finset (N.data.incidence.Atom × N.data.incidence.Atom))
      (pair : Component → N.data.incidence.Atom × N.data.incidence.Atom)
      (runs : Component → N.data.incidence.proposition1217Run)
      (ledger : List (Component × Finset N.data.incidence.Atom))
      (R : N.data.incidence.proposition1217Run),
      family.card = ∑ c ∈ selected, (fiber c).card ∧
      (∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ family ∧
        ∀ pr ∈ fiber c, pr.1 ∈ carrier c ∧ pr.2 ∈ carrier c) ∧
      (∀ pr ∈ family, ∃ c ∈ selected, pr ∈ fiber c) ∧
      (∀ c c', c ≠ c' → Disjoint (fiber c) (fiber c')) ∧
      (∀ c ∈ selected,
        pair c ∈ fiber c ∧
        N.data.incidence.definition124IsStronglyDegenerate N.data.layers D (pair c).1 (pair c).2 ∧
        N.data.incidence.PrimitivePair N.data.layers (pair c).1 (pair c).2 ∧
        ctx.ChoiceThreePortPair (pair c).1 (pair c).2 ∧
        (runs c).start = Finset.univ ∧
        (runs c).remaining = Finset.univ \ carrier c ∧
        (runs c).fourCount = 0 ∧
        (runs c).steps.head? = some (Finset.univ, {(pair c).1, (pair c).2}) ∧
        N.data.incidence.PieceIsFortyFour Finset.univ {(pair c).1, (pair c).2} ∧
        (runs c).steps.countP
          (fun sa => decide (N.data.incidence.PieceIsFortyFour sa.1 sa.2)) = 1 ∧
        (∀ sa ∈ (runs c).steps.tail, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ (runs c).steps, sa.2 ⊆ carrier c)) ∧
      let G := selected.image carrier
      G.card = selected.card ∧
      N.data.incidence.proposition1218StageThreeSelectFamily Finset.univ L G ∧
      N.data.incidence.proposition1218StageThreeSelectTerminal Finset.univ L G ∧
      (ledger.map Prod.fst).toFinset = selected ∧ (ledger.map Prod.fst).Nodup ∧
      (∀ entry ∈ ledger,
        entry.1 ∈ selected ∧ entry.2 ⊆ (G.erase (carrier entry.1)).biUnion id) ∧
      R.start = Finset.univ ∧ R.remaining = Finset.univ \ G.biUnion id ∧
      R.fourCount = 0 ∧
      R.steps.countP (fun sa => decide (N.data.incidence.PieceIsFortyFour sa.1 sa.2)) = selected.card ∧
      R.steps = ledger.flatMap (fun entry =>
        (runs entry.1).steps.map (fun sa => (sa.1 \ entry.2, sa.2))) ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ G.biUnion id) ∧
      (∀ sa ∈ R.steps,
        (N.data.incidence.PieceIsTwo sa.1 sa.2 ∨ N.data.incidence.PieceIsThree sa.1 sa.2 ∨
          N.data.incidence.PieceIsFour sa.1 sa.2 ∨ N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∨
          N.data.incidence.PieceIsFortyFour sa.1 sa.2) ∧
      (∀ sa ∈ R.steps,
        (((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFortyFour) ∧
      (∀ entry ∈ ledger,
        (Finset.univ \ entry.2, {(pair entry.1).1, (pair entry.1).2}) ∈ R.steps ∧
        N.data.incidence.PieceIsFortyFour (Finset.univ \ entry.2)
          {(pair entry.1).1, (pair entry.1).2} ∧
        ((CutComponent.remainderOf N.data.incidence (Finset.univ \ entry.2)).piece
          {(pair entry.1).1, (pair entry.1).2}).IsFortyFour) := by
  exact q1217_completed_original_family_choice_one_run_of_source_forests M N sourceForests
    trace layer regular full noTwo D family onLayer evidence

private theorem native_segment_constant
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (support : Set (Definition94Variables d data.incidence))
    (constant : data.incidence.SegmentConstant support) :
    let F := generalCutOutputData data wf A true
    F.incidence.SegmentConstant ((q1217ActualOutputState data wf A true d) '' support) := by
  intro F z member e f same
  obtain ⟨source, sourceMember, rfl⟩ := member
  let realization := generalCutOutputRealization data wf A true
  have phase (edge : F.incidence.Edge) :
      (q1217ActualOutputState data wf A true d source).1 edge =
        source.1 (ActualCutClassReflection.originalEdge wf.linePathWellFormed
          wf.parentAcyclic A (realization.edgeEquiv.symm edge).val) := by
    exact ActualCutClassReflection.phaseReader_eq_original wf.linePathWellFormed
      wf.parentAcyclic A (realization.edgeEquiv.symm edge).val d source.1
  have originalSame := ActualCutClassReflection.originalEdge_sameClass
    wf.linePathWellFormed wf.parentAcyclic A
      (realization.sameMaximalOvSegment_reflect same)
  exact (phase e).trans ((constant source sourceMember _ _ originalSame).trans (phase f).symm)

private theorem up_components {M : RawIncidence} (T : M.proposition1217Tally)
    (steps : List (UpState M × Finset M.Atom))
    (recorded : T.steps = M.proposition1218UpCutSteps steps) :
    q1217TallyComponents T = M.upRunPieces steps := by
  rw [q1217TallyComponents, recorded]
  clear recorded T
  induction steps with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨st, A⟩ := entry
      by_cases empty : A = ∅
      · subst A
        rw [p1218_upCutSteps_cons_empty, upRunPieces, ite_eq_left rfl]
        exact ih
      · rw [p1218_upCutSteps_cons_nonempty st empty rest, List.map_cons,
          upRunPieces, ite_eq_right empty, ih]


private theorem uniform_component_numeric
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (sourceCaps : ∀ ell ∈ chosen, ∀ cluster : M.data.ExactLayerCluster ell,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed ell cluster ≤
        (parameters.recollisionCap : ℤ))
    (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (component : N.data.incidence.BondComponent
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support) :
    let A := N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let nativeR := (q1217ActualOutputState N.data N.wellFormed A true d) '' support
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, nativeR, F.links, F.layers⟩
    ∀ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A) →
      (∀ pr ∈ family,
        N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2) →
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        family.card ≤ ctx.goodCount (q1217TallyComponents T) + 2 * parameters.recollisionCap + 2 ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), nativeR⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, nativeR⟩) := by
  intro A F nativeD nativeR ctx family inside evidence apart
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  obtain ⟨nativeFamily, cardinal, exactImage, nativeApart⟩ :=
    q1217_original_pair_family_actual_free N.data N.wellFormed A family inside apart
  obtain ⟨nonempty, convex, connected⟩ := q1217_original_layer_component_geometry
    N.data N.wellFormed (AtomLayer.cast trace.bounds_eq layer) component
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull N.data N.wellFormed A full
  have noTwoF := p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
  have noTop : F.incidence.NoCTopFixedEnd := fun p _ _ =>
    (F.incidence.isFull_iff_no_fixedEnd).mp fullF (F.incidence.portEdge p)
  have wholeNonempty : (Finset.univ : Finset F.incidence.Atom).Nonempty := by
    obtain ⟨a, member⟩ := nonempty
    exact ⟨atoms.symm ⟨a, by simpa using member⟩, Finset.mem_univ _⟩
  have certificates : ∀ pr ∈ nativeFamily, ctx.ChoiceThreePortPair pr.1 pr.2 := by
    intro pr member
    have originalMember : (decode pr.1, decode pr.2) ∈ family := by
      rw [← exactImage]
      exact Finset.mem_image_of_mem _ member
    have originalPorts := q1217_actual_uniform_strong_pair_ports_choice_three N.data D support
      (evidence _ originalMember).1
    exact q1217_source_uniform_choice_three_actual_free N.data N.wellFormed regular full
      A convex D support pr.1 pr.2 originalPorts
  obtain ⟨steps, _fin, run, terminal, _legal, _output, _elementary, count, fourBound,
      _contextFourBound, rank⟩ := F.incidence.prop125_choice3_ports wfF.linePathWellFormed
        wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts noTwoF
        fullF noTop connected wholeNonempty nativeD.eps nativeR
        (native_segment_constant N.data N.wellFormed A support constant)
        F.links F.layers nativeFamily certificates nativeApart
  have invariant := F.incidence.toyUp_initial_invariant
  have mono := F.incidence.monoProperty_initialUpState noTop
  obtain ⟨T, start, recorded, four, _good⟩ := proposition1218_upRun_exists_tally
    wfF.linePathWellFormed wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts
    wfF.atomsHaveTwoBottomPorts noTwoF run invariant mono terminal
  have components := up_components T steps recorded
  have exclusions := proposition1218_upRun_tally_noExceptional wfF.linePathWellFormed
    wfF.parentAcyclic regF wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts
    noTwoF run invariant mono recorded
  have shapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | fourShape | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl fourShape))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (exclusions sa member).1 ⟨pair, notA⟩
    · exact ((exclusions sa member).2 bad).elim
  obtain ⟨noB, no44⟩ := q1217_actual_tally_allowed_shape_counts T shapes
  have contextFour := q1217_actual_tally_context_four_count wfF.linePathWellFormed
    wfF.parentAcyclic regF T
  have familyCount : family.card ≤ ctx.goodCount (q1217TallyComponents T) +
      2 * (F.incidence.toyUpCount F.incidence.PieceIsTwo steps +
        F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps + T.fourCount) := by
    rw [← cardinal, components, four]
    exact count
  have rankInt : (T.fourCount : ℤ) -
      ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
        (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ)) =
      ((Finset.univ : Finset F.incidence.Atom).card : ℤ) - (F.incidence.bondCount : ℤ) := by
    rw [four]
    exact rank
  have cap := (completed_source_layer_component_cap (parameters := parameters) M N sourceForests chosen sourceCaps trace completed
    layer present component).2
  have capInt : (F.incidence.bondCount : ℤ) -
      ((Finset.univ : Finset F.incidence.Atom).card : ℤ) + 1 ≤
      (parameters.recollisionCap : ℤ) := cap
  have countInt : (family.card : ℤ) ≤ (ctx.goodCount (q1217TallyComponents T) : ℤ) +
      2 * ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
        (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ) + (T.fourCount : ℤ)) := by
    exact_mod_cast familyCount
  have fourInt : (T.fourCount : ℤ) ≤ 1 := by exact_mod_cast four.trans_le fourBound
  have numeric : family.card ≤ ctx.goodCount (q1217TallyComponents T) +
      2 * parameters.recollisionCap + 2 := by omega
  refine ⟨T, start, noB, no44, four.trans_le fourBound, contextFour, numeric, ?_⟩
  have operation := q1217_actual_tally_operation (Definition94Variables d F.incidence) T nativeR
  simpa only [start, initialUpState] using operation

/-- The completed selected original component and a uniform physical pair
fiber produce one original Run. Its ordinary context good count is read on
the whole original support, and its Gamma loss comes from that actual
completed layer. This is the SAME replay Run as every recorded step,
normal classification and Four count below. -/
private theorem q124_component_choice_three_run
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (sourceCaps : ∀ ell ∈ chosen, ∀ cluster : M.data.ExactLayerCluster ell,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed ell cluster ≤
        (parameters.recollisionCap : ℤ))
    (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (component : N.data.incidence.BondComponent
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support) :
    let A := N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let nativeR := (q1217ActualOutputState N.data N.wellFormed A true d) '' support
    let nativeCtx : GoodnessContext d F.incidence := ⟨nativeD.eps, nativeR, F.links, F.layers⟩
    let sourceCtx : GoodnessContext d N.data.incidence :=
      ⟨D.eps, support, N.data.links, N.data.layers⟩
    ∀ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A) →
      (∀ pr ∈ family,
        N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2) →
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
      ∃ (T : F.incidence.proposition1217Tally) (R : N.data.incidence.proposition1217Run),
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = T.steps.map
          (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = T.fourCount ∧ R.fourCount ≤ 1 ∧
        (∀ sa ∈ R.steps, sa.2 ⊆ A) ∧
        (∀ sa ∈ R.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
          N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
          N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ R.steps,
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsTwo ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThree ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsFour ∨
          ((CutComponent.remainderOf N.data.incidence sa.1).piece sa.2).IsThirtyThreeA) ∧
        nativeCtx.goodCount (q1217TallyComponents T) ≤
          sourceCtx.goodCount (R.steps.map (fun sa =>
            (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) ∧
        family.card ≤ sourceCtx.goodCount (R.steps.map (fun sa =>
          (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)) +
            2 * parameters.recollisionCap + 2 ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), nativeR⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, nativeR⟩) := by
  classical
  intro A F atoms decode nativeD nativeR nativeCtx sourceCtx family inside evidence apart
  obtain ⟨T, start, noB, no44, fourBound, contextFour, count, operation⟩ :=
    uniform_component_numeric (parameters := parameters) M N sourceForests chosen sourceCaps trace completed
      layer present component regular full noTwo D support constant family inside evidence apart
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have nativeShapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      exact (List.countP_eq_zero.mp noB sa member) (decide_eq_true ⟨pair, notA⟩)
    · exact ((List.countP_eq_zero.mp no44 sa member) (decide_eq_true bad)).elim
  have coarseShapes : ∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
      F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
      F.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases nativeShapes sa member with two | three | four | pairA
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pairA.1))
  obtain ⟨R, rStart, rEnd, recorded, rFour, _coarseOriginalShapes, cuts⟩ :=
    p1218_actual_free_tally_original_run N.data N.wellFormed regular A T start coarseShapes
  let original := N.data.incidence
  let sourceState := fun V : Finset F.incidence.Atom => Finset.univ \ (A \ V.image decode)
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have nativeState (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a : F.incidence.Atom => decode a ∉ A \ V.image decode)) = V := by
    ext a
    have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
      true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have degree (sa : Finset F.incidence.Atom × Finset F.incidence.Atom)
      (a : F.incidence.Atom) (member : a ∈ sa.2) :
      original.pieceDegree (sourceState sa.1) (sa.2.image decode) (decode a) =
        F.incidence.pieceDegree sa.1 sa.2 a := by
    rw [original.pieceDegree_eq_degreeIn N.wellFormed.linePathWellFormed regular
        (Finset.mem_image.mpr ⟨a, member, rfl⟩),
      F.incidence.pieceDegree_eq_degreeIn wfF.linePathWellFormed regF member]
    have read := p1218_actual_free_output_degree_sdiff N.data N.wellFormed A
      (A \ sa.1.image decode) Finset.sdiff_subset a
    rw [nativeState sa.1] at read
    exact read.symm
  have originalShapes : ∀ sa ∈ R.steps, original.PieceIsTwo sa.1 sa.2 ∨
      original.PieceIsThree sa.1 sa.2 ∨ original.PieceIsFour sa.1 sa.2 ∨
      original.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rw [recorded] at member
    obtain ⟨old, nativeMember, rfl⟩ := List.mem_map.mp member
    rcases nativeShapes old nativeMember with two | three | four | pairA
    · obtain ⟨a, singleton, atTwo⟩ := two
      have member : a ∈ old.2 := by rw [singleton]; simp
      have survives : decode a ∉ A \ old.1.image decode := by
        intro removed
        exact (Finset.mem_sdiff.mp removed).2
          (Finset.mem_image.mpr ⟨a, T.piece_subset old nativeMember member, rfl⟩)
      have nativeAt : F.incidence.PieceIsTwoAt old.1 {a} a := by
        simpa only [singleton] using atTwo
      have read := p1218_actual_free_twoAt N.data N.wellFormed regular A
        (A \ old.1.image decode) Finset.sdiff_subset a survives
      rw [nativeState old.1] at read
      apply Or.inl
      refine ⟨decode a, ?_, ?_⟩
      · change old.2.image decode = {decode a}
        rw [singleton, Finset.image_singleton]
      · simpa only [singleton, Finset.image_singleton] using read nativeAt
    · obtain ⟨a, singleton, value⟩ := three
      have member : a ∈ old.2 := by rw [singleton]; simp
      apply Or.inr ∘ Or.inl
      refine ⟨decode a, ?_, (degree old a member).trans value⟩
      change old.2.image decode = {decode a}
      rw [singleton, Finset.image_singleton]
    · obtain ⟨a, singleton, value⟩ := four
      have member : a ∈ old.2 := by rw [singleton]; simp
      apply Or.inr ∘ Or.inr ∘ Or.inl
      refine ⟨decode a, ?_, (degree old a member).trans value⟩
      change old.2.image decode = {decode a}
      rw [singleton, Finset.image_singleton]
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      have read := p1218_actual_free_thirtyThreeA N.data N.wellFormed regular A
        (A \ old.1.image decode) Finset.sdiff_subset old.2
      rw [nativeState old.1] at read
      exact read (T.piece_subset old nativeMember) pairA
  have componentShapes : ∀ sa ∈ R.steps,
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsTwo ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsThree ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsFour ∨
      ((CutComponent.remainderOf original sa.1).piece sa.2).IsThirtyThreeA := by
    intro sa member
    rcases originalShapes sa member with two | three | four | pairA
    · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr two)
    · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr three))
    · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr four)))
    · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff original
        N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mpr pairA)))
  obtain ⟨_nonempty, convex, _connected⟩ := q1217_original_layer_component_geometry
    N.data N.wellFormed (AtomLayer.cast trace.bounds_eq layer) component
  have reflected := (q1217_actual_free_uniform_choice_three_context_reflection
    N.data N.wellFormed regular A convex D support T noB no44).2
  have credit : nativeCtx.goodCount (q1217TallyComponents T) ≤
      sourceCtx.goodCount (R.steps.map (fun sa => (CutComponent.remainderOf original sa.1).piece sa.2)) := by
    simpa only [recorded, List.map_map, Function.comp_def] using reflected
  refine ⟨T, R, start, noB, no44, fourBound, contextFour, rStart, rEnd, recorded,
    rFour, rFour.trans_le fourBound, cuts, originalShapes, componentShapes, credit, ?_, operation⟩
  exact count.trans (Nat.add_le_add_right
    (Nat.add_le_add_right credit (2 * parameters.recollisionCap)) 2)

/-- Construct both original Runs on the SAME selected components.
The actual reference state is used only for Choice1's geometric replay;
all Choice3 credit and all retained pair certificates use the whole cell. -/
theorem q1217_source_abc_uniform_completed_original_family_choice13_run
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (sourceCaps : ∀ ell ∈ chosen, ∀ cluster : M.data.ExactLayerCluster ell,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed ell cluster ≤
        (parameters.recollisionCap : ℤ))
    (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (onLayer : ∀ pr ∈ family,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    support = ∅ ∨ Nonempty
      (ActualUniformOriginalChoice13Runs N.data
        (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
        D support family parameters.recollisionCap) := by
  classical
  by_cases live : support.Nonempty
  · obtain ⟨z, hz⟩ := live
    let D₀ := q1217PhysicalStateData D z
    have pointEvidence : ∀ pr ∈ family,
        N.data.incidence.definition124IsStronglyDegenerate N.data.layers D₀ pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        (GoodnessContext.mk D₀.eps {((fun e => (D₀.x e, D₀.v e)), D₀.t)}
          N.data.links N.data.layers : GoodnessContext d N.data.incidence).ChoiceThreePortPair
            pr.1 pr.2 := by
      intro pr mem
      obtain ⟨certificate, primitive⟩ := evidence pr mem
      have evaluated := certificate.atState z hz
      exact ⟨q1217_actual_strong_pair_ports_strongly_degenerate
          N.data N.wellFormed regular D₀ primitive evaluated,
        primitive, q1217_actual_strong_pair_ports_choice_three N.data D₀ evaluated⟩
    obtain ⟨selected, fiber, pair, oneParts, ledger, one,
      cardinal, owners, covers, disjoint, oneFacts,
      cardG, selectFamily, selectTerminal, ledgerSet, ledgerNodup, masks,
      oneStart, oneEnd, oneFour, oneCount, oneSteps, oneCuts, oneRaw, oneNormal, oldHeads⟩ :=
      q124_family_choice_one_run M N sourceForests trace layer
        regular full noTwo D₀ family onLayer pointEvidence
    let L := N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)
    let Component := N.data.incidence.BondComponent L
    let carrier := N.data.incidence.componentOfClass L
    let source := N.data.incidence
    let ctx : GoodnessContext d source := ⟨D.eps, support, N.data.links, N.data.layers⟩
    let piece := fun sa : Finset source.Atom × Finset source.Atom =>
      (CutComponent.remainderOf source sa.1).piece sa.2
    let loss := 2 * parameters.recollisionCap + 2
    let G := selected.image carrier
    have localRuns (c : Component) : ∃ Q : source.proposition1217Run, c ∈ selected →
        Q.start = Finset.univ ∧ Q.remaining = Finset.univ \ carrier c ∧ Q.fourCount ≤ 1 ∧
        (∀ sa ∈ Q.steps, sa.2 ⊆ carrier c) ∧
        (∀ sa ∈ Q.steps, source.PieceIsTwo sa.1 sa.2 ∨ source.PieceIsThree sa.1 sa.2 ∨
          source.PieceIsFour sa.1 sa.2 ∨ source.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ sa ∈ Q.steps, (piece sa).IsTwo ∨ (piece sa).IsThree ∨
          (piece sa).IsFour ∨ (piece sa).IsThirtyThreeA) ∧
        (fiber c).card ≤ ctx.goodCount (Q.steps.map piece) + loss := by
      by_cases hc : c ∈ selected
      · obtain ⟨_T, Q, _tStart, _noB, _no44, _tFour, _contextFour,
          qStart, qEnd, _steps, _four, qFour, qCuts, qRaw, qNormal, _credit, count, _operation⟩ :=
          q124_component_choice_three_run (parameters := parameters) M N sourceForests chosen sourceCaps
            trace completed layer present c regular full noTwo D support constant
            (fiber c) (owners c hc).2.2
            (fun pr mem => evidence pr ((owners c hc).2.1 mem))
            (fun pr mem pr' mem' different => apart pr ((owners c hc).2.1 mem)
              pr' ((owners c hc).2.1 mem') different)
        refine ⟨Q, fun _ => ⟨qStart, qEnd, qFour, qCuts, qRaw, qNormal, ?_⟩⟩
        simpa only [piece, loss, Nat.add_assoc] using count
      · exact ⟨source.p1218_emptyRun Finset.univ, fun member => (hc member).elim⟩
    choose runs runFacts using localRuns
    have injective : Function.Injective carrier := original_component_carrier_injective source L
    have owner (A : Finset source.Atom) (hA : A ∈ G) :
        ∃ c : Component, c ∈ selected ∧ carrier c = A := Finset.mem_image.mp hA
    let Q : Finset source.Atom → source.proposition1217Run := fun A =>
      if hA : A ∈ G then runs (Classical.choose (owner A hA))
      else source.p1218_emptyRun Finset.univ
    have recorded (c : Component) (hc : c ∈ selected) : Q (carrier c) = runs c := by
      have hA : carrier c ∈ G := Finset.mem_image.mpr ⟨c, hc, rfl⟩
      have same : Classical.choose (owner (carrier c) hA) = c :=
        injective (Classical.choose_spec (owner (carrier c) hA)).2
      simp only [Q, dite_eq_left hA, same]
    let f := fun A : Finset source.Atom => (Q A).fourCount
    let g := fun A : Finset source.Atom => ctx.goodCount ((Q A).steps.map piece)
    obtain ⟨three, threeStart, threeEnd, threeFour, threeCuts, threeRaw, threeNormal, credit⟩ :=
      q1217_selected_original_choice_three_assembly N.wellFormed.linePathWellFormed
        selectFamily selectTerminal ctx Q f g (by
          intro A hA
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨qStart, qEnd, _qFour, qCuts, qRaw, qNormal, _count⟩ := runFacts c hc
          refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
          · simpa only [← recorded c hc] using qStart
          · simpa only [← recorded c hc] using qEnd
          · simpa only [← recorded c hc] using qCuts
          · simpa only [← recorded c hc] using qRaw
          · simpa only [← recorded c hc, piece] using qNormal)
    have fourBound : G.sum f ≤ selected.card := by
      calc
        G.sum f ≤ ∑ A ∈ G, 1 := Finset.sum_le_sum (by
          intro A hA
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hA
          simpa only [f, recorded c hc] using (runFacts c hc).2.2.1)
        _ = G.card := by simp
        _ = selected.card := cardG
    have sumScores : G.sum g = ∑ c ∈ selected, g (carrier c) :=
      Finset.sum_image injective.injOn
    have familyBound : family.card ≤ G.sum g + loss * selected.card := by
      calc
        family.card = ∑ c ∈ selected, (fiber c).card := cardinal
        _ ≤ ∑ c ∈ selected, (g (carrier c) + loss) := Finset.sum_le_sum (by
          intro c hc
          simpa only [g, recorded c hc] using (runFacts c hc).2.2.2.2.2.2)
        _ = (∑ c ∈ selected, g (carrier c)) + loss * selected.card := by
          simp [Finset.sum_add_distrib, Nat.mul_comm]
        _ = G.sum g + loss * selected.card := by rw [sumScores]
    have count : family.card ≤ ctx.goodCount (three.steps.map piece) + loss * selected.card :=
      familyBound.trans (Nat.add_le_add_right credit _)
    have four : three.fourCount ≤ selected.card := threeFour.trans_le fourBound
    have numeric := q1217_choice13_local_gain_numeric d parameters.recollisionCap
      family.card selected.card (ctx.goodCount (three.steps.map piece)) three.fourCount count four
    refine Or.inr ⟨{
      selected := selected
      fiber := fiber
      pair := pair
      oneParts := oneParts
      ledger := ledger
      one := one
      three := three
      fiberCardinality := cardinal
      fiberOwners := owners
      fiberCovers := covers
      fiberDisjoint := disjoint
      pairFacts := ?_
      carrierCardinality := cardG
      selectFamily := selectFamily
      selectTerminal := selectTerminal
      ledgerComponents := ledgerSet
      ledgerNodup := ledgerNodup
      ledgerMasks := masks
      oneStart := oneStart
      oneEnd := oneEnd
      oneFour := oneFour
      oneCount := oneCount
      oneSteps := oneSteps
      oneCuts := oneCuts
      oneRaw := oneRaw
      oneNormal := oneNormal
      heads := ?_
      threeStart := threeStart
      threeEnd := threeEnd
      threeFour := four
      threeCuts := threeCuts
      threeRaw := threeRaw
      threeNormal := threeNormal
      familyBound := count
      localGain := numeric }⟩
    · intro c hc
      obtain ⟨prMember, _strong, primitive, _singletonChoiceThree,
        start, finished, partFour, head, shape, partCount, tail, cuts⟩ := oneFacts c hc
      exact ⟨prMember, (evidence (pair c) ((owners c hc).2.1 prMember)).1,
        primitive, start, finished, partFour, head, shape, partCount, tail, cuts⟩
    · intro entry member
      have hc := (masks entry member).1
      have prMember := (oneFacts entry.1 hc).1
      obtain ⟨certificate, primitive⟩ := evidence (pair entry.1) ((owners entry.1 hc).2.1 prMember)
      exact ⟨certificate, primitive, oldHeads entry member⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp live)

/-- The genuine corrected regular source supplies its original ClauseA/C
fields to the SAME completed uniform Choice13 producer. -/
theorem q1217_initialGain_regular_source_abc_uniform_completed_original_family_choice13_run
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (onLayer : ∀ pr ∈ family,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    support = ∅ ∨ Nonempty
      (ActualUniformOriginalChoice13Runs N.data
        (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
        D support family parameters.recollisionCap) := by
  have sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell :=
    fun ell => member.2.2.2.2.2.1.1 ell
  have sourceCaps : ∀ ell ∈ chosen, ∀ cluster : M.data.ExactLayerCluster ell,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed ell cluster ≤
        (parameters.recollisionCap : ℤ) :=
    fun ell _ cluster => ((member.2.2.2.1 ell).2.2 cluster).2
  exact q1217_source_abc_uniform_completed_original_family_choice13_run
    (parameters := parameters) M N sourceForests chosen sourceCaps trace completed layer present
      regular full noTwo D support constant family onLayer evidence apart

/-- The genuine bounded-error source supplies the SAME original
Choice13 Runs on its completed prefix strictly below the exceptional top.
Its original lower ClauseA and all-layer ClauseC supply the core inputs;
no top-layer Gamma cap, old ClauseD or regular representative is asserted. -/
theorem q1217_initialGain_error_source_abc_uniform_completed_original_family_choice13_run
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (one : AtomLayer M.data.layers.bounds) (belowTop : one.val < parameters.ell)
    (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ.filter
        (fun original : AtomLayer M.data.layers.bounds => original.val ≤ one.val)).toList)
    (layer : AtomLayer M.data.layers.bounds)
    (present : layer ∈ Finset.univ.filter
      (fun original : AtomLayer M.data.layers.bounds => original.val ≤ one.val))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (support : Set (Definition94Variables d N.data.incidence))
    (constant : N.data.incidence.SegmentConstant support)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (onLayer : ∀ pr ∈ family,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    support = ∅ ∨ Nonempty
      (ActualUniformOriginalChoice13Runs N.data
        (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
        D support family parameters.recollisionCap) := by
  let chosen := Finset.univ.filter
    (fun original : AtomLayer M.data.layers.bounds => original.val ≤ one.val)
  have sourceForests : ∀ ell : AtomLayer M.data.layers.bounds,
      M.data.ExactLayerClusterGraphIsForest M.wellFormed ell :=
    fun ell => member.1.2.2.2.2.2.2.1.1 ell
  have sourceCaps : ∀ ell ∈ chosen, ∀ cluster : M.data.ExactLayerCluster ell,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed ell cluster ≤
        (parameters.recollisionCap : ℤ) := by
    intro ell selected cluster
    have low : ell.val < parameters.ell :=
      lt_of_le_of_lt (Finset.mem_filter.mp selected).2 belowTop
    exact ((member.1.2.2.2.1 ell low).2.2 cluster).2
  exact q1217_source_abc_uniform_completed_original_family_choice13_run
    (parameters := parameters) M N sourceForests chosen sourceCaps trace completed layer present
      regular full noTwo D support constant family onLayer evidence apart

end
end Boltzmann.HardSphere
