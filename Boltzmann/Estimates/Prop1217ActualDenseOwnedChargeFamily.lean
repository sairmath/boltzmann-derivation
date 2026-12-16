module

public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Boltzmann.Estimates.Prop1217ActualFreePrimitiveReflection
public import Boltzmann.Estimates.Prop1217ActualFreeChoiceThreePortReflection
public import Boltzmann.Estimates.Prop1217ActualDensePrimitiveFamily

/-!
# The dense original family and retained charges come from one refinement

Use the actual charge-preserving finite refinement, then read that same
output's primitive strong pairs and original port witnesses. Its exact bad
indices produce the disjoint dense original family, while the original
charged count is retained on that same output. The existing point readers
and original epsilon, layer, incidence and pair ownership are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
noncomputable section

theorem q1217_actual_free_classified_charge_refinement
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d) :
    let F := generalCutOutputData source wf A true
    let atoms := generalCutOutputAtomEquiv source wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData source wf A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    ∀ (gain : InitialGainSet F)
      (_phase : ∀ z ∈ ({point} : Set _), ∀ e f,
        F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence {point})
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 2 ^ Fintype.card F.incidence.Atom ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, {point}⟩ ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).restriction ⊆ {point} ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, {point}⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, {point}⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, {point}⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         (∀ i X, output.molecule[i]? = some X → X.IsThirtyThreeA →
           ¬ InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X →
           ∃ n n', n ≠ n' ∧ X.atoms = {n, n'} ∧
             source.incidence.definition124IsStronglyDegenerate source.layers D (decode n) (decode n') ∧
             (source.incidence.PrimitivePair source.layers (decode n) (decode n') ∨
               source.incidence.PrimitivePair source.layers (decode n') (decode n))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) := by
  intro F atoms decode nativeD point ctx gain phase monotone T whole
  obtain ⟨tree, bound, outputs⟩ := q1217_actual_free_finite_ov_charge_refinement source wf regular full
    forest A nativeD nativeD.eps {point} gain phase monotone T whole
  refine ⟨tree, bound, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, elementary, four, charge, finished, kept⟩ := outputs branch
  refine ⟨legal, sound, subset, elementary, four, charge, ?_, kept⟩
  intro i X atX shape bad
  obtain ⟨n, n', different, pair, strong⟩ :=
    q1217_actual_free_bad33A_original_strongly_degenerate source wf regular full noTwo A convex D
      gain T tree branch i X shape bad
  have bond : X.BondBetween n n' := by
    obtain ⟨a, b, distinct, carrier, bond, _, _⟩ := shape.1
    rcases pair_eq_cases distinct (carrier.symm.trans pair) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bond
    · obtain ⟨p, q, hp, hq, bp, bq, seesP, seesQ⟩ := bond
      exact ⟨q, p, hq, hp, bq, bp, seesQ, seesP⟩
  have adjacent : F.incidence.OvAdjacent n n' := by
    obtain ⟨p, _q, atN, _atN', _bp, _bq, sees, _⟩ := bond
    cases side : F.incidence.portSide p with
    | bottom => exact Or.inl (atN ▸ F.incidence.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (atN ▸ F.incidence.ovParent_of_seesAtom_top side sees)
  refine ⟨n, n', different, pair, strong, ?_⟩
  rcases adjacent with forward | backward
  · apply Or.inl
    apply q1217_actual_free_primitive_to_source source wf A convex n n'
    by_contra nonprimitive
    exact bad (finished i X atX shape n n' pair forward nonprimitive)
  · apply Or.inr
    apply q1217_actual_free_primitive_to_source source wf A convex n' n
    by_contra nonprimitive
    exact bad (finished i X atX shape n' n (pair.trans (Finset.pair_comm n n')) backward nonprimitive)

theorem q1217_actual_free_classified_charge_pair_family
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d) :
    let F := generalCutOutputData source wf A true
    let atoms := generalCutOutputAtomEquiv source wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData source wf A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    ∀ (gain : InitialGainSet F)
      (_phase : ∀ z ∈ ({point} : Set _), ∀ e f,
        F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence {point})
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 2 ^ Fintype.card F.incidence.Atom ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, {point}⟩ ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).restriction ⊆ {point} ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, {point}⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, {point}⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, {point}⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         let bad := q1217FinalBadIndices F gain outputCtx output.molecule
         (∃ pairs : Finset (Finset source.incidence.Atom),
           pairs.card = bad.card ∧
           (∀ pair ∈ pairs, pair.card = 2) ∧
           (∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second) ∧
           (∀ pair, pair ∈ pairs ↔ ∃ i ∈ bad,
             pair = (output.molecule[i.val]).atoms.image decode) ∧
           (∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
             source.incidence.definition124IsStronglyDegenerate source.layers D n n' ∧
             (source.incidence.PrimitivePair source.layers n n' ∨
               source.incidence.PrimitivePair source.layers n' n))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) := by
  intro F atoms decode nativeD point ctx gain phase monotone T whole
  obtain ⟨tree, bound, outputs⟩ := q1217_actual_free_classified_charge_refinement source wf regular full
    noTwo forest A convex D gain phase monotone T whole
  refine ⟨tree, bound, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, elementary, four, charge, classified, kept⟩ := outputs branch
  refine ⟨legal, sound, subset, elementary, four, charge, ?_, kept⟩
  let output := branch.run ⟨q1217TallyComponents T, {point}⟩
  let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
  let bad := q1217FinalBadIndices F gain outputCtx output.molecule
  let pairs := bad.image fun i => (output.molecule[i.val]).atoms.image decode
  have injective : Function.Injective decode := by
    intro a b h
    exact atoms.injective (Subtype.ext h)
  have two (i : Fin output.molecule.length) (member : i ∈ bad) :
      (output.molecule[i.val]).atoms.card = 2 := by
    obtain ⟨⟨n, n', different, carrier, _⟩, _⟩ := (Finset.mem_filter.mp (show i ∈ (Finset.univ.filter _) from member)).2.1
    rw [carrier, Finset.card_pair different]
  have imageApart (i j : Fin output.molecule.length) (different : i ≠ j) :
      Disjoint ((output.molecule[i.val]).atoms.image decode)
        ((output.molecule[j.val]).atoms.image decode) := by
    rw [Finset.disjoint_left]
    intro atom inFirst inSecond
    obtain ⟨a, aMem, aEq⟩ := Finset.mem_image.mp inFirst
    obtain ⟨b, bMem, bEq⟩ := Finset.mem_image.mp inSecond
    have same := injective (aEq.trans bEq.symm)
    subst b
    exact Finset.disjoint_left.mp
      (sound.disjoint i.val j.val (fun h => different (Fin.ext h))
        (output.molecule[i.val]) (output.molecule[j.val])
        (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem j.isLt)) aMem bMem
  have pairInjective : Set.InjOn (fun i : Fin output.molecule.length =>
      (output.molecule[i.val]).atoms.image decode) bad := by
    intro i first j _second same
    change (output.molecule[i.val]).atoms.image decode =
      (output.molecule[j.val]).atoms.image decode at same
    by_contra different
    obtain ⟨a, belongs⟩ := Finset.card_pos.mp (by rw [two i first]; omega)
    have inFirst : decode a ∈ (output.molecule[i.val]).atoms.image decode :=
      Finset.mem_image_of_mem decode belongs
    have inSecond : decode a ∈ (output.molecule[j.val]).atoms.image decode := by
      rw [← same]
      exact inFirst
    exact Finset.disjoint_left.mp (imageApart i j different) inFirst inSecond
  refine ⟨pairs, Finset.card_image_of_injOn pairInjective, ?_, ?_, ?_, ?_⟩
  · intro pair member
    obtain ⟨i, inBad, rfl⟩ := Finset.mem_image.mp member
    exact (Finset.card_image_of_injective _ injective).trans (two i inBad)
  · intro first firstMem second secondMem different
    obtain ⟨i, _inBadI, rfl⟩ := Finset.mem_image.mp firstMem
    obtain ⟨j, _inBadJ, rfl⟩ := Finset.mem_image.mp secondMem
    exact imageApart i j (fun same => different (congrArg
      (fun k : Fin output.molecule.length => (output.molecule[k.val]).atoms.image decode) same))
  · intro pair
    constructor
    · intro member
      obtain ⟨i, inBad, same⟩ := Finset.mem_image.mp member
      exact ⟨i, inBad, same.symm⟩
    · rintro ⟨i, inBad, rfl⟩
      exact Finset.mem_image_of_mem _ inBad
  · intro pair member
    obtain ⟨i, inBad, rfl⟩ := Finset.mem_image.mp member
    have flags := (Finset.mem_filter.mp (show i ∈ (Finset.univ.filter _) from inBad)).2
    obtain ⟨n, n', different, carrier, strong, primitive⟩ := classified i.val
      (output.molecule[i.val]) (List.getElem?_eq_getElem i.isLt) flags.1 flags.2
    refine ⟨decode n, decode n', (fun h => different (injective h)), ?_, strong, primitive⟩
    simp only [carrier, Finset.image_insert, Finset.image_singleton]

theorem q1217_actual_free_dense_owned_charge_family
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen source.incidence.Parent a c →
      Relation.TransGen source.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (L : ℕ) (lowest : source.layers.bounds.ellLo = 1)
    (highest : source.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData source wf A true
    let atoms := generalCutOutputAtomEquiv source wf A true
    let _decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData source wf A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    let sourcePoint : Definition94Variables d source.incidence := ((fun e => (D.x e, D.v e)), D.t)
    ∀ (gain : InitialGainSet F)
      (_phase : ∀ z ∈ ({point} : Set _), ∀ e f,
        F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence {point})
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 2 ^ Fintype.card F.incidence.Atom ∧
      ∀ branch : tree.Branch,
        branch.Legal ⟨q1217TallyComponents T, {point}⟩ ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule.Sound ∧
        (branch.run ⟨q1217TallyComponents T, {point}⟩).restriction ⊆ {point} ∧
        (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, {point}⟩).molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, {point}⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx
            (branch.run ⟨q1217TallyComponents T, {point}⟩)).card ∧
        (let output := branch.run ⟨q1217TallyComponents T, {point}⟩
         let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
         let bad := q1217FinalBadIndices F gain outputCtx output.molecule
         (∃ layer : AtomLayer source.layers.bounds,
          ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ pr ∈ family,
              pr.1 ∈ A ∧ pr.2 ∈ A ∧
              source.layers.atomLayer pr.1 = layer ∧ source.layers.atomLayer pr.2 = layer ∧
              source.incidence.definition124IsStronglyDegenerate source.layers D pr.1 pr.2 ∧
              source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
              (GoodnessContext.mk D.eps {sourcePoint} source.links source.layers :
                GoodnessContext d source.incidence).ChoiceThreePortPair pr.1 pr.2) ∧
            (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr'))) ∧
         ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
           (q1217TallyComponents T)[j]? = some Y →
           InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
             ∃ Z, output.molecule[index j]? = some Z ∧
               InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) := by
  intro F atoms _decode nativeD point ctx sourcePoint gain phase monotone T whole
  obtain ⟨tree, bound, outputs⟩ := q1217_actual_free_classified_charge_pair_family source wf regular full
    noTwo forest A convex D gain phase monotone T whole
  refine ⟨tree, bound, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, elementary, four, charge, familyData, kept⟩ := outputs branch
  obtain ⟨pairs, count, _two, apart, identity, classified⟩ := familyData
  refine ⟨legal, sound, subset, elementary, four, charge, ?_, kept⟩
  let output := branch.run ⟨q1217TallyComponents T, {point}⟩
  let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
  let bad := q1217FinalBadIndices F gain outputCtx output.molecule
  let decode : F.incidence.Atom → source.incidence.Atom := fun a => (atoms a).val
  have fullF := ActualGeneralFreeFullness.generalCutOutput_free_isFull source wf A full
  have pairRead (pair : Finset source.incidence.Atom) (member : pair ∈ pairs)
      (a b : source.incidence.Atom) (carrier : pair = {a, b}) :
      a ∈ A ∧ b ∈ A ∧
      (GoodnessContext.mk D.eps {sourcePoint} source.links source.layers :
        GoodnessContext d source.incidence).ChoiceThreePortPair a b := by
    obtain ⟨i, inBad, pairIdentity⟩ := (identity pair).mp member
    have flags := (Finset.mem_filter.mp (show i ∈ (Finset.univ.filter _) from inBad)).2
    obtain ⟨n, n', _different, nativeCarrier, portWitness⟩ :=
      q1217_actual_bad33A_choice_three_ports (generalCutOutputData_wellFormed source wf A true)
        fullF (p1218_actual_output_noTwoOvSegments source wf noTwo A true) nativeD gain T
        tree branch i.val (output.molecule[i.val]) flags.1 flags.2
    have sourceWitness := q1217_actual_free_choice_three_ports_to_source source wf regular full
      A convex D n n' portWitness
    have firstIn : decode n ∈ A := of_decide_eq_true (atoms n).property
    have secondIn : decode n' ∈ A := of_decide_eq_true (atoms n').property
    have originalCarrier : pair = {decode n, decode n'} := by
      rw [pairIdentity, nativeCarrier]
      simp only [Finset.image_insert, Finset.image_singleton, decode, atoms]
    rcases pair_eq_cases sourceWitness.1 (originalCarrier.symm.trans carrier) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨firstIn, secondIn, sourceWitness⟩
    · exact ⟨secondIn, firstIn, sourceWitness.symm⟩
  obtain ⟨layer, selected, selectedSubset, density, onLayer, selectedClassified⟩ :=
    q1217_classified_family_original_dense_layer source D pairs classified L lowest highest
  have selectedApart : ∀ first ∈ selected, ∀ second ∈ selected, first ≠ second →
      Disjoint first second := by
    intro first firstMem second secondMem different
    exact apart first (selectedSubset firstMem) second (selectedSubset secondMem) different
  obtain ⟨family, cardinal, image, strongPrimitive, familyApart⟩ :=
    q1217_classified_original_family_orientation source D selected selectedClassified selectedApart
  refine ⟨layer, family, ?_, ?_, familyApart⟩
  · rw [← count, cardinal]
    exact density
  · intro pr member
    have carrier : pairAtoms pr ∈ selected := by
      rw [← image]
      exact Finset.mem_image_of_mem _ member
    have first := onLayer (pairAtoms pr) carrier pr.1 (by simp [pairAtoms])
    have second := onLayer (pairAtoms pr) carrier pr.2 (by simp [pairAtoms])
    obtain ⟨strong, primitive⟩ := strongPrimitive pr member
    obtain ⟨firstIn, secondIn, ports⟩ :=
      pairRead (pairAtoms pr) (selectedSubset carrier) pr.1 pr.2 rfl
    exact ⟨firstIn, secondIn, first, second, strong, primitive, ports⟩

end
end Boltzmann.HardSphere
