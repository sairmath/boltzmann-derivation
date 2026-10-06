module

public import Boltzmann.Estimates.Prop1217ActualFreeClassifiedRefinement

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section

/-- Exact indices of actual final bad 33A components, with their own earlier list. -/
noncomputable def q1217FinalBadIndices (data : MoleculeData) {d : ℕ}
    (gain : InitialGainSet data) (ctx : GoodnessContext d data.incidence)
    (mol : data.incidence.CutMolecule) : Finset (Fin mol.length) :=
  Finset.univ.filter fun i => (mol[i.val]).IsThirtyThreeA ∧
    ¬ InitialGainGoodness.Component.IsGood gain ctx (mol.take i.val) (mol[i.val])

/-- Actual final bad family in the immediate source, with exact cardinality,
disjointness, physical strong degeneracy and primitive classification. -/
theorem q1217_actual_free_classified_pair_family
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
  obtain ⟨tree, bound, outputs⟩ := q1217_actual_free_classified_refinement source wf regular full
    noTwo forest A convex D gain phase monotone T whole
  refine ⟨tree, bound, ?_⟩
  intro branch
  obtain ⟨legal, sound, subset, elementary, four, classified, kept⟩ := outputs branch
  refine ⟨legal, sound, subset, elementary, four, ?_, kept⟩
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

end
end Boltzmann.HardSphere
