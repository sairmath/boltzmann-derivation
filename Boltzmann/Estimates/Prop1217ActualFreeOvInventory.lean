module

public import Boltzmann.Estimates.Prop1217ActualFreeOvGoodPreservation

/-!
# Elementary and Four inventory of the actual cross-O refinement

The original two-atom component is either unchanged or replaced by the
actual singleton Three and remainder Two. Hence Four count is unchanged,
and every old elementary component remains elementary. No inventory of
the target cutting is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private theorem cut_inventory {M : RawIncidence} (mol : M.CutMolecule)
    {i : ℕ} {X : M.CutComponent} (atX : mol[i]? = some X)
    (shape : X.IsThirtyThree) {m : M.Atom}
    (three : (X.piece {m}).IsThree) (two : (X.remainder {m}).IsTwo) :
    ((∀ Y ∈ mol, Y.IsElementary) → ∀ Y ∈ mol.cutAt i {m}, Y.IsElementary) ∧
    GoodnessContext.fourCount (mol.cutAt i {m}) = GoodnessContext.fourCount mol := by
  have rest : X.atoms \ {m} ≠ ∅ := by
    obtain ⟨a, atoms, _⟩ := two
    change (X.remainder {m}).atoms ≠ ∅
    rw [atoms]
    exact Finset.singleton_ne_empty a
  have cut := mol.cutAt_eq_append_of_proper atX (Finset.singleton_ne_empty m) rest
  have old : mol = mol.take i ++ X :: mol.drop (i + 1) := by
    have drop : mol.drop i = X :: mol.drop (i + 1) := by
      rw [List.drop_eq_getElem?_toList_append, atX]
      rfl
    calc
      mol = mol.take i ++ mol.drop i := (List.take_append_drop i mol).symm
      _ = _ := by rw [drop]
  have noOld : ¬ X.IsFour := by
    obtain ⟨a, b, different, atoms, _, _, _⟩ := shape
    have card : X.atoms.card = 2 := by rw [atoms]; simp [different]
    rintro ⟨c, singleton, _⟩
    rw [singleton, Finset.card_singleton] at card
    omega
  have noThree : ¬ (X.piece {m}).IsFour := by
    obtain ⟨a, atoms, degree⟩ := three
    rintro ⟨b, same, four⟩
    have equal : a = b := Finset.singleton_injective (atoms.symm.trans same)
    subst b
    omega
  have noTwo : ¬ (X.remainder {m}).IsFour := by
    obtain ⟨a, atoms, degree, _, _⟩ := two
    rintro ⟨b, same, four⟩
    have equal : a = b := Finset.singleton_injective (atoms.symm.trans same)
    subst b
    omega
  constructor
  · intro elementary Y member
    simp only [cut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (before | rfl | rfl) | after
    · exact elementary Y (List.mem_of_mem_take before)
    · exact Or.inr (Or.inl three)
    · exact Or.inl two
    · exact elementary Y (List.mem_of_mem_drop after)
  · have oldCount := congrArg GoodnessContext.fourCount old
    rw [cut, oldCount]
    simp [GoodnessContext.fourCount, noOld, noThree, noTwo]

/-- The actual source-produced Ov refinement preserves elementary shape
and the literal Four count, together with all earlier corrected good. -/
theorem q1217_actual_free_history_ov_inventory
    (source : MoleculeData) (wf : source.WellFormed) (full : source.IsFull)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom) {d : ℕ} :
    let data := generalCutOutputData source wf A true
    ∀ (_D : data.incidence.SplittingData d) (epsilon : ℝ)
    (R : Set (Definition94Variables d data.incidence))
    (gain : InitialGainSet data)
    (_phase : ∀ z ∈ R, ∀ e f,
      data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
    (_monotone : TimeMonotone data.incidence R)
    (T : data.incidence.proposition1217Tally) (_whole : T.start = Finset.univ)
    (history : OperationTree data.incidence (Definition94Variables d data.incidence))
    (prior : history.Branch) (_legalPrior : prior.Legal ⟨q1217TallyComponents T, R⟩)
    (i : ℕ) (X : data.incidence.CutComponent)
    (_atX : (prior.run ⟨q1217TallyComponents T, R⟩).molecule[i]? = some X)
    (_shape : X.IsThirtyThreeA) (n n' : data.incidence.Atom)
    (_pair : X.atoms = {n, n'}) (_parent : data.incidence.OvParent n n')
    (_nonprimitive : ¬ data.incidence.PrimitivePair data.layers n n'),
    let ctx : GoodnessContext d data.incidence := ⟨epsilon, R, data.links, data.layers⟩
    let current := prior.run ⟨q1217TallyComponents T, R⟩
    let currentCtx : GoodnessContext d data.incidence := { ctx with restriction := current.restriction }
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases = 2 ∧ ∀ branch : tree.Branch,
        branch.Legal current ∧ (branch.run current).molecule.Sound ∧
        (branch.run current).restriction ⊆ current.restriction ∧
        (∃ Y, (branch.run current).molecule[i]? = some Y ∧
          ({ ctx with restriction := (branch.run current).restriction } :
            GoodnessContext d data.incidence).IsGood ((branch.run current).molecule.take i) Y) ∧
        ((∀ Y ∈ current.molecule, Y.IsElementary) →
          ∀ Y ∈ (branch.run current).molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount (branch.run current).molecule =
          GoodnessContext.fourCount current.molecule ∧
        ∃ index : ℕ → ℕ, StrictMono index ∧ index i = i ∧
          ∀ j Y, current.molecule[j]? = some Y →
            InitialGainGoodness.Component.IsGood gain currentCtx (current.molecule.take j) Y →
            ∃ Z, (branch.run current).molecule[index j]? = some Z ∧
              InitialGainGoodness.Component.IsGood gain
                ({ ctx with restriction := (branch.run current).restriction } :
                  GoodnessContext d data.incidence)
                ((branch.run current).molecule.take (index j)) Z := by
  intro data D epsilon R gain phase monotone T whole history prior legalPrior i X atX
    shape n n' pair parent nonprimitive ctx current currentCtx
  obtain ⟨tree, count, outputs⟩ := q1217_actual_free_history_ov_good_preservation
    source wf full forest A D epsilon R gain phase monotone T whole history prior legalPrior
    i X atX shape n n' pair parent nonprimitive
  refine ⟨tree, count, ?_⟩
  intro branch
  obtain ⟨legal, sound, restricted, good, replacement, index⟩ := outputs branch
  refine ⟨legal, sound, restricted, good, ?_, ?_, index⟩
  · rcases replacement with same | ⟨m, cut, three, two⟩
    · rw [same]
      exact fun elementary => elementary
    · rw [cut]
      exact (cut_inventory current.molecule atX shape.1 three two).1
  · rcases replacement with same | ⟨m, cut, three, two⟩
    · rw [same]
    · rw [cut]
      exact (cut_inventory current.molecule atX shape.1 three two).2

end Boltzmann.HardSphere
