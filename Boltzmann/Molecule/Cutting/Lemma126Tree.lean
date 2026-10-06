module

public import Boltzmann.Molecule.Cutting.Lemma126

/-!
# Lemma 12.6 as an operation tree with two sub-cases

Locked source: arXiv:2408.07818v3, Lemma 12.6, printed page 135: "by
splitting into 2 sub-cases, we can either make this `{33A}` molecule good,
or cut it into a good `{3}` and a normal `{2}` molecule."

The two sub-cases are `|t_n − t_{n′}| ≥ ε^υ` and `|t_n − t_{n′}| < ε^υ`
(Definition 8.9).  In the first, the `{33A}` component stays and is good
(Definition 9.4(3b)).  In the second, the component stays when it is
already good for the restricted support, and is otherwise cut at the atom
`m₀` of Definition 8.11(4): the piece `{m₀}` is a good `{3}` molecule
(Definition 9.4(3a)(i)) and the remainder is a `{2}` molecule (normal by
Definition 9.4(1)).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- **Definition 8.9 for the dichotomy of Lemma 12.6:** `|t_n − t_{n′}| ≥ ε^υ`
and `|t_n − t_{n′}| < ε^υ`. -/
def timeCases (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (n n' : M.Atom) :
    Fin 2 → Set (Definition94Variables d M)
  | ⟨0, _⟩ => {z | farThreshold d epsilon ≤ |z.2 n - z.2 n'|}
  | ⟨1, _⟩ => {z | |z.2 n - z.2 n'| < farThreshold d epsilon}

theorem timeCases_wellFormed (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (n n' : M.Atom) :
    OperationTree.SplitWellFormed (timeCases d M epsilon n n') := by
  intro z
  by_cases h : farThreshold d epsilon ≤ |z.2 n - z.2 n'|
  · refine ⟨⟨0, by norm_num⟩, h, ?_⟩
    intro j hj
    match j, hj with
    | ⟨0, _⟩, _ => rfl
    | ⟨1, _⟩, hj => exact absurd hj (not_lt.mpr h)
  · refine ⟨⟨1, by norm_num⟩, not_le.mp h, ?_⟩
    intro j hj
    match j, hj with
    | ⟨0, _⟩, hj => exact absurd hj h
    | ⟨1, _⟩, _ => rfl

/-- The time splitting followed by no cut. -/
def timeSplitOnly (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (n n' : M.Atom) :
    OperationTree M (Definition94Variables d M) :=
  OperationTree.split 2 (timeCases d M epsilon n n') fun _ => OperationTree.leaf

/-- The time splitting followed, in the near sub-case, by the cut of `{m₀}`. -/
def timeSplitCut (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (n n' : M.Atom) (i : ℕ)
    (m₀ : M.Atom) : OperationTree M (Definition94Variables d M) :=
  OperationTree.split 2 (timeCases d M epsilon n n') fun j =>
    match j with
    | ⟨0, _⟩ => OperationTree.leaf
    | ⟨1, _⟩ => OperationTree.cut i {m₀} OperationTree.leaf

/-- The operation tree of Lemma 12.6: split on the time dichotomy; in the
near sub-case, cut `{m₀}` unless the `{33A}` molecule is already good. -/
noncomputable def lemma126Tree (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (R : Set (Definition94Variables d M)) (links : InitialLinkData M) (layers : LayerData M)
    (X : M.CutComponent) (n n' : M.Atom) (i : ℕ) (m₀ : M.Atom) :
    OperationTree M (Definition94Variables d M) :=
  if (GoodnessContext.mk epsilon (R ∩ timeCases d M epsilon n n' ⟨1, by norm_num⟩) links
      layers : GoodnessContext d M).IsGoodThirtyThreeA X
  then timeSplitOnly d M epsilon n n' else timeSplitCut d M epsilon n n' i m₀

theorem timeSplitOnly_subCases (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (n n' : M.Atom) :
    (timeSplitOnly d M epsilon n n').subCases = 2 := by
  simp [timeSplitOnly, OperationTree.subCases]

theorem timeSplitCut_subCases (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (n n' : M.Atom) (i : ℕ)
    (m₀ : M.Atom) : (timeSplitCut d M epsilon n n' i m₀).subCases = 2 := by
  simp [timeSplitCut, OperationTree.subCases, Fin.sum_univ_two]

theorem lemma126Tree_subCases (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (R : Set (Definition94Variables d M)) (links : InitialLinkData M) (layers : LayerData M)
    (X : M.CutComponent) (n n' : M.Atom) (i : ℕ) (m₀ : M.Atom) :
    (lemma126Tree d M epsilon R links layers X n n' i m₀).subCases = 2 := by
  unfold lemma126Tree
  split_ifs
  · exact timeSplitOnly_subCases d M epsilon n n'
  · exact timeSplitCut_subCases d M epsilon n n' i m₀

/-- **Lemma 12.6 as an operation tree.**  On every branch the component at
position `i` is good, and the current molecule is either unchanged or the
result of cutting `{m₀}` off `X`, whose remainder is a `{2}` molecule. -/
theorem lemma_12_6_tree (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull) {d : ℕ} (epsilon : ℝ)
    (R : Set (Definition94Variables d M)) (links : InitialLinkData M) (layers : LayerData M)
    (htime : TimeMonotone M R) (h1043 : M.CycleEndsAreCAtoms layers) {mol : M.CutMolecule}
    (hsound : CutMolecule.Sound mol) {i : ℕ} {X : M.CutComponent} (hX : mol[i]? = some X)
    (h33 : X.IsThirtyThree) {m₀ k₀ : M.Atom} (hmk₀ : m₀ ≠ k₀) (hatoms₀ : X.atoms = {m₀, k₀})
    (htwoAt : (X.remainder {m₀}).IsTwoAt k₀) {n n' : M.Atom} (hatoms : X.atoms = {n, n'})
    (hparent : M.Parent n n') (hnotprim : ¬ M.PrimitivePair layers n n') :
    (lemma126Tree d M epsilon R links layers X n n' i m₀).subCases = 2 ∧
    ∀ b : OperationTree.Branch (lemma126Tree d M epsilon R links layers X n n' i m₀),
      b.Legal ⟨mol, R⟩ ∧
      (∃ Y : M.CutComponent, (b.run ⟨mol, R⟩).molecule[i]? = some Y ∧
        (GoodnessContext.mk epsilon (b.run ⟨mol, R⟩).restriction links layers :
          GoodnessContext d M).IsGood ((b.run ⟨mol, R⟩).molecule.take i) Y) ∧
      ((b.run ⟨mol, R⟩).molecule = mol ∨
        ((b.run ⟨mol, R⟩).molecule = mol.cutAt i {m₀} ∧
          ∃ Z : M.CutComponent, (b.run ⟨mol, R⟩).molecule[i + 1]? = some Z ∧ Z.IsTwo)) := by
  classical
  refine ⟨lemma126Tree_subCases d M epsilon R links layers X n n' i m₀, ?_⟩
  -- the far sub-case, common to both trees
  have hfarCase : ∀ hjv : 0 < 2,
      (GoodnessContext.mk epsilon (R ∩ timeCases d M epsilon n n' ⟨0, hjv⟩) links layers :
        GoodnessContext d M).IsGood (mol.take i) X := by
    intro hjv
    set ctx : GoodnessContext d M :=
      ⟨epsilon, R ∩ timeCases d M epsilon n n' ⟨0, hjv⟩, links, layers⟩ with hctx
    have htime' : TimeMonotone M ctx.restriction := fun z hz => htime z hz.1
    have hfar : ctx.TimesFar n n' := fun z hz => hz.2
    obtain ⟨hgood, _⟩ := M.lemma_12_6_of_witness hpath hacyclic htop hbottom hfull ctx htime'
      h1043 hsound hX h33 hmk₀ hatoms₀ htwoAt hatoms hparent hnotprim
    exact Or.inr (Or.inl (hgood hfar))
  -- the near sub-case
  have hnearCase : ∀ hjv : 1 < 2,
      let ctx : GoodnessContext d M :=
        ⟨epsilon, R ∩ timeCases d M epsilon n n' ⟨1, hjv⟩, links, layers⟩
      ctx.IsGoodThirtyThreeA X ∨
        (ctx.IsGoodThree (mol.take i) (X.piece {m₀}) ∧ (X.remainder {m₀}).IsTwo) := by
    intro hjv ctx
    have htime' : TimeMonotone M ctx.restriction := fun z hz => htime z hz.1
    have hnear : ctx.TimesNear n n' := fun z hz => le_of_lt hz.2
    obtain ⟨_, hnearGood⟩ := M.lemma_12_6_of_witness hpath hacyclic htop hbottom hfull ctx htime'
      h1043 hsound hX h33 hmk₀ hatoms₀ htwoAt hatoms hparent hnotprim
    exact hnearGood hnear
  unfold lemma126Tree
  by_cases hgood33 : (GoodnessContext.mk epsilon (R ∩ timeCases d M epsilon n n' ⟨1, by norm_num⟩)
      links layers : GoodnessContext d M).IsGoodThirtyThreeA X
  · rw [ite_eq_left hgood33]
    intro b
    change OperationTree.Branch (OperationTree.split 2 _ _) at b
    cases b with
    | split j b' =>
        obtain ⟨jv, hjv⟩ := j
        change OperationTree.Branch OperationTree.leaf at b'
        cases b'
        refine ⟨⟨timeCases_wellFormed d M epsilon n n', trivial⟩, ⟨X, hX, ?_⟩, Or.inl rfl⟩
        rcases (show jv = 0 ∨ jv = 1 by omega) with rfl | rfl
        · exact hfarCase hjv
        · exact Or.inr (Or.inl hgood33)
  · rw [ite_eq_right hgood33]
    intro b
    change OperationTree.Branch (OperationTree.split 2 _ _) at b
    cases b with
    | split j b' =>
        obtain ⟨jv, hjv⟩ := j
        rcases (show jv = 0 ∨ jv = 1 by omega) with rfl | rfl
        · change OperationTree.Branch OperationTree.leaf at b'
          cases b'
          exact ⟨⟨timeCases_wellFormed d M epsilon n n', trivial⟩, ⟨X, hX, hfarCase hjv⟩, Or.inl rfl⟩
        · change OperationTree.Branch (OperationTree.cut i {m₀} OperationTree.leaf) at b'
          cases b' with
          | cut b'' =>
              cases b''
              rcases hnearCase hjv with h | ⟨hgood3, htwo⟩
              · exact absurd h hgood33
              have hne : ({m₀} : Finset M.Atom) ≠ ∅ := Finset.singleton_ne_empty m₀
              have hrest : X.atoms \ {m₀} ≠ ∅ := by
                rw [hatoms₀]
                intro h
                have : k₀ ∈ ({m₀, k₀} : Finset M.Atom) \ {m₀} :=
                  Finset.mem_sdiff.mpr ⟨by simp, by rw [Finset.mem_singleton]; exact Ne.symm hmk₀⟩
                rw [h] at this
                exact Finset.notMem_empty k₀ this
              have hcut := mol.cutAt_eq_append_of_proper hX hne hrest
              have hlen := mol.length_take_of_getElem hX
              have htake : (mol.cutAt i {m₀}).take i = mol.take i := by
                rw [hcut, List.append_assoc, List.take_left' hlen]
              refine ⟨⟨timeCases_wellFormed d M epsilon n n',
                ⟨X, hX, by rw [hatoms₀]; exact Finset.singleton_subset_iff.mpr (by simp)⟩, trivial⟩,
                ⟨X.piece {m₀}, mol.cutAt_getElem_piece hX hne hrest, ?_⟩,
                Or.inr ⟨rfl, X.remainder {m₀}, mol.cutAt_getElem_remainder hX hne hrest, htwo⟩⟩
              show (GoodnessContext.mk epsilon (R ∩ timeCases d M epsilon n n' ⟨1, hjv⟩) links layers :
                GoodnessContext d M).IsGood ((mol.cutAt i {m₀}).take i) (X.piece {m₀})
              rw [htake]
              exact Or.inl hgood3

end Boltzmann.Molecule.RawIncidence
