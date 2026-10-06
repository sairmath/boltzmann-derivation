module

public import Boltzmann.Molecule.Cutting.Lemma126
public import Boltzmann.Molecule.Cutting.Prop123Run

/-!
# Proposition 12.5, Choice 1, on one component

Locked source: arXiv:2408.07818v3, proof of Proposition 12.5, Choice 1,
printed page 133:

> "Choice 1: in this choice we will gain from `X`.  For each component `Q′`
> of `Q`, choose one pair `{n_j, n′_j}` in it, then cut `{n_j, n′_j}` as free
> (Figure 45), which is a good `{44}` molecule due to the restrictions
> `|x_{e_j} − x_{e′_j}| ≤ ε^{1−υ}` and `|v_{e_j} − v_{e′_j}| ≤ ε^{1−υ}`.
> Recall that `S_{n_j}` is the set of descendants of `n_j`.  We next prove
> that `n′_j` has no ov-parent `q ≠ n_j` that is a C-atom in `S_{n_j}`. ...
> Now, we have proved that the above `q` does not exist; this implies that,
> after cutting `{n_j, n′_j}` as free, there is no C-top fixed end in
> `Q′ \ S_{n_j}` (recall that `n′_j ∈ S_{n_j}`), and no C-bottom fixed end in
> `S_{n_j}`, in particular the monotonicity property (MONO) in Proposition
> 12.2 is true.  Since this property is preserved under UP, we can then
> repeat the steps in Definition 12.1 (3) and subsequently apply UP to the
> rest of `Q′` to cut it into elementary molecules.  By applying this to each
> component `Q′` of `Q`, we obtain `#good ≥ X` and `#{4} = 0`."

This file treats one component `Q′`, taken as the whole (full, ov-connected)
molecule `M`, as the printed proof does ("for each component `Q′` of `Q`"):
the pair is cut as free from `M`, the algorithm UP is resumed in phase (3)
of Definition 12.1 with `S_n` the surviving descendants of `n`, and the
cutting sequence obtained is legal, consists of elementary molecules, has at
least one good molecule and no `{4}` molecule.  The property of `Q′` used to
exclude the ov-parent `q` is the instance of Proposition 10.4(3) recorded as
`DescendantOvParentChain`: a descending path from `n` to a C-atom `q` that is
an ov-parent of `n′` refines to a chain of C-atoms as in Definition 12.4.
The gluing of the components `Q′` into the operation sequence on the whole
molecule (cutting `Q` as free, then `M_{>ℓ′}` and `M_{<ℓ′} ∪ (M_{ℓ′} \ Q)`)
is not formalized here: the algorithm UP is only formalized on the remainder
of the whole molecule, not on a free piece.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Prepending one cut to a cutting sequence -/

/-- Cutting `A` from the remainder of `S`, then following further cuts. -/
theorem branchOfCuts_cons_run (M : RawIncidence) (V : Type) {S A : Finset M.Atom} (hA : A ≠ ∅)
    (cuts : List (Finset M.Atom)) (prefix_ : M.CutMolecule) (R : Set V) :
    (OperationTree.branchOfCuts M V (A :: cuts) prefix_.length).run
        ⟨prefix_ ++ [CutComponent.remainderOf M S], R⟩ =
      (OperationTree.branchOfCuts M V cuts (prefix_.length + 1)).run
        ⟨(prefix_ ++ [(CutComponent.remainderOf M S).piece A]) ++
          CutMolecule.optional (CutComponent.remainderOf M (S \ A)), R⟩ := by
  classical
  show (OperationTree.branchOfCuts M V cuts (prefix_.length + 1)).run
    ⟨(prefix_ ++ [CutComponent.remainderOf M S]).cutAt prefix_.length A, R⟩ = _
  congr 2
  have hget : (prefix_ ++ [CutComponent.remainderOf M S])[prefix_.length]? =
      some (CutComponent.remainderOf M S) := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  rw [CutMolecule.cutAt_eq_append _ hget A, List.take_left, List.drop_eq_nil_of_le (by simp),
    CutMolecule.optional_of_ne _ (by rw [CutComponent.piece_atoms]; exact hA),
    CutComponent.remainder_remainderOf]
  simp

/-- The prepended cut is legal when it takes a subset of the surviving atoms. -/
theorem branchOfCuts_cons_legal (M : RawIncidence) (V : Type) {S A : Finset M.Atom} (hA : A ≠ ∅)
    (hAS : A ⊆ S) (cuts : List (Finset M.Atom)) (prefix_ : M.CutMolecule) (R : Set V)
    (hlegal : (OperationTree.branchOfCuts M V cuts (prefix_.length + 1)).Legal
      ⟨(prefix_ ++ [(CutComponent.remainderOf M S).piece A]) ++
        CutMolecule.optional (CutComponent.remainderOf M (S \ A)), R⟩) :
    (OperationTree.branchOfCuts M V (A :: cuts) prefix_.length).Legal
      ⟨prefix_ ++ [CutComponent.remainderOf M S], R⟩ := by
  classical
  have hget : (prefix_ ++ [CutComponent.remainderOf M S])[prefix_.length]? =
      some (CutComponent.remainderOf M S) := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  refine ⟨⟨CutComponent.remainderOf M S, hget, hAS⟩, ?_⟩
  have hcut : (prefix_ ++ [CutComponent.remainderOf M S]).cutAt prefix_.length A =
      (prefix_ ++ [(CutComponent.remainderOf M S).piece A]) ++
        CutMolecule.optional (CutComponent.remainderOf M (S \ A)) := by
    rw [CutMolecule.cutAt_eq_append _ hget A, List.take_left, List.drop_eq_nil_of_le (by simp),
      CutMolecule.optional_of_ne _ (by rw [CutComponent.piece_atoms]; exact hA),
      CutComponent.remainder_remainderOf]
    simp
  rw [hcut]
  exact hlegal

/-! ## The state of UP after cutting the pair -/

/-- The state of Definition 12.1(3) after cutting `{n, n′}` as free: the
surviving atoms, the surviving descendants of `n` as `S_n`, and `n` as the
chosen atom. -/
noncomputable def pairState (M : RawIncidence) (n n' : M.Atom) : UpState M :=
  ⟨Finset.univ \ {n, n'}, M.descendantsIn (Finset.univ \ {n, n'}) n, {n}⟩

theorem pairState_upInvariant (M : RawIncidence) (n n' : M.Atom) :
    M.UpInvariant (M.pairState n n') := by
  refine ⟨M.descendantsIn_subset _ _, Or.inr ⟨n, rfl, rfl⟩, ?_⟩
  intro m hm hmem
  exfalso
  change ({n} : Finset M.Atom) = {m} at hm
  rw [Finset.singleton_inj] at hm
  subst hm
  change n ∈ Finset.univ \ {n, n'} at hmem
  simp at hmem

/-- **Proposition 10.4(3), the instance used by Choice 1:** a descending path
from `n` to a C-atom `q` that is an ov-parent of `n′` refines to a chain of
C-atoms from `n` to `n′` as in Definition 12.4. -/
def DescendantOvParentChain (M : RawIncidence) (layers : LayerData M) : Prop :=
  ∀ n n' q : M.Atom, layers.atomLayer n = layers.atomLayer n' → M.OvParent n n' →
    M.Precedes q n → M.OvParent q n' → M.atomKind q = .C → M.CChainFrom n n'

/-- A fixed end in a state lies on a broken segment (full molecule). -/
theorem not_segmentIntact_of_portForm_eq_fixed (M : RawIncidence) (hfull : M.IsFull)
    {S : Finset M.Atom} {p : M.Port} (h : M.portForm S p = .nonemptyEnd .fixed) :
    ¬ M.SegmentIntact S (M.portEdge p) := by
  intro hint
  rw [M.portForm_of_intact hint] at h
  exact (M.isFull_iff_no_fixedEnd.mp hfull) _ h

/-- **(MONO) after cutting a primitive pair** (page 133). -/
theorem pairState_monoProperty (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hfull : M.IsFull) (layers : LayerData M)
    (hchain : M.DescendantOvParentChain layers) {n n' : M.Atom}
    (hprim : M.PrimitivePair layers n n') : M.MonoProperty (M.pairState n n') := by
  classical
  obtain ⟨hlayer, hnn', hnochain⟩ := hprim
  have hn'n : M.Precedes n' n := M.precedes_of_ovParent hpath hnn'
  -- the cut atoms
  have hcut : ∀ b : M.Atom, b ∉ (M.pairState n n').remaining → b = n ∨ b = n' := by
    intro b hb
    rw [pairState] at hb
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_not] at hb
    exact hb
  constructor
  · -- no C-bottom fixed end in `S_n \ {n}`
    intro p hp hC hside hfix
    change M.portAtom p ∈ M.descendantsIn (Finset.univ \ {n, n'}) n \ {n} at hp
    rw [Finset.mem_sdiff, M.mem_descendantsIn, Finset.mem_singleton] at hp
    obtain ⟨⟨hpS, hpdesc⟩, hpn⟩ := hp
    have hprec : M.Precedes (M.portAtom p) n := by
      rcases hpdesc with h | h
      · exact absurd h hpn
      · exact h
    obtain ⟨b, hbseg, hbS⟩ := Finset.not_subset.mp
      (M.not_segmentIntact_of_portForm_eq_fixed hfull hfix)
    have hbne : b ≠ M.portAtom p := fun h => hbS (h ▸ hpS)
    have hsees : M.SeesAtom p b := M.seesAtom_of_cAtom_bottom hpath hside hC hbseg hbne
    have hbp : M.Precedes b (M.portAtom p) := M.precedes_of_seesAtom_bottom hpath hside hsees
    rcases hcut b hbS with rfl | rfl
    · exact hacyclic.precedes_asymm hprec hbp
    · -- the atom of `p` is an ov-parent of `n′` in `S_n`: excluded by primitivity
      apply hnochain
      refine hchain n b (M.portAtom p) hlayer hnn' hprec ?_ hC
      rcases hsees with ⟨_, low, hlow, hch⟩ | ⟨htop, _⟩
      · exact ⟨M.portEdge p, low, ⟨p, by simp [hside], rfl⟩, hlow, hch⟩
      · rw [hside] at htop; exact absurd htop (by decide)
  · -- no C-top fixed end outside `S_n \ {n}`
    intro p hp hC hside hfix
    change M.portAtom p ∈ (Finset.univ \ {n, n'}) \
      (M.descendantsIn (Finset.univ \ {n, n'}) n \ {n}) at hp
    obtain ⟨hpS, hpnot⟩ := Finset.mem_sdiff.mp hp
    have hpn : M.portAtom p ≠ n := by
      intro h
      have := hpS
      rw [h] at this
      simp at this
    have hnprec : ¬ M.Precedes (M.portAtom p) n := by
      intro h
      exact hpnot (Finset.mem_sdiff.mpr ⟨(M.mem_descendantsIn _ _ _).mpr ⟨hpS, Or.inr h⟩,
        by rw [Finset.mem_singleton]; exact hpn⟩)
    obtain ⟨b, hbseg, hbS⟩ := Finset.not_subset.mp
      (M.not_segmentIntact_of_portForm_eq_fixed hfull hfix)
    have hbne : b ≠ M.portAtom p := fun h => hbS (h ▸ hpS)
    have hsees : M.SeesAtom p b := M.seesAtom_of_cAtom_top hpath hside hC hbseg hbne
    have hpb : M.Precedes (M.portAtom p) b := M.precedes_of_seesAtom_top hpath hside hsees
    rcases hcut b hbS with rfl | rfl
    · exact hnprec hpb
    · exact hnprec (Relation.TransGen.trans hn'n hpb)

/-! ## No untouched component after the pair is cut -/

theorem untouchedComponents_pairState_eq_empty (M : RawIncidence)
    (hconn : M.IsOvConnected Finset.univ) (n n' : M.Atom) :
    M.untouchedComponents (M.pairState n n').remaining = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro W hW
  rw [untouchedComponents, Finset.mem_filter, M.mem_ovComponents] at hW
  obtain ⟨⟨a, _, rfl⟩, hsub⟩ := hW
  have hn : n ∈ M.ovComponentOf Finset.univ a :=
    (M.mem_ovComponentOf _ _ _).mpr ⟨Finset.mem_univ _, hconn a (Finset.mem_univ _) n
      (Finset.mem_univ _)⟩
  have := hsub hn
  rw [pairState] at this
  simp at this

/-! ## Choice 1 -/

/-- Every piece of an execution comes from a nonempty recorded cut. -/
theorem exists_step_of_mem_upRunPieces (M : RawIncidence) :
    ∀ (steps : List (UpState M × Finset M.Atom)) {X : M.CutComponent},
      X ∈ M.upRunPieces steps → ∃ (st : UpState M) (A : Finset M.Atom),
        (st, A) ∈ steps ∧ A ≠ ∅ ∧ X = (CutComponent.remainderOf M st.remaining).piece A := by
  classical
  intro steps
  induction steps with
  | nil => intro X hX; simp [upRunPieces] at hX
  | cons e rest ih =>
      intro X hX
      obtain ⟨st, A⟩ := e
      by_cases hA : A = ∅
      · simp only [upRunPieces, hA, ite_true] at hX
        obtain ⟨st', A', hmem, hA', rfl⟩ := ih hX
        exact ⟨st', A', List.mem_cons_of_mem _ hmem, hA', rfl⟩
      · rw [M.upRunPieces_cons_of_ne st hA] at hX
        rcases List.mem_cons.mp hX with rfl | hX
        · exact ⟨st, A, List.mem_cons_self, hA, rfl⟩
        · obtain ⟨st', A', hmem, hA', rfl⟩ := ih hX
          exact ⟨st', A', List.mem_cons_of_mem _ hmem, hA', rfl⟩

/-- A `{44}` component is not a `{4}` component. -/
theorem CutComponent.not_isFour_of_isFortyFour {X : M.CutComponent} (h : X.IsFortyFour) :
    ¬ X.IsFour := by
  rintro ⟨m, hm, _⟩
  obtain ⟨a, b, hab, hX, _⟩ := h
  rw [hX] at hm
  have h1 : a ∈ ({m} : Finset M.Atom) := hm ▸ Finset.mem_insert_self a {b}
  have h2 : b ∈ ({m} : Finset M.Atom) := hm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  rw [Finset.mem_singleton] at h1 h2
  exact hab (h1.trans h2.symm)

/-- **Proposition 12.5, Choice 1, on one component.**  On a full ov-connected
molecule with a strongly degenerate primitive pair `{n, n′}`, the cutting
sequence "cut `{n, n′}` as free, then resume UP in phase (3) with
`S_n`" is legal, ends in elementary molecules, has at least one good
molecule (the pair, Definition 9.4(3d)) and no `{4}` molecule. -/
theorem prop125_choice1 (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments) (hfull : M.IsFull)
    (hconn : M.IsOvConnected Finset.univ) {d : ℕ} (epsilon : ℝ)
    (R₀ : Set (Definition94Variables d M)) (links : InitialLinkData M) (layers : LayerData M)
    (hchain : M.DescendantOvParentChain layers) {n n' : M.Atom}
    (hsd : (GoodnessContext.mk epsilon R₀ links layers : GoodnessContext d M).StronglyDegeneratePair
      n n')
    (hprim : M.PrimitivePair layers n n') :
    ∃ cuts : List (Finset M.Atom),
      (OperationTree.branchOfCuts M (Definition94Variables d M) cuts 0).Legal (baseState M R₀) ∧
      (∀ X ∈ ((OperationTree.branchOfCuts M (Definition94Variables d M) cuts 0).run
        (baseState M R₀)).molecule, X.IsElementary) ∧
      1 ≤ (GoodnessContext.mk epsilon R₀ links layers : GoodnessContext d M).goodCount
        ((OperationTree.branchOfCuts M (Definition94Variables d M) cuts 0).run
          (baseState M R₀)).molecule ∧
      GoodnessContext.fourCount ((OperationTree.branchOfCuts M (Definition94Variables d M) cuts 0).run
        (baseState M R₀)).molecule = 0 := by
  classical
  set ctx : GoodnessContext d M := ⟨epsilon, R₀, links, layers⟩ with hctx
  have hne : n ≠ n' := hsd.1
  -- the execution of UP from the state after the pair is cut
  set st₁ := M.pairState n n' with hst₁
  have hinv₁ : M.UpInvariant st₁ := M.pairState_upInvariant n n'
  have hmono₁ : M.MonoProperty st₁ := M.pairState_monoProperty hpath hacyclic hfull layers hchain hprim
  obtain ⟨fin, hreach, hfin⟩ := M.exists_terminal_upRun hacyclic st₁ hinv₁
  obtain ⟨steps, hrun⟩ := M.toyUpRun_of_upReaches hreach
  have hst₁rem : st₁.remaining = Finset.univ \ {n, n'} := rfl
  -- the pieces
  have hpair : ({n, n'} : Finset M.Atom) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨n, by simp⟩
  have hrunEq := hrun.run_ofCuts M (Definition94Variables d M) hinv₁ [M.pairPiece n n'] R₀
  have hlegal := hrun.legal_ofCuts M (Definition94Variables d M) hinv₁ [M.pairPiece n n'] R₀
  simp only [List.length_singleton] at hrunEq hlegal
  have hfinal : CutMolecule.optional (CutComponent.remainderOf M fin.remaining) = [] :=
    CutMolecule.optional_of_eq _ hfin
  have hwhole : ([CutComponent.whole M] : M.CutMolecule) =
      [] ++ [CutComponent.remainderOf M Finset.univ] := rfl
  have hpiece : (CutComponent.remainderOf M Finset.univ).piece {n, n'} = M.pairPiece n n' := rfl
  refine ⟨{n, n'} :: M.upRunCuts steps, ?_, ?_⟩
  · show (OperationTree.branchOfCuts M _ ({n, n'} :: M.upRunCuts steps)
      ([] : M.CutMolecule).length).Legal ⟨[] ++ [CutComponent.remainderOf M Finset.univ], R₀⟩
    refine M.branchOfCuts_cons_legal (Definition94Variables d M) hpair (Finset.subset_univ _) _ [] R₀ ?_
    rw [hpiece]
    exact hlegal
  · have hstate : ((OperationTree.branchOfCuts M (Definition94Variables d M)
        ({n, n'} :: M.upRunCuts steps) 0).run (baseState M R₀)).molecule =
        M.pairPiece n n' :: M.upRunPieces steps := by
      show ((OperationTree.branchOfCuts M _ ({n, n'} :: M.upRunCuts steps)
        ([] : M.CutMolecule).length).run
          ⟨[] ++ [CutComponent.remainderOf M Finset.univ], R₀⟩).molecule = _
      rw [M.branchOfCuts_cons_run (Definition94Variables d M) hpair, hpiece]
      rw [hst₁rem] at hrunEq
      simp only [List.nil_append, List.length_nil] at hrunEq ⊢
      rw [hrunEq]
      simp [hfinal]
    rw [hstate]
    have hgood44 : ctx.IsGoodFortyFour (M.pairPiece n n') :=
      ctx.isGoodFortyFour_pairPiece_of_stronglyDegeneratePair hsd
    refine ⟨?_, ?_, ?_⟩
    · -- elementary molecules
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX
      · exact Or.inr (Or.inr (Or.inr (Or.inr hgood44.1)))
      · obtain ⟨st, A, hmem, hA, rfl⟩ := M.exists_step_of_mem_upRunPieces steps hX
        have hspec := hrun.entry_spec M hpath hacyclic hreg htop hbottom h104 hinv₁ hmono₁ (st, A) hmem
        exact (CutComponent.piece_remainderOf_isElementary_iff M hpath hacyclic hreg _ _).mpr
          (hspec.2.2 (Finset.nonempty_iff_ne_empty.mpr hA))
    · -- the pair is good
      exact ctx.one_le_goodCount_of_decomposition (l₁ := []) rfl
        (Or.inr (Or.inr (Or.inr (Or.inl hgood44))))
    · -- no `{4}` molecule
      have hcount : M.toyUpCount M.PieceIsFour steps = 0 := by
        have h := M.upTrace_count_le_untouchedComponents hpath hacyclic hreg htop hbottom
          hrun.upTrace hinv₁ hmono₁
        rw [M.untouchedComponents_pairState_eq_empty hconn n n', Finset.card_empty] at h
        omega
      have hle := M.fourCount_upRunPieces_le hpath hacyclic hreg steps
      unfold GoodnessContext.fourCount at hle ⊢
      rw [List.filter_cons_of_neg (by simpa using CutComponent.not_isFour_of_isFortyFour hgood44.1)]
      omega

end Boltzmann.Molecule.RawIncidence
