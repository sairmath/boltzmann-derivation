module

public import Boltzmann.Molecule.Cutting.Prop122Four
public import Boltzmann.Molecule.Cutting.UpComponents

/-!
# Proposition 12.2(4) as an operation sequence with two sub-cases

Locked source: arXiv:2408.07818v3, Proposition 12.2(4), printed page 127:

> "(4) If `M` contains at most one deg 3 atom and contains a cycle, then we
> can split into 2 sub-cases such that for each sub-case we have `#good ≥ 1`."

The operation sequence is the cutting sequence of a complete execution of UP
(Definition 12.1), preceded by the splitting of Definition 8.9 into the two
sub-cases `|x_{e′1} − x_{e′2}| ≤ ε^{1−υ}` and `|x_{e′1} − x_{e′2}| > ε^{1−υ}`
determined in `Prop122Four`.  Along either branch the final molecule consists
of the pieces of the execution, and at least one of them is good in the sense
of Definition 9.4 for the restricted support.

The base support restriction is any set of associated variables constant
along maximal ov-segments, as the support of the integrand of (7.6) is.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## A good piece makes the good count positive -/

theorem GoodnessContext.one_le_goodCount_of_decomposition {d : ℕ}
    (ctx : GoodnessContext d M) {mol l₁ l₂ : M.CutMolecule} {X : M.CutComponent}
    (hmol : mol = l₁ ++ X :: l₂) (hgood : ctx.IsGood l₁ X) : 1 ≤ ctx.goodCount mol := by
  classical
  unfold GoodnessContext.goodCount
  have hlt : l₁.length < mol.length := by rw [hmol]; simp
  have hget : mol[l₁.length]? = some X := by
    rw [hmol, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have htake : mol.take l₁.length = l₁ := by rw [hmol, List.take_left]
  have hmem : l₁.length ∈ (List.range mol.length).filter fun i =>
      ∃ X, mol[i]? = some X ∧ ctx.IsGood (mol.take i) X := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨hlt, by simp only [decide_eq_true_eq]; exact ⟨X, hget, by rw [htake]; exact hgood⟩⟩
  exact List.length_pos_of_mem hmem

/-! ## Legality of the cutting sequence of an execution -/

/-- The forced branch of the cutting sequence of an execution is legal from
the prefix-plus-remainder state. -/
theorem ToyUpRun.legal_ofCuts (M : RawIncidence) (V : Type) {st fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (hrun : M.ToyUpRun st steps fin)
    (hinv : M.UpInvariant st) :
    ∀ (prefix_ : M.CutMolecule) (restriction : Set V),
      (OperationTree.branchOfCuts M V (M.upRunCuts steps) prefix_.length).Legal
        ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M st.remaining),
          restriction⟩ := by
  classical
  induction hrun with
  | nil st => intro _ _; trivial
  | @cons st st' fin A steps hstep _ ih =>
      intro prefix_ restriction
      have hsub := hstep.cut_subset hinv
      have hinv' := hstep.upInvariant hinv
      by_cases hA : A = ∅
      · subst hA
        have hst' : st'.remaining = st.remaining := by
          rw [hstep.remaining_eq_sdiff]; simp
        rw [M.upRunCuts_cons_of_empty]
        have h := ih hinv' prefix_ restriction
        rw [hst'] at h
        exact h
      · rw [M.upRunCuts_cons_of_ne st hA]
        have hne : st.remaining ≠ ∅ := by
          intro h
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
          have := hsub ha
          rw [h] at this
          exact Finset.notMem_empty a this
        set R := CutComponent.remainderOf M st.remaining with hRdef
        have hopt : CutMolecule.optional R = [R] := CutMolecule.optional_of_ne R hne
        rw [hopt]
        have hget : (prefix_ ++ [R])[prefix_.length]? = some R := by
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        have hpiece : CutMolecule.optional (R.piece A) = [R.piece A] :=
          CutMolecule.optional_of_ne _ (by rw [CutComponent.piece_atoms]; exact hA)
        have hrem : R.remainder A = CutComponent.remainderOf M st'.remaining := by
          rw [hstep.remaining_eq_sdiff, hRdef, CutComponent.remainder_remainderOf]
        have hcut : (prefix_ ++ [R]).cutAt prefix_.length A =
            (prefix_ ++ [R.piece A]) ++
              CutMolecule.optional (CutComponent.remainderOf M st'.remaining) := by
          rw [CutMolecule.cutAt_eq_append _ hget, List.take_left,
            List.drop_eq_nil_of_le (by simp), hpiece, hrem]
          simp
        have hlen : (prefix_ ++ [R.piece A]).length = prefix_.length + 1 := by simp
        have htail := ih hinv' (prefix_ ++ [R.piece A]) restriction
        rw [hlen] at htail
        show ((prefix_ ++ [R]).LegalCut prefix_.length A ∧
          (OperationTree.branchOfCuts M V (M.upRunCuts steps) (prefix_.length + 1)).Legal
            ⟨(prefix_ ++ [R]).cutAt prefix_.length A, restriction⟩)
        refine ⟨⟨R, hget, ?_⟩, ?_⟩
        · show A ⊆ st.remaining
          exact hsub
        · rw [hcut]; exact htail

/-! ## The splitting tree -/

/-- **Definition 8.9 for the dichotomy of Proposition 12.2(4).**  The two
sub-cases `|x_{e1} − x_{e2}| ≤ ε^{1−υ}` and `|x_{e1} − x_{e2}| > ε^{1−υ}`. -/
def nearFarCases (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (e1 e2 : M.Edge) :
    Fin 2 → Set (Definition94Variables d M)
  | ⟨0, _⟩ => {z | dist (z.1 e1).1 (z.1 e2).1 ≤ nearThreshold d epsilon}
  | ⟨1, _⟩ => {z | nearThreshold d epsilon < dist (z.1 e1).1 (z.1 e2).1}

theorem nearFarCases_wellFormed (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (e1 e2 : M.Edge) :
    OperationTree.SplitWellFormed (nearFarCases d M epsilon e1 e2) := by
  intro z
  by_cases h : dist (z.1 e1).1 (z.1 e2).1 ≤ nearThreshold d epsilon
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

/-- A cutting sequence has only its forced branch. -/
theorem OperationTree.Branch.eq_branchOfCuts (M : RawIncidence) (V : Type) :
    ∀ (cuts : List (Finset M.Atom)) (k : ℕ)
      (b : OperationTree.Branch (OperationTree.ofCuts M V cuts k)),
      b = OperationTree.branchOfCuts M V cuts k
  | [], _, b => by
      change OperationTree.Branch OperationTree.leaf at b
      cases b
      rfl
  | A :: rest, k, b => by
      change OperationTree.Branch (OperationTree.cut k A (OperationTree.ofCuts M V rest (k + 1)))
        at b
      cases b with
      | cut b' =>
          rw [OperationTree.Branch.eq_branchOfCuts M V rest (k + 1) b']
          rfl

/-- The operation tree of Proposition 12.2(4): split into the two sub-cases,
then cut as the execution of UP does. -/
def prop122FourTree (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (e1 e2 : M.Edge)
    (cuts : List (Finset M.Atom)) : OperationTree M (Definition94Variables d M) :=
  OperationTree.split 2 (nearFarCases d M epsilon e1 e2) fun _ =>
    OperationTree.ofCuts M (Definition94Variables d M) cuts 0

theorem prop122FourTree_subCases (d : ℕ) (M : RawIncidence) (epsilon : ℝ) (e1 e2 : M.Edge)
    (cuts : List (Finset M.Atom)) : (prop122FourTree d M epsilon e1 e2 cuts).subCases = 2 := by
  simp [prop122FourTree, OperationTree.subCases,
    OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence M _ cuts 0)]

/-- The base state: the whole molecule and a base support restriction. -/
def baseState (M : RawIncidence) {d : ℕ} (R₀ : Set (Definition94Variables d M)) :
    OperationTree.State M (Definition94Variables d M) :=
  ⟨[CutComponent.whole M], R₀⟩

/-- **Proposition 12.2(4).**  On a full, connected molecule without degree-2
atoms, with at most one degree-3 atom and containing a cycle, any complete
execution of UP yields, after splitting the support into two sub-cases,
an operation tree with two sub-cases along each of whose branches the final
molecule consists of the pieces of the execution and contains at least one
good molecule (Definition 9.4), for every base support restriction constant
along ov-segments, every `ε`, every initial-link data and every layering.
The printed statement also assumes at most one degree-3 atom; the argument
does not use that assumption, and it is not required here. -/
theorem prop122_four (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hne : (Finset.univ : Finset M.Atom).Nonempty)
    (hfull : M.IsFull) (hnoTop : M.NoCTopFixedEnd)
    (hno2 : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    (hcyc : M.IsRecollisional hpath.bondOrientation Finset.univ) {fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    ∃ e1 e2 : M.Edge, ∀ (d : ℕ) (epsilon : ℝ) (R₀ : Set (Definition94Variables d M)),
      SegmentConstant M R₀ → ∀ (links : InitialLinkData M) (layers : LayerData M),
      let tree := prop122FourTree d M epsilon e1 e2 (M.upRunCuts steps)
      tree.subCases = 2 ∧
      ∀ b : OperationTree.Branch tree,
        b.Legal (baseState M R₀) ∧
        (b.run (baseState M R₀)).molecule = M.upRunPieces steps ∧
        1 ≤ (GoodnessContext.mk epsilon (b.run (baseState M R₀)).restriction links layers :
          GoodnessContext d M).goodCount (b.run (baseState M R₀)).molecule := by
  classical
  have h33 := M.prop122_three_thirtyThree hpath hacyclic hreg htop hbottom h104 hconn hne hnoTop
    hno2 (Or.inl hcyc) hrun hfin
  obtain ⟨e1, e2, hsplit⟩ := M.prop122_four_split hpath hacyclic hreg htop hbottom h104 hconn hfull
    hnoTop hno2 hrun h33
  refine ⟨e1, e2, fun d epsilon R₀ hconst links layers => ⟨prop122FourTree_subCases _ _ _ _ _ _, ?_⟩⟩
  intro b
  -- the initial state is the whole molecule with an empty prefix
  have hbase : baseState M R₀ = ⟨[] ++ CutMolecule.optional (CutComponent.remainderOf M
      M.initialUpState.remaining), R₀⟩ := by
    unfold baseState
    congr 1
    rw [CutMolecule.optional_of_ne _ (Finset.nonempty_iff_ne_empty.mp hne)]
    rfl
  have hinv₀ := M.toyUp_initial_invariant
  -- a branch chooses a sub-case and then follows the forced cutting branch
  cases b with
  | split j b' =>
      have hrunEq := hrun.run_ofCuts M (Definition94Variables d M) hinv₀ []
        (R₀ ∩ nearFarCases d M epsilon e1 e2 j)
      have hlegal := hrun.legal_ofCuts M (Definition94Variables d M) hinv₀ []
        (R₀ ∩ nearFarCases d M epsilon e1 e2 j)
      have hforced : b' = OperationTree.branchOfCuts M (Definition94Variables d M)
          (M.upRunCuts steps) 0 :=
        OperationTree.Branch.eq_branchOfCuts M _ _ 0 b'
      subst hforced
      simp only [List.length_nil] at hrunEq hlegal
      have hfinal : CutMolecule.optional (CutComponent.remainderOf M fin.remaining) = [] :=
        CutMolecule.optional_of_eq _ (by show fin.remaining = ∅; exact hfin)
      refine ⟨⟨nearFarCases_wellFormed d M epsilon e1 e2, ?_⟩, ?_, ?_⟩
      · show (OperationTree.branchOfCuts M _ (M.upRunCuts steps) 0).Legal
          ⟨[CutComponent.whole M], R₀ ∩ nearFarCases d M epsilon e1 e2 j⟩
        rw [show ([CutComponent.whole M] : M.CutMolecule) = [] ++ CutMolecule.optional
          (CutComponent.remainderOf M M.initialUpState.remaining) from by
            rw [CutMolecule.optional_of_ne _ (Finset.nonempty_iff_ne_empty.mp hne)]; rfl]
        exact hlegal
      · show ((OperationTree.branchOfCuts M _ (M.upRunCuts steps) 0).run
          ⟨[CutComponent.whole M], R₀ ∩ nearFarCases d M epsilon e1 e2 j⟩).molecule = _
        rw [show ([CutComponent.whole M] : M.CutMolecule) = [] ++ CutMolecule.optional
          (CutComponent.remainderOf M M.initialUpState.remaining) from by
            rw [CutMolecule.optional_of_ne _ (Finset.nonempty_iff_ne_empty.mp hne)]; rfl]
        rw [hrunEq]
        simp only [hfinal, List.nil_append, List.append_nil]
      · show 1 ≤ (GoodnessContext.mk epsilon ((OperationTree.branchOfCuts M _ (M.upRunCuts steps) 0).run
          ⟨[CutComponent.whole M], R₀ ∩ nearFarCases d M epsilon e1 e2 j⟩).restriction links layers :
            GoodnessContext d M).goodCount ((OperationTree.branchOfCuts M _ (M.upRunCuts steps) 0).run
          ⟨[CutComponent.whole M], R₀ ∩ nearFarCases d M epsilon e1 e2 j⟩).molecule
        rw [show ([CutComponent.whole M] : M.CutMolecule) = [] ++ CutMolecule.optional
          (CutComponent.remainderOf M M.initialUpState.remaining) from by
            rw [CutMolecule.optional_of_ne _ (Finset.nonempty_iff_ne_empty.mp hne)]; rfl]
        rw [hrunEq]
        simp only [hfinal, List.nil_append, List.append_nil]
        set ctx : GoodnessContext d M :=
          ⟨epsilon, R₀ ∩ nearFarCases d M epsilon e1 e2 j, links, layers⟩ with hctx
        have hconst' : SegmentConstant M ctx.restriction :=
          hconst.mono Set.inter_subset_left
        obtain ⟨hnearCase, hfarCase⟩ := hsplit ctx hconst'
        have hgood : GoodPieceExists ctx steps := by
          rcases (show j.1 = 0 ∨ j.1 = 1 by have := j.2; omega) with hj | hj
          · have hcase : nearFarCases d M epsilon e1 e2 j = {z : Definition94Variables d M |
                dist (z.1 e1).1 (z.1 e2).1 ≤ nearThreshold d epsilon} := by
              obtain ⟨jv, hjv⟩ := j
              simp only at hj
              subst hj
              rfl
            apply hnearCase
            intro z hz
            have h := hz.2
            rw [hcase] at h
            exact h
          · have hcase : nearFarCases d M epsilon e1 e2 j = {z : Definition94Variables d M |
                nearThreshold d epsilon < dist (z.1 e1).1 (z.1 e2).1} := by
              obtain ⟨jv, hjv⟩ := j
              simp only at hj
              subst hj
              rfl
            apply hfarCase
            intro z hz
            have h := hz.2
            rw [hcase] at h
            exact le_of_lt h
        obtain ⟨l₁, X, l₂, hmol, hX⟩ := hgood
        exact ctx.one_le_goodCount_of_decomposition hmol hX

end Boltzmann.Molecule.RawIncidence
