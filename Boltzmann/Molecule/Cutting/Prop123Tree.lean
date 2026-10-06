module

public import Boltzmann.Molecule.Cutting.Prop123Run

/-!
# Proposition 12.3

Locked source: arXiv:2408.07818v3, Proposition 12.3, printed pages 129–131:

> "Proposition 12.3. Suppose `M` is a molecule as in Proposition 10.4 and
> `|H| ≥ (C₁₂*)⁻¹ · ρ`. Then Proposition 9.7 is true. ...  We shall prove
> that `ν := |H| − #{4} − #ee ≥ 0`, and that
> `(υ/2)·#good + ν ≥ (υ/8)·(C₁₂*)⁻¹·ρ`. (12.2)"

The combinatorial content, proved here, is: after splitting the support
into `2^Y` sub-cases (one near/far dichotomy per cyclic component, Definition
8.9), the cutting sequence of an execution of UP that cuts the cyclic
components first is legal on every branch and produces a final molecule with

* `#{4} + #ee ≤ |H|` (so `ν ≥ 0`), and
* `|H| ≤ 16 · (#good + #good empty ends + ν)`,

where `#good` counts the good components of Definition 9.4(3) along the
branch and the good empty ends are those of Definition 9.4(3f).  The printed
constant is `4` in (12.6); it is `16` here because the links provide `Z/8`
good molecules rather than `Z/2` (see `Prop123Run`).  From
`|H| ≥ (C₁₂*)⁻¹ ρ` and `υ ≤ 1` this gives
`(υ/2)·#good + ν ≥ (υ/2)(#good + ν) ≥ (υ/32)(C₁₂*)⁻¹ρ`, the form of (12.2)
with `υ/8` replaced by `υ/32`; the number of sub-cases `2^Y ≤ 2^{|M|}` is the
one the paper accepts in Proposition 9.7.

The molecule is nonempty (a molecule of Proposition 10.4 has atoms), full,
regular, satisfies Proposition 10.4 (2), (8) and (9) and Definition 3.20
(1b)–(1c) as named hypotheses; the base support restriction is any set
constant along maximal ov-segments.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## Nested near/far splittings -/

/-- **Definition 8.9, iterated:** one near/far dichotomy per listed pair of
edges, followed by an operation tree. -/
def splitTree (d : ℕ) (M : RawIncidence) (epsilon : ℝ) :
    List (M.Edge × M.Edge) → OperationTree M (Definition94Variables d M) →
      OperationTree M (Definition94Variables d M)
  | [], t => t
  | pr :: rest, t =>
      OperationTree.split 2 (nearFarCases d M epsilon pr.1 pr.2) fun _ => splitTree d M epsilon rest t

theorem splitTree_subCases (d : ℕ) (M : RawIncidence) (epsilon : ℝ) :
    ∀ (pairs : List (M.Edge × M.Edge)) (t : OperationTree M (Definition94Variables d M)),
      (splitTree d M epsilon pairs t).subCases = 2 ^ pairs.length * t.subCases
  | [], t => by simp [splitTree]
  | pr :: rest, t => by
      simp only [splitTree, OperationTree.subCases, splitTree_subCases d M epsilon rest t,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, List.length_cons,
        pow_succ]
      ring

/-- A branch of the nested splittings followed by a cutting sequence chooses
one sub-case per pair and then follows the forced cutting branch, on the
restricted support. -/
theorem splitTree_branch (d : ℕ) (M : RawIncidence) (epsilon : ℝ) :
    ∀ (pairs : List (M.Edge × M.Edge)) (cuts : List (Finset M.Atom))
      (b : OperationTree.Branch (splitTree d M epsilon pairs
        (OperationTree.ofCuts M (Definition94Variables d M) cuts 0)))
      (mol : M.CutMolecule) (R : Set (Definition94Variables d M)),
      ∃ R' : Set (Definition94Variables d M), R' ⊆ R ∧
        (∀ pr ∈ pairs, ∃ j : Fin 2, R' ⊆ nearFarCases d M epsilon pr.1 pr.2 j) ∧
        b.run ⟨mol, R⟩ =
          (OperationTree.branchOfCuts M (Definition94Variables d M) cuts 0).run ⟨mol, R'⟩ ∧
        (b.Legal ⟨mol, R⟩ ↔
          (OperationTree.branchOfCuts M (Definition94Variables d M) cuts 0).Legal ⟨mol, R'⟩)
  | [], cuts, b, mol, R => by
      have hb := OperationTree.Branch.eq_branchOfCuts M (Definition94Variables d M) cuts 0 b
      subst hb
      exact ⟨R, le_rfl, by simp, rfl, Iff.rfl⟩
  | pr :: rest, cuts, b, mol, R => by
      change OperationTree.Branch (OperationTree.split 2 _ _) at b
      cases b with
      | split j b' =>
          obtain ⟨R', hR', hcases, hrun, hlegal⟩ := splitTree_branch d M epsilon rest cuts b' mol
            (R ∩ nearFarCases d M epsilon pr.1 pr.2 j)
          refine ⟨R', hR'.trans Set.inter_subset_left, ?_, hrun, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨j, hR'.trans Set.inter_subset_right⟩
            · exact hcases q hq
          · show (OperationTree.SplitWellFormed _ ∧ b'.Legal ⟨mol, R ∩ _⟩) ↔ _
            rw [hlegal]
            exact ⟨fun h => h.2, fun h => ⟨nearFarCases_wellFormed d M epsilon pr.1 pr.2, h⟩⟩

end RawIncidence

namespace MoleculeData

open RawIncidence

attribute [local instance] Classical.propDecidable

/-- **Proposition 12.3, combinatorial content.**  On a molecule of
Proposition 10.4 (full, nonempty, regular, with Proposition 10.4 (2), (8),
(9) and Definition 3.20 (1b)–(1c) as hypotheses), for every dimension, every
`ε` and every base support restriction constant along maximal ov-segments,
there is an operation tree with `2^Y` sub-cases along each of whose branches
the cutting sequence is legal and the final molecule satisfies
`#{4} + #ee ≤ |H|` and `|H| ≤ 16·(#good + #good empty ends + ν)` with
`ν = |H| − #{4} − #ee`. -/
theorem proposition_12_3 (data : MoleculeData) (h : data.WellFormed)
    (hB : ∀ layer, data.Definition320ClauseBAt h layer)
    (hspan : data.layers.AllParticleLinesHaveNonemptyLifespan)
    (hreg : data.incidence.IsRegular) (h104 : data.incidence.NoTwoOvSegments)
    (hfull : data.incidence.IsFull) (hnoTop : data.incidence.NoCTopFixedEnd)
    (hne : (Finset.univ : Finset data.incidence.Atom).Nonempty)
    (h108 : data.AtMostTwoLinksPerEnd) (hloop : data.LinksLoopless)
    (h109 : data.Prop104NineTop h.linePathWellFormed)
    (d : ℕ) (epsilon : ℝ) (R₀ : Set (Definition94Variables d data.incidence))
    (hconst : SegmentConstant data.incidence R₀) :
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases = 2 ^ data.yCount h.linePathWellFormed ∧
      ∀ b : OperationTree.Branch tree,
        b.Legal (baseState data.incidence R₀) ∧
        GoodnessContext.fourCount (b.run (baseState data.incidence R₀)).molecule +
            GoodnessContext.emptyEndCount data.incidence ≤ data.layers.rootLineNumber ∧
        data.layers.rootLineNumber ≤
          16 * ((GoodnessContext.mk epsilon (b.run (baseState data.incidence R₀)).restriction
              data.links data.layers : GoodnessContext d data.incidence).goodCount
              (b.run (baseState data.incidence R₀)).molecule +
            data.goodEmptyEndCount (GoodnessContext.mk epsilon
              (b.run (baseState data.incidence R₀)).restriction data.links data.layers) +
            (data.layers.rootLineNumber -
              (GoodnessContext.fourCount (b.run (baseState data.incidence R₀)).molecule +
                GoodnessContext.emptyEndCount data.incidence))) := by
  classical
  have hpath := h.linePathWellFormed
  have hacyclic := h.parentAcyclic
  have htop := h.atomsHaveTwoTopPorts
  have hbottom := h.atomsHaveTwoBottomPorts
  obtain ⟨R⟩ := data.exists_cyclicFirstRun hpath hacyclic hreg htop hbottom hfull hnoTop
  -- the near/far dichotomy of each cyclic component (Proposition 12.2(4))
  have hsplit : ∀ W ∈ data.cyclicComponents hpath, ∃ e1 e2 : data.incidence.Edge,
      ∀ {d : ℕ} (ctx : GoodnessContext d data.incidence),
        SegmentConstant data.incidence ctx.restriction →
          (ctx.PositionsNear e1 e2 → GoodPieceExistsIn ctx (data.atomsOf W) R.steps) ∧
          (ctx.PositionsFar e1 e2 → GoodPieceExistsIn ctx (data.atomsOf W) R.steps) := by
    intro W hW
    have hcyc : data.Cyclic hpath W := (Finset.mem_filter.mp hW).2
    have h33 := data.incidence.exists_thirtyThreeIn_of_cyclic hpath hacyclic hreg htop hbottom h104
      hfull hnoTop (data.incidence.bondComponentRepresentative Finset.univ W) hcyc R.run
      R.fin_empty
    exact data.incidence.prop122_four_split_in hpath hacyclic hreg htop hbottom h104 hfull hnoTop
      (data.segmentClosed_atomsOf hpath hacyclic W) R.run h33
  choose e1 e2 he using hsplit
  let pairs : List (data.incidence.Edge × data.incidence.Edge) :=
    (data.cyclicComponents hpath).attach.toList.map fun W => (e1 W.1 W.2, e2 W.1 W.2)
  have hinv₀ := data.incidence.toyUp_initial_invariant
  have hwhole : ([CutComponent.whole data.incidence] : data.incidence.CutMolecule) =
      [] ++ CutMolecule.optional (CutComponent.remainderOf data.incidence
        data.incidence.initialUpState.remaining) := by
    rw [CutMolecule.optional_of_ne _ (Finset.nonempty_iff_ne_empty.mp hne)]
    rfl
  have hfinal : CutMolecule.optional (CutComponent.remainderOf data.incidence R.fin.remaining) =
      [] := CutMolecule.optional_of_eq _ R.fin_empty
  refine ⟨splitTree d data.incidence epsilon pairs
    (OperationTree.ofCuts data.incidence _ (data.incidence.upRunCuts R.steps) 0), ?_, ?_⟩
  · rw [splitTree_subCases, OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence data.incidence _ _ 0), mul_one, List.length_map,
      Finset.length_toList, Finset.card_attach]
    rfl
  intro b
  obtain ⟨R', hR'sub, hcases, hrun, hlegal⟩ := splitTree_branch d data.incidence epsilon pairs
    (data.incidence.upRunCuts R.steps) b [CutComponent.whole data.incidence] R₀
  have hrunEq := R.run.run_ofCuts data.incidence (Definition94Variables d data.incidence) hinv₀ [] R'
  have hlegal' := R.run.legal_ofCuts data.incidence (Definition94Variables d data.incidence) hinv₀
    [] R'
  simp only [List.length_nil] at hrunEq hlegal'
  have hstate : b.run (baseState data.incidence R₀) =
      ⟨data.incidence.upRunPieces R.steps, R'⟩ := by
    show b.run ⟨[CutComponent.whole data.incidence], R₀⟩ = _
    rw [hrun, hwhole, hrunEq]
    simp only [hfinal, List.nil_append, List.append_nil]
  refine ⟨?_, ?_⟩
  · show b.Legal ⟨[CutComponent.whole data.incidence], R₀⟩
    rw [hlegal, hwhole]
    exact hlegal'
  rw [hstate]
  dsimp only
  set ctx : GoodnessContext d data.incidence := ⟨epsilon, R', data.links, data.layers⟩ with hctx
  have hconst' : SegmentConstant data.incidence ctx.restriction := hconst.mono hR'sub
  -- the `Y` good molecules
  have hgoodY : ∀ W ∈ data.cyclicComponents hpath,
      GoodPieceExistsIn ctx (data.atomsOf W) R.steps := by
    intro W hW
    obtain ⟨hnearCase, hfarCase⟩ := he W hW ctx hconst'
    obtain ⟨j, hj⟩ := hcases (e1 W hW, e2 W hW)
      (List.mem_map.mpr ⟨⟨W, hW⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    rcases (show j.1 = 0 ∨ j.1 = 1 by have := j.2; omega) with hj0 | hj1
    · apply hnearCase
      intro z hz
      have hmem := hj hz
      obtain ⟨jv, hjv⟩ := j
      simp only at hj0
      subst hj0
      exact hmem
    · apply hfarCase
      intro z hz
      have hmem := hj hz
      obtain ⟨jv, hjv⟩ := j
      simp only at hj1
      subst hj1
      exact le_of_lt hmem
  have hY := data.yCount_le_card_cyclicGoodIndices hpath ctx R.steps hgoodY
  have hZ := data.zCount_le_card_acyclicGoodIndices hpath hacyclic hreg htop hbottom h104 hfull
    hnoTop h108 hloop R ctx rfl
  have hG := data.card_cyclicGoodIndices_add_card_acyclicGoodIndices_le hpath ctx
    (data.incidence.upRunPieces R.steps)
  have hee := data.goodEmptyEndCount_eq h hB hspan h109 ctx rfl
  have h123 := data.rootLineNumber_le h hpath h108 h109
  have h124 := data.xCount_add_two_mul_le h hB hspan
  have hfour : GoodnessContext.fourCount (data.incidence.upRunPieces R.steps) ≤
      data.incidence.bondComponentNumber Finset.univ :=
    (data.incidence.fourCount_upRunPieces_le hpath hacyclic hreg R.steps).trans
      ((data.incidence.toyUp_count_four_le_ovComponentCount hpath hacyclic hreg htop hbottom hnoTop
        R.run).trans data.incidence.ovComponentCount_le_bondComponentNumber_univ)
  have hcomp := data.bondComponentNumber_univ_add_emptyEndCount_le_rootLineNumber h hB hspan
  constructor <;> omega

end MoleculeData

end Boltzmann.Molecule
