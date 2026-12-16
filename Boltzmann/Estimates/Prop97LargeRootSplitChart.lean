module

public import Boltzmann.Molecule.Cutting.Prop123Tree
public import Boltzmann.Molecule.ActualSplittingOperationTree

/-!
# Proposition 12.3, large root: the near/far splittings read through a chart

Locked source: arXiv:2408.07818v3, Proposition 12.3 and its proof, printed
pages 129–131, with the splitting of Proposition 12.2(4) (printed page 129):

> "We perform the splitting by considering the dichotomy: either
> `|x_{e′1} − x_{e′2}| ≤ ε^{1−υ}` or `|x_{e′1} − x_{e′2}| > ε^{1−υ}`."

and Definition 8.9 (a splitting decomposes `1` into indicator functions of
its sub-cases). In the proof of Proposition 12.3 one such dichotomy is
performed for each component of `M` containing a cycle, "possibly after
splitting into 2 sub-cases, but the total number of sub-cases caused by this
is bounded by `2^{|M|}`".

The existing tree `splitTree` of `Prop123Tree` reads the dichotomy on the
all-edge carrier `Definition94Variables`. The legal operation words of
Definition 8.10 (`ActualOperationWord`) carry their splittings on another
variable type. Here the same dichotomy is read through an arbitrary chart
`φ : V → Definition94Variables d M`: the sub-case supports are the preimages
of the two printed sub-cases. Since the two printed sub-cases use `≤` and `>`
of the same quantity, they partition every variable space exactly (no
boundary is discarded), and they are measurable for a measurable chart.

Proved here: the subcase count `2^{#pairs}`, the forced run and legality of
every branch (the run is the cutting sequence on a restricted support), the
inclusion of every branch cell in one printed sub-case per pair, and the
measurable certification of the whole tree.

Nonclaims: no goodness, no count of good molecules, no part of
Proposition 9.7 or of the large-root producer is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-! ## The printed sub-cases read through a chart -/

/-- **Definition 8.9 for the dichotomy of Proposition 12.2(4), read through a
chart.** The two sub-cases `|x_{e1} − x_{e2}| ≤ ε^{1−υ}` and
`|x_{e1} − x_{e2}| > ε^{1−υ}` of the variables `φ v`. -/
def largeRootNearFarCases {V : Type} (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (φ : V → Definition94Variables d M) (e1 e2 : M.Edge) : Fin 2 → Set V :=
  fun j => φ ⁻¹' nearFarCases d M epsilon e1 e2 j

theorem largeRootNearFarCases_wellFormed {V : Type} (d : ℕ) (M : RawIncidence)
    (epsilon : ℝ) (φ : V → Definition94Variables d M) (e1 e2 : M.Edge) :
    OperationTree.SplitWellFormed (largeRootNearFarCases d M epsilon φ e1 e2) :=
  fun v => nearFarCases_wellFormed d M epsilon e1 e2 (φ v)

/-- The two printed sub-cases are measurable sets of the all-edge carrier. -/
theorem measurableSet_nearFarCases (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (e1 e2 : M.Edge) (j : Fin 2) : MeasurableSet (nearFarCases d M epsilon e1 e2 j) := by
  have hdist : Measurable
      (fun z : Definition94Variables d M => dist (z.1 e1).1 (z.1 e2).1) :=
    (((measurable_pi_apply e1).comp measurable_fst).fst).dist
      (((measurable_pi_apply e2).comp measurable_fst).fst)
  obtain ⟨j, bound⟩ := j
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact measurableSet_le hdist measurable_const
  · exact measurableSet_lt measurable_const hdist

theorem measurableSet_largeRootNearFarCases {V : Type} [MeasurableSpace V] (d : ℕ)
    (M : RawIncidence) (epsilon : ℝ) {φ : V → Definition94Variables d M}
    (hφ : Measurable φ) (e1 e2 : M.Edge) (j : Fin 2) :
    MeasurableSet (largeRootNearFarCases d M epsilon φ e1 e2 j) :=
  (measurableSet_nearFarCases d M epsilon e1 e2 j).preimage hφ

/-! ## Nested splittings followed by an operation tree -/

/-- One printed near/far dichotomy per listed pair of edges, read through the
chart `φ`, followed by the operation tree `t`. -/
def largeRootSplitTree {V : Type} (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (φ : V → Definition94Variables d M) :
    List (M.Edge × M.Edge) → OperationTree M V → OperationTree M V
  | [], t => t
  | pr :: rest, t =>
      OperationTree.split 2 (largeRootNearFarCases d M epsilon φ pr.1 pr.2) fun _ =>
        largeRootSplitTree d M epsilon φ rest t

theorem largeRootSplitTree_subCases {V : Type} (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (φ : V → Definition94Variables d M) :
    ∀ (pairs : List (M.Edge × M.Edge)) (t : OperationTree M V),
      (largeRootSplitTree d M epsilon φ pairs t).subCases = 2 ^ pairs.length * t.subCases
  | [], t => by simp [largeRootSplitTree]
  | pr :: rest, t => by
      simp only [largeRootSplitTree, OperationTree.subCases,
        largeRootSplitTree_subCases d M epsilon φ rest t, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, List.length_cons, pow_succ]
      ring

/-- A cutting sequence has no splitting, so it is certified. -/
theorem largeRoot_ofCuts_splitCertified (M : RawIncidence) (V : Type) [MeasurableSpace V] :
    ∀ (cuts : List (Finset M.Atom)) (k : ℕ),
      OperationTree.P818.SplitCertified (OperationTree.ofCuts M V cuts k)
  | [], _ => trivial
  | _ :: rest, k => largeRoot_ofCuts_splitCertified M V rest (k + 1)

/-- With a measurable chart, the nested splittings are certified: every
splitting partitions the variable space into measurable cells. -/
theorem largeRootSplitTree_splitCertified {V : Type} [MeasurableSpace V] (d : ℕ)
    (M : RawIncidence) (epsilon : ℝ) {φ : V → Definition94Variables d M}
    (hφ : Measurable φ) :
    ∀ (pairs : List (M.Edge × M.Edge)) (t : OperationTree M V),
      OperationTree.P818.SplitCertified t →
        OperationTree.P818.SplitCertified (largeRootSplitTree d M epsilon φ pairs t)
  | [], _, ht => ht
  | pr :: rest, t, ht =>
      ⟨largeRootNearFarCases_wellFormed d M epsilon φ pr.1 pr.2,
        measurableSet_largeRootNearFarCases d M epsilon hφ pr.1 pr.2,
        fun _ => largeRootSplitTree_splitCertified d M epsilon hφ rest t ht⟩

/-- **The branches of the nested splittings.** A branch chooses one printed
sub-case per pair and then follows the forced cutting branch, on the
restricted support; legality is that of the cutting branch. -/
theorem largeRootSplitTree_branch {V : Type} (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (φ : V → Definition94Variables d M) :
    ∀ (pairs : List (M.Edge × M.Edge)) (cuts : List (Finset M.Atom))
      (b : OperationTree.Branch (largeRootSplitTree d M epsilon φ pairs
        (OperationTree.ofCuts M V cuts 0)))
      (mol : M.CutMolecule) (R : Set V),
      ∃ R' : Set V, R' ⊆ R ∧
        (∀ pr ∈ pairs, ∃ j : Fin 2, R' ⊆ largeRootNearFarCases d M epsilon φ pr.1 pr.2 j) ∧
        b.run ⟨mol, R⟩ = (OperationTree.branchOfCuts M V cuts 0).run ⟨mol, R'⟩ ∧
        (b.Legal ⟨mol, R⟩ ↔ (OperationTree.branchOfCuts M V cuts 0).Legal ⟨mol, R'⟩)
  | [], cuts, b, mol, R => by
      have hb := OperationTree.Branch.eq_branchOfCuts M V cuts 0 b
      subst hb
      exact ⟨R, le_rfl, by simp, rfl, Iff.rfl⟩
  | pr :: rest, cuts, b, mol, R => by
      change OperationTree.Branch (OperationTree.split 2 _ _) at b
      cases b with
      | split j b' =>
          obtain ⟨R', hR', hcases, hrun, hlegal⟩ := largeRootSplitTree_branch d M epsilon φ rest
            cuts b' mol (R ∩ largeRootNearFarCases d M epsilon φ pr.1 pr.2 j)
          refine ⟨R', hR'.trans Set.inter_subset_left, ?_, hrun, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨j, hR'.trans Set.inter_subset_right⟩
            · exact hcases q hq
          · show (OperationTree.SplitWellFormed _ ∧ b'.Legal ⟨mol, R ∩ _⟩) ↔ _
            rw [hlegal]
            exact ⟨fun h => h.2,
              fun h => ⟨largeRootNearFarCases_wellFormed d M epsilon φ pr.1 pr.2, h⟩⟩

/-- **Every branch cell lies in one printed sub-case per pair.** -/
theorem largeRootSplitTree_cells {V : Type} (d : ℕ) (M : RawIncidence) (epsilon : ℝ)
    (φ : V → Definition94Variables d M) :
    ∀ (pairs : List (M.Edge × M.Edge)) (t : OperationTree M V)
      (b : OperationTree.Branch (largeRootSplitTree d M epsilon φ pairs t)),
      ∀ pr ∈ pairs, ∃ j : Fin 2,
        OperationTree.P818.Branch.cells b ⊆ largeRootNearFarCases d M epsilon φ pr.1 pr.2 j
  | [], _, _ => by
      intro pr hpr
      simp at hpr
  | pr :: rest, t, b => by
      change OperationTree.Branch (OperationTree.split 2 _ _) at b
      cases b with
      | split j b' =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨j, Set.inter_subset_left⟩
          · obtain ⟨j', hj'⟩ := largeRootSplitTree_cells d M epsilon φ rest t b' q hq
            exact ⟨j', Set.inter_subset_right.trans hj'⟩

/-- The branches of the nested splittings followed by a cutting sequence are
counted by `2^{#pairs}`. -/
theorem card_branch_largeRootSplitTree_ofCuts {V : Type} (d : ℕ) (M : RawIncidence)
    (epsilon : ℝ) (φ : V → Definition94Variables d M) (pairs : List (M.Edge × M.Edge))
    (cuts : List (Finset M.Atom)) :
    Fintype.card (OperationTree.Branch
      (largeRootSplitTree d M epsilon φ pairs (OperationTree.ofCuts M V cuts 0))) =
        2 ^ pairs.length := by
  rw [OperationTree.P818.card_branch, largeRootSplitTree_subCases,
    OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence M V cuts 0), mul_one]

end Boltzmann.Molecule.RawIncidence
