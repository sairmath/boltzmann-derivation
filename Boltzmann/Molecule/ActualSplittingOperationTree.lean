module

public import Boltzmann.Molecule.Cutting.OperationSequence
public import Boltzmann.Molecule.Cutting.Splitting
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# branches of an operation tree as a splitting of the variable space

For an operation tree `t` (Definitions 8.9 and 8.10, `OperationSequence.lean`),
every branch `b` accumulates the sub-case supports chosen along it into a set
`cells b ⊆ V`, and the restriction reached by running `b` is the initial
restriction intersected with `cells b`.  The branches are counted by
`t.subCases` (an explicit equivalence with `Fin t.subCases`), and when every
splitting of `t` is well formed the cells of the branches partition `V`, so the
leaves of `t` form a `Splitting V` in the sense of Definition 8.9, with a
measurable classifying map whenever the sub-case supports are measurable.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OperationTree.P818

open Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence} {V : Type}

/-! ## 1. The cell of a branch -/

/-- The set of variables selected along a branch: the intersection of the
sub-case supports chosen at its splittings. -/
def Branch.cells : {t : OperationTree M V} → Branch t → Set V
  | _, Branch.leaf => Set.univ
  | OperationTree.cut _ _ _, Branch.cut b => Branch.cells b
  | OperationTree.split _ cs _, Branch.split j b => cs j ∩ Branch.cells b

/-- Running a branch restricts the support by exactly the cell of the branch. -/
theorem Branch.run_restriction {t : OperationTree M V} (b : Branch t) (s : State M V) :
    (Branch.run b s).restriction = s.restriction ∩ Branch.cells b := by
  induction b generalizing s with
  | leaf => simp [Branch.run, Branch.cells]
  | cut b ih => simp [Branch.run, Branch.cells, ih]
  | split j b ih => simp [Branch.run, Branch.cells, ih, Set.inter_assoc]

/-! ## 2. The cuts of a branch -/

/-- The cuts performed along a branch, in order. -/
def Branch.cutList : {t : OperationTree M V} → Branch t → List (ℕ × Finset M.Atom)
  | _, Branch.leaf => []
  | OperationTree.cut i A _, Branch.cut b => (i, A) :: Branch.cutList b
  | OperationTree.split _ _ _, Branch.split _ b => Branch.cutList b

/-- Running a branch performs its cuts on the molecule, in order. -/
theorem Branch.run_molecule {t : OperationTree M V} (b : Branch t) (s : State M V) :
    (Branch.run b s).molecule =
      (Branch.cutList b).foldl
        (fun (mol : M.CutMolecule) (ia : ℕ × Finset M.Atom) => CutMolecule.cutAt mol ia.1 ia.2)
        s.molecule := by
  induction b generalizing s with
  | leaf => simp [Branch.run, Branch.cutList]
  | cut b ih => simp [Branch.run, Branch.cutList, ih]
  | split j b ih => simp [Branch.run, Branch.cutList, ih]

/-! ## 3. Counting the branches -/

/-- The unique branch of a leaf. -/
def Branch.leafEquiv : Branch (OperationTree.leaf : OperationTree M V) ≃ Unit where
  toFun _ := ()
  invFun _ := Branch.leaf
  left_inv b := by cases b; rfl
  right_inv _ := rfl

/-- The branches of a cut are the branches of its continuation. -/
def Branch.cutEquiv {i : ℕ} {A : Finset M.Atom} {next : OperationTree M V} :
    Branch (OperationTree.cut i A next) ≃ Branch next where
  toFun b := match b with | Branch.cut b => b
  invFun b := Branch.cut b
  left_inv b := by cases b; rfl
  right_inv _ := rfl

/-- The branches of a splitting are the pairs of a sub-case and a branch of
its subtree. -/
def Branch.splitEquiv {n : ℕ} {cs : Fin n → Set V} {next : Fin n → OperationTree M V} :
    Branch (OperationTree.split n cs next) ≃ Σ j : Fin n, Branch (next j) where
  toFun b := match b with | Branch.split j b => ⟨j, b⟩
  invFun p := Branch.split p.1 p.2
  left_inv b := by cases b; rfl
  right_inv _ := rfl

/-- The branches of a tree are counted by its number of sub-cases. -/
def branchEquivFin : (t : OperationTree M V) → Branch t ≃ Fin (subCases t)
  | OperationTree.leaf => Branch.leafEquiv.trans finOneEquiv.symm
  | OperationTree.cut _ _ next => Branch.cutEquiv.trans (branchEquivFin next)
  | OperationTree.split _ _ next =>
      Branch.splitEquiv.trans
        ((Equiv.sigmaCongrRight fun j => branchEquivFin (next j)).trans finSigmaFinEquiv)

instance instFintypeBranch (t : OperationTree M V) : Fintype (Branch t) :=
  Fintype.ofEquiv (Fin (subCases t)) (branchEquivFin t).symm

theorem card_branch (t : OperationTree M V) : Fintype.card (Branch t) = subCases t := by
  rw [Fintype.card_congr (branchEquivFin t), Fintype.card_fin]

/-! ## 4. Certified splittings -/

/-- Every splitting of the tree decomposes `1` (Definition 8.9) into
measurable sub-case supports. -/
def SplitCertified [MeasurableSpace V] : OperationTree M V → Prop
  | OperationTree.leaf => True
  | OperationTree.cut _ _ next => SplitCertified next
  | OperationTree.split _ cs next =>
      SplitWellFormed cs ∧ (∀ j, MeasurableSet (cs j)) ∧ ∀ j, SplitCertified (next j)

/-! ## 5. The cells partition the variable space -/

/-- Every variable lies in the cell of exactly one branch. -/
theorem cells_existsUnique [MeasurableSpace V] :
    ∀ (t : OperationTree M V), SplitCertified t → ∀ v : V, ∃! b : Branch t, v ∈ Branch.cells b
  | OperationTree.leaf, _, v =>
      ⟨Branch.leaf, Set.mem_univ v, fun b _ => by cases b; rfl⟩
  | OperationTree.cut _ _ next, h, v => by
      obtain ⟨b, hb, huniq⟩ := cells_existsUnique next h v
      refine ⟨Branch.cut b, hb, ?_⟩
      intro b' hb'
      cases b' with
      | cut b'' => rw [huniq b'' hb']
  | OperationTree.split _ cs next, h, v => by
      obtain ⟨hwf, -, hnext⟩ := h
      obtain ⟨j, hj, hjuniq⟩ := hwf v
      obtain ⟨b, hb, huniq⟩ := cells_existsUnique (next j) (hnext j) v
      refine ⟨Branch.split j b, ⟨hj, hb⟩, ?_⟩
      intro b' hb'
      cases b' with
      | split j' b'' =>
        simp only [Branch.cells, Set.mem_inter_iff] at hb'
        obtain ⟨hj', hb''⟩ := hb'
        obtain rfl := hjuniq j' hj'
        rw [huniq b'' hb'']

/-- The cells of distinct branches are disjoint. -/
theorem cells_disjoint [MeasurableSpace V] {t : OperationTree M V} (h : SplitCertified t)
    {b b' : Branch t} (hne : b ≠ b') : Disjoint (Branch.cells b) (Branch.cells b') := by
  rw [Set.disjoint_left]
  intro v hv hv'
  exact hne ((cells_existsUnique t h v).unique hv hv')

/-- The cells of the branches cover the variable space. -/
theorem iUnion_cells [MeasurableSpace V] {t : OperationTree M V} (h : SplitCertified t) :
    (⋃ b : Branch t, Branch.cells b) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨b, hb, -⟩ := cells_existsUnique t h v
  exact Set.mem_iUnion.mpr ⟨b, hb⟩

/-! ## 6. The leaves as a splitting of Definition 8.9 -/

/-- The cell of a branch of a certified tree is measurable. -/
theorem Branch.measurableSet_cells [MeasurableSpace V] {t : OperationTree M V}
    (h : SplitCertified t) (b : Branch t) : MeasurableSet (Branch.cells b) := by
  induction b with
  | leaf => exact MeasurableSet.univ
  | cut b ih => exact ih h
  | split j b ih =>
      obtain ⟨-, hmeas, hnext⟩ := h
      exact (hmeas j).inter (ih (hnext j))

/-- The splitting of `V` whose sub-cases are the leaves of a certified tree:
a variable is sent to the branch whose cell contains it. -/
noncomputable def leafSplitting [MeasurableSpace V] (t : OperationTree M V)
    (h : SplitCertified t) : Splitting V where
  numCases := subCases t
  subCase v := branchEquivFin t (Classical.choose (cells_existsUnique t h v).exists)

/-- The `j`-th part of the leaf splitting is the cell of the `j`-th branch. -/
theorem leafSplitting_part_iff [MeasurableSpace V] (t : OperationTree M V)
    (h : SplitCertified t) (j : Fin (subCases t)) (v : V) :
    (leafSplitting t h).Part j v ↔ v ∈ Branch.cells ((branchEquivFin t).symm j) := by
  unfold Splitting.Part
  show branchEquivFin t (Classical.choose (cells_existsUnique t h v).exists) = j ↔ _
  rw [Equiv.apply_eq_iff_eq_symm_apply]
  constructor
  · intro heq
    rw [← heq]
    exact Classical.choose_spec (cells_existsUnique t h v).exists
  · intro hmem
    exact (cells_existsUnique t h v).unique
      (Classical.choose_spec (cells_existsUnique t h v).exists) hmem

/-- The classifying map of the leaf splitting is measurable. -/
theorem measurable_leafSplitting_subCase [MeasurableSpace V] (t : OperationTree M V)
    (h : SplitCertified t) : Measurable (leafSplitting t h).subCase := by
  refine measurable_to_countable' fun j => ?_
  have hfib : (leafSplitting t h).subCase ⁻¹' {j} =
      Branch.cells ((branchEquivFin t).symm j) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact leafSplitting_part_iff t h j v
  rw [hfib]
  exact Branch.measurableSet_cells h _

end Boltzmann.Molecule.RawIncidence.OperationTree.P818
