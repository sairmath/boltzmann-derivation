module

public import Boltzmann.Molecule.Cutting.ToyPathCoreExactF
public import Boltzmann.Molecule.Cutting.ToyPathIsolatedExactF
public import Boltzmann.Molecule.Cutting.ToyPathDisjointRoots
public import Boltzmann.HardSphere.Definition57DisjointUnionODeletion

/-!
# The two original local pieces for the path construction

The lower piece is the native labeled union of the existing path and the
existing isolated free piece. The upper piece appends the two existing
rooted empty lines in order. Every original label and raw incidence map is
retained by the native disjoint-union injections.

Both pieces have the same literal label interval. Their common two extra
labels are roots, but upstairs they belong to actual empty lines, with no
added atom or port. Positivity and exact F-membership are proved separately
from these ordinary finite constructors.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathLocal

open Boltzmann.HardSphere

noncomputable section

private theorem isolated_labelSet (k offset : ℕ) :
    (ToyPathIsolated.singleLayerMolecule k offset).labels.labelSet =
      {offset + 1, offset + 2} := ToyPathIsolated.singleLayerLabels_labelSet offset

private theorem isolated_rootLabelSet (k offset : ℕ) :
    (ToyPathIsolated.singleLayerMolecule k offset).labels.rootLabelSet
      (ToyPathIsolated.singleLayerMolecule k offset).data.layers =
        {offset + 1, offset + 2} := ToyPathIsolated.singleLayerLabels_rootLabelSet k offset

private theorem empty_labelSet (k label : ℕ) :
    (equation588RootedEmptyLineMolecule k label).labels.labelSet = {label} := by
  ext current
  rw [LineLabeling.mem_labelSet, Finset.mem_singleton]
  constructor
  · rintro ⟨line, hline⟩
    exact hline.symm
  · intro hcurrent
    exact ⟨equation588RootedEmptyLine, hcurrent.symm⟩

private theorem lower_disjoint (m k : ℕ) (R : Finset ℕ) :
    Disjoint (ToyPathCore.reroot m k R).labels.labelSet
      (ToyPathIsolated.singleLayerMolecule k (2 * m + 2)).labels.labelSet := by
  rw [ToyPathCore.reroot_labelSet, isolated_labelSet]
  apply Finset.disjoint_left.mpr
  intro label hcore hisolated
  have hbound := Finset.mem_Icc.mp hcore
  simp only [Finset.mem_insert, Finset.mem_singleton] at hisolated
  omega

/-- The native lower union, with the original core before the isolated atom. -/
abbrev lower (m k : ℕ) (R : Finset ℕ) : LabeledMolecule :=
  LabeledMolecule.disjointUnion (ToyPathCore.reroot m k R)
    (ToyPathIsolated.singleLayerMolecule k (2 * m + 2)) (by rfl)
    (lower_disjoint m k R)

private theorem upperFirst_disjoint (m k : ℕ) (R : Finset ℕ) :
    Disjoint (ToyPathCore.reroot m k R).labels.labelSet
      (equation588RootedEmptyLineMolecule k (2 * m + 3)).labels.labelSet := by
  rw [ToyPathCore.reroot_labelSet, empty_labelSet]
  apply Finset.disjoint_left.mpr
  intro label hcore hempty
  have hbound := Finset.mem_Icc.mp hcore
  have heq := Finset.mem_singleton.mp hempty
  omega

/-- The actual intermediate upper union, needed to name its native injections. -/
abbrev upperFirst (m k : ℕ) (R : Finset ℕ) : LabeledMolecule :=
  LabeledMolecule.disjointUnion (ToyPathCore.reroot m k R)
    (equation588RootedEmptyLineMolecule k (2 * m + 3)) (by rfl)
    (upperFirst_disjoint m k R)

private theorem upper_disjoint (m k : ℕ) (R : Finset ℕ) :
    Disjoint (upperFirst m k R).labels.labelSet
      (equation588RootedEmptyLineMolecule k (2 * m + 4)).labels.labelSet := by
  rw [LabeledMolecule.disjointUnion_labelSet, ToyPathCore.reroot_labelSet,
    empty_labelSet, empty_labelSet]
  apply Finset.disjoint_left.mpr
  intro label hleft hright
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hleft hright
  omega

/-- Fixed order upstairs: core, first rooted empty line, second rooted empty line. -/
abbrev upper (m k : ℕ) (R : Finset ℕ) : LabeledMolecule :=
  LabeledMolecule.disjointUnion (upperFirst m k R)
    (equation588RootedEmptyLineMolecule k (2 * m + 4)) (by rfl)
    (upper_disjoint m k R)

theorem lower_bounds (m k : ℕ) (R : Finset ℕ) :
    (lower m k R).data.layers.bounds = definition514Equation561SingleLayerBounds k := rfl

theorem upper_bounds (m k : ℕ) (R : Finset ℕ) :
    (upper m k R).data.layers.bounds = definition514Equation561SingleLayerBounds k := rfl

theorem lower_singleLayer (m k : ℕ) (R : Finset ℕ) :
    Definition57IsSingleLayerAt k (lower m k R) := ⟨rfl, rfl⟩

theorem upper_singleLayer (m k : ℕ) (R : Finset ℕ) :
    Definition57IsSingleLayerAt k (upper m k R) := ⟨rfl, rfl⟩

theorem lower_labelSet (m k : ℕ) (R : Finset ℕ) :
    (lower m k R).labels.labelSet = Finset.Icc 1 (2 * m + 4) := by
  rw [LabeledMolecule.disjointUnion_labelSet, ToyPathCore.reroot_labelSet,
    isolated_labelSet]
  ext label
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem upper_labelSet (m k : ℕ) (R : Finset ℕ) :
    (upper m k R).labels.labelSet = Finset.Icc 1 (2 * m + 4) := by
  rw [LabeledMolecule.disjointUnion_labelSet, LabeledMolecule.disjointUnion_labelSet,
    ToyPathCore.reroot_labelSet, empty_labelSet, empty_labelSet]
  ext label
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
  omega

/-- Actual labels of the retained original core lines downstairs. -/
theorem lower_label_core (m k : ℕ) (R : Finset ℕ)
    (line : (ToyPathCore.reroot m k R).data.incidence.Line) :
    (lower m k R).labels
      (RawIncidence.inlLine (ToyPathCore.reroot m k R).data.incidence
        (ToyPathIsolated.singleLayerMolecule k (2 * m + 2)).data.incidence line) =
        line.val.val + 1 :=
  LabeledMolecule.disjointUnion_label_inl (ToyPathCore.reroot m k R)
    (ToyPathIsolated.singleLayerMolecule k (2 * m + 2)) (by rfl)
    (lower_disjoint m k R) line

/-- The original isolated-piece line map retains its previously assigned label. -/
theorem lower_label_isolated (m k : ℕ) (R : Finset ℕ)
    (line : (ToyPathIsolated.singleLayerMolecule k (2 * m + 2)).data.incidence.Line) :
    (lower m k R).labels
      (RawIncidence.inrLine (ToyPathCore.reroot m k R).data.incidence
        (ToyPathIsolated.singleLayerMolecule k (2 * m + 2)).data.incidence line) =
        ToyPathIsolated.singleLayerLabels (2 * m + 2) line :=
  LabeledMolecule.disjointUnion_label_inr (ToyPathCore.reroot m k R)
    (ToyPathIsolated.singleLayerMolecule k (2 * m + 2)) (by rfl)
    (lower_disjoint m k R) line

/-- Upstairs the core line uses the two original left injections. -/
theorem upper_label_core (m k : ℕ) (R : Finset ℕ)
    (line : (ToyPathCore.reroot m k R).data.incidence.Line) :
    (upper m k R).labels
      (RawIncidence.inlLine (upperFirst m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence
        (RawIncidence.inlLine (ToyPathCore.reroot m k R).data.incidence
          (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence line)) =
          line.val.val + 1 :=
  (LabeledMolecule.disjointUnion_label_inl (upperFirst m k R)
    (equation588RootedEmptyLineMolecule k (2 * m + 4)) (by rfl)
    (upper_disjoint m k R) _).trans
      (LabeledMolecule.disjointUnion_label_inl (ToyPathCore.reroot m k R)
        (equation588RootedEmptyLineMolecule k (2 * m + 3)) (by rfl)
        (upperFirst_disjoint m k R) line)

theorem upper_label_first_empty (m k : ℕ) (R : Finset ℕ)
    (line : (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence.Line) :
    (upper m k R).labels
      (RawIncidence.inlLine (upperFirst m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence
        (RawIncidence.inrLine (ToyPathCore.reroot m k R).data.incidence
          (equation588RootedEmptyLineMolecule k (2 * m + 3)).data.incidence line)) =
          2 * m + 3 :=
  (LabeledMolecule.disjointUnion_label_inl (upperFirst m k R)
    (equation588RootedEmptyLineMolecule k (2 * m + 4)) (by rfl)
    (upper_disjoint m k R) _).trans
      (LabeledMolecule.disjointUnion_label_inr (ToyPathCore.reroot m k R)
        (equation588RootedEmptyLineMolecule k (2 * m + 3)) (by rfl)
        (upperFirst_disjoint m k R) line)

theorem upper_label_second_empty (m k : ℕ) (R : Finset ℕ)
    (line : (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence.Line) :
    (upper m k R).labels
      (RawIncidence.inrLine (upperFirst m k R).data.incidence
        (equation588RootedEmptyLineMolecule k (2 * m + 4)).data.incidence line) =
        2 * m + 4 :=
  LabeledMolecule.disjointUnion_label_inr (upperFirst m k R)
    (equation588RootedEmptyLineMolecule k (2 * m + 4)) (by rfl)
    (upper_disjoint m k R) line

theorem lower_rootLabelSet (m k : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) :
    (lower m k R).labels.rootLabelSet (lower m k R).data.layers =
      R ∪ {2 * m + 3, 2 * m + 4} := by
  rw [definition514LabeledDisjointUnion_rootLabelSet,
    ToyPathCore.reroot_rootLabelSet m k R hR, isolated_rootLabelSet]

theorem upper_rootLabelSet (m k : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.Icc 1 (2 * m + 2)) :
    (upper m k R).labels.rootLabelSet (upper m k R).data.layers =
      R ∪ {2 * m + 3, 2 * m + 4} := by
  rw [definition514LabeledDisjointUnion_rootLabelSet,
    definition514LabeledDisjointUnion_rootLabelSet,
    ToyPathCore.reroot_rootLabelSet m k R hR,
    equation588RootedEmptyLineMolecule_rootLabelSet,
    equation588RootedEmptyLineMolecule_rootLabelSet]
  ext label
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Choosing every original core label as a root makes every lower line a root. -/
theorem lower_all_roots (m k : ℕ)
    (line : (lower m k (Finset.Icc 1 (2 * m + 2))).data.incidence.Line) :
    (lower m k (Finset.Icc 1 (2 * m + 2))).data.layers.IsRootLine line := by
  let M := lower m k (Finset.Icc 1 (2 * m + 2))
  have hset : M.labels.rootLabelSet M.data.layers = M.labels.labelSet := by
    rw [lower_rootLabelSet m k _ Finset.Subset.rfl, lower_labelSet]
    ext label
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hlabel : M.labels line ∈ M.labels.rootLabelSet M.data.layers := by
    rw [hset]
    exact (M.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  obtain ⟨source, hroot, heq⟩ := (M.labels.mem_rootLabelSet _ _).mp hlabel
  exact M.labels.injective heq ▸ hroot

private theorem union_full (left right : RawIncidence)
    (hleft : left.IsFull) (hright : right.IsFull) :
    (RawIncidence.disjointUnion left right).IsFull := by
  apply (RawIncidence.disjointUnion left right).isFull_iff_no_fixedEnd.mpr
  apply RawIncidence.disjointUnion_edge_cases left right
  · intro edge
    rw [RawIncidence.disjointUnion_edgeForm_inl]
    exact left.isFull_iff_no_fixedEnd.mp hleft edge
  · intro edge
    rw [RawIncidence.disjointUnion_edgeForm_inr]
    exact right.isFull_iff_no_fixedEnd.mp hright edge

private theorem empty_full : RawIncidence.emptyLineIncidence.IsFull := by
  apply RawIncidence.emptyLineIncidence.isFull_iff_no_fixedEnd.mpr
  intro edge
  rw [RawIncidence.emptyLineIncidence_edgeForm]
  simp

theorem lower_full (m k : ℕ) (R : Finset ℕ) : (lower m k R).data.incidence.IsFull :=
  union_full _ _ (ToyPathCore.full m) ToyPathIsolated.isFull

theorem upper_full (m k : ℕ) (R : Finset ℕ) : (upper m k R).data.incidence.IsFull :=
  union_full _ _ (union_full _ _ (ToyPathCore.full m) empty_full) empty_full

theorem lower_C (m k : ℕ) (R : Finset ℕ) : (lower m k R).data.incidence.IsCMolecule :=
  MoleculeData.disjointUnionData_isCMolecule _ _ _
    (ToyPathCore.cmolecule m) ToyPathIsolated.isCMolecule

theorem upper_C (m k : ℕ) (R : Finset ℕ) : (upper m k R).data.incidence.IsCMolecule :=
  MoleculeData.disjointUnionData_isCMolecule _ _ _
    (MoleculeData.disjointUnionData_isCMolecule _ _ _ (ToyPathCore.cmolecule m)
      (equation588RootedEmptyLineMolecule_isCMolecule k (2 * m + 3)))
    (equation588RootedEmptyLineMolecule_isCMolecule k (2 * m + 4))

theorem lower_counts (m k : ℕ) (R : Finset ℕ) :
    (lower m k R).data.incidence.atomCount = 2 * m + 2 ∧
    (lower m k R).data.incidence.portCount = 8 * m + 8 ∧
    (lower m k R).data.incidence.edgeCount = 6 * m + 8 ∧
    (lower m k R).data.incidence.lineCount = 2 * m + 4 ∧
    (lower m k R).data.incidence.linkCount = 0 := by
  change (2 * m + 1) + ToyPathIsolated.piece.atomCount = _ ∧
    4 * (2 * m + 1) + ToyPathIsolated.piece.portCount = _ ∧
    (6 * m + 4) + ToyPathIsolated.piece.edgeCount = _ ∧
    (2 * m + 2) + ToyPathIsolated.piece.lineCount = _ ∧ _ = 0
  rw [ToyPathIsolated.carrier_counts.1, ToyPathIsolated.carrier_counts.2.1,
    ToyPathIsolated.carrier_counts.2.2.1, ToyPathIsolated.carrier_counts.2.2.2.1]
  constructor
  · omega
  constructor
  · omega
  exact ⟨by omega, by omega, rfl⟩

theorem upper_counts (m k : ℕ) (R : Finset ℕ) :
    (upper m k R).data.incidence.atomCount = 2 * m + 1 ∧
    (upper m k R).data.incidence.portCount = 8 * m + 4 ∧
    (upper m k R).data.incidence.edgeCount = 6 * m + 6 ∧
    (upper m k R).data.incidence.lineCount = 2 * m + 4 ∧
    (upper m k R).data.incidence.linkCount = 0 := by
  change (2 * m + 1) + 0 + 0 = _ ∧ 4 * (2 * m + 1) + 0 + 0 = _ ∧
    (6 * m + 4) + 1 + 1 = _ ∧ (2 * m + 2) + 1 + 1 = _ ∧ 0 + 0 + 0 = 0
  omega

theorem lower_zero_links (m k : ℕ) (R : Finset ℕ) :
    (lower m k R).data.incidence.linkCount = 0 := rfl

theorem upper_zero_links (m k : ℕ) (R : Finset ℕ) :
    (upper m k R).data.incidence.linkCount = 0 := rfl

theorem lower_initialLinkLabelSet_empty (m k : ℕ) (R : Finset ℕ) :
    initialLinkLabelSet (lower m k R) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label hlabel
  obtain ⟨line, ⟨link, _⟩, _⟩ := (mem_initialLinkLabelSet (lower m k R) label).mp hlabel
  exact Fin.elim0 link.val

theorem upper_initialLinkLabelSet_empty (m k : ℕ) (R : Finset ℕ) :
    initialLinkLabelSet (upper m k R) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label hlabel
  obtain ⟨line, ⟨link, _⟩, _⟩ := (mem_initialLinkLabelSet (upper m k R) label).mp hlabel
  exact Fin.elim0 link.val

end

end Boltzmann.Molecule.ToyPathLocal
