module

public import Boltzmann.Molecule.Definition320
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fintype.Perm

/-!
# Finite non-root label permutations

Definition 3.3 forgets the labels assigned to non-root particle lines while
retaining the complete molecule structure and every root-line label.  This
file isolates the finite symmetry which performs exactly those relabelings on
one fixed representative.

The symmetry group consists of permutations of the molecule's internal
particle-line carrier which fix each intrinsic root line pointwise.  It is
canonically equivalent to the full permutation group of the non-root-line
subtype, and hence has cardinality `nonrootLineNumber !`.  Applying such a
permutation only changes the labeling field of a `LabeledMolecule`; the
underlying molecule data and its well-formedness certificate remain
definitionally unchanged.

This finite symmetry is only a representative-level foundation.  In
particular, no statement below identifies its cardinality with the fiber of a
Definition-3.3 quotient or proves the averaging assertion in Remark 5.13:
automorphisms of the underlying molecule can identify representatives in a
quotient fiber.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-! ## The pointwise root stabilizer -/

/-- The subgroup of particle-line permutations which fixes every intrinsic
root line pointwise.  Its elements may permute non-root lines arbitrarily. -/
def nonrootLinePermutationSubgroup (M : LabeledMolecule) :
    Subgroup (Equiv.Perm M.data.incidence.Line) where
  carrier := {permutation | ∀ line,
    M.data.layers.IsRootLine line → permutation line = line}
  one_mem' := by
    intro line _
    rfl
  mul_mem' := by
    intro first second hfirst hsecond line hroot
    simp only [Equiv.Perm.coe_mul, Function.comp_apply,
      hsecond line hroot, hfirst line hroot]
  inv_mem' := by
    intro permutation hpermutation line hroot
    have hfixed := hpermutation line hroot
    exact permutation.injective (by simpa using hfixed.symm)

/-- The finite group of non-root particle-line permutations of `M`. -/
abbrev NonrootLinePermutation (M : LabeledMolecule) :=
  nonrootLinePermutationSubgroup M

noncomputable instance instFintypeNonrootLinePermutation
    (M : LabeledMolecule) : Fintype (NonrootLinePermutation M) :=
  Fintype.ofFinite _

namespace NonrootLinePermutation

/-- A permitted line permutation preserves the intrinsic non-root predicate
in both directions. -/
theorem nonroot_iff (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M)
    (line : M.data.incidence.Line) :
    (¬ M.data.layers.IsRootLine (permutation.val line)) ↔
      ¬ M.data.layers.IsRootLine line := by
  constructor
  · intro htarget hsource
    exact htarget (by simpa [permutation.2 line hsource] using hsource)
  · intro hsource htarget
    have htargetFixed := permutation.2 (permutation.val line) htarget
    have hline : permutation.val line = line :=
      permutation.val.injective htargetFixed
    exact hsource (hline ▸ htarget)

/-- Restrict a root-fixing line permutation to the non-root-line subtype. -/
def restrict (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M) :
    Equiv.Perm (NonrootLine M.data.layers) :=
  permutation.val.subtypePerm (nonroot_iff M permutation)

@[simp] theorem restrict_apply_val (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M)
    (line : NonrootLine M.data.layers) :
    (restrict M permutation line).1 = permutation.val line.1 :=
  rfl

/-- Extend a permutation of the non-root-line subtype by the identity on all
root lines. -/
def extend (M : LabeledMolecule)
    (permutation : Equiv.Perm (NonrootLine M.data.layers)) :
    NonrootLinePermutation M := by
  refine ⟨Equiv.Perm.ofSubtype permutation, ?_⟩
  intro line hroot
  exact Equiv.Perm.ofSubtype_apply_of_not_mem permutation
    (fun hnonroot ↦ hnonroot hroot)

@[simp] theorem extend_apply_nonroot_val (M : LabeledMolecule)
    (permutation : Equiv.Perm (NonrootLine M.data.layers))
    (line : NonrootLine M.data.layers) :
    (extend M permutation).val line.1 = (permutation line).1 :=
  Equiv.Perm.ofSubtype_apply_coe permutation line

@[simp] theorem extend_apply_root (M : LabeledMolecule)
    (permutation : Equiv.Perm (NonrootLine M.data.layers))
    (line : M.data.incidence.Line)
    (hroot : M.data.layers.IsRootLine line) :
    (extend M permutation).val line = line :=
  (extend M permutation).2 line hroot

/-- The root stabilizer is canonically equivalent to the full permutation
group of the non-root-line subtype. -/
def equivPermNonrootLine (M : LabeledMolecule) :
    NonrootLinePermutation M ≃ Equiv.Perm (NonrootLine M.data.layers) where
  toFun := restrict M
  invFun := extend M
  left_inv permutation := by
    apply Subtype.ext
    exact Equiv.Perm.ofSubtype_subtypePerm
      (nonroot_iff M permutation)
      (fun line hnotFixed hroot ↦
        hnotFixed (permutation.2 line hroot))
  right_inv permutation :=
    Equiv.Perm.subtypePerm_ofSubtype permutation

/-- The exact size of the finite non-root relabeling symmetry is the
factorial of the number of non-root particle lines. -/
@[simp] theorem card (M : LabeledMolecule) :
    Fintype.card (NonrootLinePermutation M) =
      M.data.layers.nonrootLineNumber.factorial := by
  classical
  calc
    Fintype.card (NonrootLinePermutation M) =
        Fintype.card (Equiv.Perm (NonrootLine M.data.layers)) :=
      Fintype.card_congr (equivPermNonrootLine M)
    _ = (Fintype.card (NonrootLine M.data.layers)).factorial :=
      Fintype.card_perm
    _ = M.data.layers.nonrootLineNumber.factorial := by
      rw [fintypeCard_nonrootLine]

end NonrootLinePermutation

/-! ## Relabeling a fixed molecule representative -/

namespace LabeledMolecule

/-- Relabel the particle lines of `M` by a permitted non-root permutation.
The label formerly assigned to `permutation line` is assigned to `line`. -/
def relabelByNonrootPermutation (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M) : LabeledMolecule where
  data := M.data
  wellFormed := M.wellFormed
  labels := {
    toEmbedding := permutation.val.toEmbedding.trans M.labels.toEmbedding
  }

@[simp] theorem relabelByNonrootPermutation_data (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M) :
    (M.relabelByNonrootPermutation permutation).data = M.data :=
  rfl

@[simp] theorem relabelByNonrootPermutation_label (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M)
    (line : M.data.incidence.Line) :
    (M.relabelByNonrootPermutation permutation).labels line =
      M.labels (permutation.val line) :=
  rfl

/-- A permitted non-root carrier permutation leaves every root-line label
pointwise unchanged. -/
theorem relabelByNonrootPermutation_rootLabel (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M)
    (line : M.data.incidence.Line)
    (hroot : M.data.layers.IsRootLine line) :
    (M.relabelByNonrootPermutation permutation).labels line = M.labels line := by
  change M.labels (permutation.val line) = M.labels line
  rw [permutation.2 line hroot]

/-- The identity data isomorphism together with root-label invariance gives
the Definition-3.3 equivalence from `M` to its non-root relabeling. -/
def relabelByNonrootPermutationIso (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M) :
    LabeledMoleculeIso M (M.relabelByNonrootPermutation permutation) where
  dataIso := MoleculeDataIso.refl M.data
  rootLabel_map line hroot := by
    change M.labels (permutation.val
      ((RawIncidenceIso.refl M.data.incidence).lineEquiv line)) =
        M.labels line
    rw [RawIncidenceIso.refl_lineEquiv_apply]
    exact M.relabelByNonrootPermutation_rootLabel permutation line hroot

/-- Every finite non-root carrier relabeling stays in the same
Definition-3.3 equivalence class. -/
theorem relabelByNonrootPermutation_equivalent (M : LabeledMolecule)
    (permutation : NonrootLinePermutation M) :
    LabeledMoleculeEquivalent M
      (M.relabelByNonrootPermutation permutation) :=
  ⟨M.relabelByNonrootPermutationIso permutation⟩

end LabeledMolecule

end

end Boltzmann.Molecule
