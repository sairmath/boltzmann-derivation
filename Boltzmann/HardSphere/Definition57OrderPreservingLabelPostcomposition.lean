module

public import Boltzmann.HardSphere.PenroseMolecules

/-!
# Footnote-8 certificates from ambient label permutations

Definition 5.7(2c) on locked page 41 transports the Penrose operator along a
relabeling of the non-root particles that preserves the order of particle
labels within each component, which footnote 8 states as: if two particles
lie in the same component and one carries the larger label before
relabeling, the same holds after.  The repository records that hypothesis as
`Definition57OrderPreservingNonrootRelabeling`.

Every use of Definition 5.7(2c) in Section 5.3 relabels by postcomposing the
molecule's labels with a permutation of the ambient labels, keeping the
carrier fixed.  This file gives that action and the resulting certificate.

The certificate is produced from two conditions on the ambient permutation:
it fixes every root label, and it is increasing on the labels that the
molecule actually carries.  The second condition is deliberately stated
without reference to components: it is stronger than footnote 8 asks, and it
is what a normalization built from an increasing enumeration satisfies.  A
component-restricted hypothesis would also suffice and is offered as the
second constructor.

Nothing here asserts equation (5.15) itself.  That statement remains the
`Definition57Equation515AtRealizationBoundary` of a Penrose realization; this
file only builds the relabeling that such a boundary quantifies over.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-! ## Postcomposing molecule labels with an ambient permutation -/

/-- Relabel a molecule by postcomposing its particle labels with a
permutation of the ambient labels.  The carrier, its well-formedness, and
every line identity are untouched; only the label attached to each line
changes. -/
def LabeledMolecule.postcomposeLabels (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ) : LabeledMolecule where
  data := M.data
  wellFormed := M.wellFormed
  labels := ⟨M.labels.toEmbedding.trans sigma.toEmbedding⟩

@[simp]
theorem LabeledMolecule.postcomposeLabels_data (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ) :
    (M.postcomposeLabels sigma).data = M.data := rfl

@[simp]
theorem LabeledMolecule.postcomposeLabels_labels (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ) (line : M.data.incidence.Line) :
    (M.postcomposeLabels sigma).labels line = sigma (M.labels line) := rfl

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The footnote-8 certificate -/

/-- An ambient permutation that fixes every root label and is increasing on
the labels the molecule carries is a Definition-5.7(2c) order-preserving
non-root relabeling onto the postcomposed molecule.

The order hypothesis here ignores components, so it is stronger than
footnote 8 requires; `ofLabelPostcomposition_withinComponent` below asks only
for the component-restricted form. -/
def Definition57OrderPreservingNonrootRelabeling.ofLabelPostcomposition
    (M : LabeledMolecule) (sigma : Equiv.Perm ℕ)
    (root_fixed : ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line → sigma (M.labels line) = M.labels line)
    (order_preserving : ∀ first second : M.data.incidence.Line,
      M.labels second < M.labels first →
        sigma (M.labels second) < sigma (M.labels first)) :
    Definition57OrderPreservingNonrootRelabeling M
      (M.postcomposeLabels sigma) where
  dataIso := MoleculeDataIso.refl M.data
  rootLabel_map line hroot := by
    change sigma (M.labels
      ((RawIncidenceIso.refl M.data.incidence).lineEquiv line)) =
        M.labels line
    rw [RawIncidenceIso.refl_lineEquiv_apply]
    exact root_fixed line hroot
  order_within_component first second _ order := by
    change sigma (M.labels
        ((RawIncidenceIso.refl M.data.incidence).lineEquiv second)) <
      sigma (M.labels
        ((RawIncidenceIso.refl M.data.incidence).lineEquiv first))
    rw [RawIncidenceIso.refl_lineEquiv_apply,
      RawIncidenceIso.refl_lineEquiv_apply]
    exact order_preserving first second order

/-- The same certificate from the component-restricted order hypothesis,
which is exactly what footnote 8 states. -/
def Definition57OrderPreservingNonrootRelabeling.ofLabelPostcomposition_withinComponent
    (M : LabeledMolecule) (sigma : Equiv.Perm ℕ)
    (root_fixed : ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line → sigma (M.labels line) = M.labels line)
    (order_preserving : ∀ first second : M.data.incidence.Line,
      Definition57LinesInSameComponent M.data first second →
        M.labels second < M.labels first →
          sigma (M.labels second) < sigma (M.labels first)) :
    Definition57OrderPreservingNonrootRelabeling M
      (M.postcomposeLabels sigma) where
  dataIso := MoleculeDataIso.refl M.data
  rootLabel_map line hroot := by
    change sigma (M.labels
      ((RawIncidenceIso.refl M.data.incidence).lineEquiv line)) =
        M.labels line
    rw [RawIncidenceIso.refl_lineEquiv_apply]
    exact root_fixed line hroot
  order_within_component first second component order := by
    change sigma (M.labels
        ((RawIncidenceIso.refl M.data.incidence).lineEquiv second)) <
      sigma (M.labels
        ((RawIncidenceIso.refl M.data.incidence).lineEquiv first))
    rw [RawIncidenceIso.refl_lineEquiv_apply,
      RawIncidenceIso.refl_lineEquiv_apply]
    exact order_preserving first second component order

end

end Boltzmann.HardSphere
