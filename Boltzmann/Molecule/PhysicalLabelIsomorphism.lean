module

public import Boltzmann.Molecule.Definition320

/-!
# Physical-label-preserving molecule isomorphisms

`LabeledMoleculeIso` implements the equivalence from Definition 3.3: it
preserves labels only on root particle lines.  That relation is deliberately
too coarse for constructions whose carriers depend on every physical
particle label, such as a decomposition into a chosen label set and its
complement.

This file defines the stricter carrier-renaming relation needed by those
constructions.  A `PhysicalLabeledMoleculeIso source target` consists of an
exact `MoleculeDataIso` and preservation of the label on every particle line.
The direction of the labeling law is fixed throughout this file:

`target label after mapping a source line = source label`.

Consequently, the finite-set and numerical transport theorems below are
stated in the corresponding `target = source` direction.  No quotient used
by an equation from Section 5 is introduced here; this is only the
foundational isomorphism and its setoids.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-- An exact molecule-data renaming which preserves the physical label of
every particle line, including non-root lines.

The displayed equality is oriented from the transported target line back to
the source label.  This is the same orientation as the root-only field of
`LabeledMoleculeIso`, but it is required without a root-line hypothesis. -/
@[ext] structure PhysicalLabeledMoleculeIso
    (source target : LabeledMolecule) where
  dataIso : MoleculeDataIso source.data target.data
  label_map : ∀ line,
    target.labels (dataIso.incidenceIso.lineEquiv line) = source.labels line

namespace PhysicalLabeledMoleculeIso

/-- Identity physical-label-preserving isomorphism. -/
def refl (M : LabeledMolecule) : PhysicalLabeledMoleculeIso M M where
  dataIso := MoleculeDataIso.refl M.data
  label_map _ := rfl

/-- Inverse physical-label-preserving isomorphism. -/
def symm {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    PhysicalLabeledMoleculeIso target source where
  dataIso := iso.dataIso.symm
  label_map targetLine := by
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
    have hmap := iso.label_map sourceLine
    change source.labels
        (iso.dataIso.incidenceIso.lineEquiv.symm targetLine) =
      target.labels targetLine
    simpa [sourceLine] using hmap.symm

/-- Composition of physical-label-preserving isomorphisms. -/
def trans {first second third : LabeledMolecule}
    (left : PhysicalLabeledMoleculeIso first second)
    (right : PhysicalLabeledMoleculeIso second third) :
    PhysicalLabeledMoleculeIso first third where
  dataIso := left.dataIso.trans right.dataIso
  label_map line :=
    (right.label_map (left.dataIso.incidenceIso.lineEquiv line)).trans
      (left.label_map line)

/-- Forget preservation of non-root labels and recover the root-only
Definition-3.3 isomorphism. -/
def toLabeledMoleculeIso {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    LabeledMoleculeIso source target where
  dataIso := iso.dataIso
  rootLabel_map line _ := iso.label_map line

/-- The target labeling is exactly the transport of the source labeling
along the stored molecule-data isomorphism.  The equality is again oriented
with the target labeling on the left. -/
theorem target_labels_eq_transportLabeling
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    target.labels = iso.dataIso.transportLabeling source.labels := by
  apply LineLabeling.ext
  intro targetLine
  let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
  have hmap := iso.label_map sourceLine
  have hline : iso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
    iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
  simpa [MoleculeDataIso.transportLabeling, sourceLine, hline] using hmap

/-- Physical-label preservation implies the coarser Definition-3.3
equivalence. -/
theorem labeledMoleculeEquivalent
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    LabeledMoleculeEquivalent source target :=
  ⟨iso.toLabeledMoleculeIso⟩

/-- Exact equality of all physical particle-label sets.  In accordance with
`label_map`, the target set is placed on the left. -/
theorem labelSet_eq {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    target.labels.labelSet = source.labels.labelSet := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨targetLine, htargetLabel⟩ :=
      (target.labels.mem_labelSet label).mp hlabel
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
    have hmap := iso.label_map sourceLine
    have hline : iso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
      iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
    rw [hline] at hmap
    apply (source.labels.mem_labelSet label).mpr
    exact ⟨sourceLine, hmap.symm.trans htargetLabel⟩
  · intro hlabel
    obtain ⟨sourceLine, hsourceLabel⟩ :=
      (source.labels.mem_labelSet label).mp hlabel
    apply (target.labels.mem_labelSet label).mpr
    exact ⟨iso.dataIso.incidenceIso.lineEquiv sourceLine,
      (iso.label_map sourceLine).trans hsourceLabel⟩

/-- Exact equality of root physical-label sets.  Root-line membership is
transported by `MoleculeDataIso`; labels are transported by `label_map`.
The target set is placed on the left. -/
theorem rootLabelSet_eq {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    target.labels.rootLabelSet target.data.layers =
      source.labels.rootLabelSet source.data.layers := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨targetLine, htargetRoot, htargetLabel⟩ :=
      (target.labels.mem_rootLabelSet target.data.layers label).mp hlabel
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
    have hline : iso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
      iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
    have hsourceRoot : source.data.layers.IsRootLine sourceLine :=
      (iso.dataIso.isRootLine_iff sourceLine).mp (by
        simpa [hline] using htargetRoot)
    have hmap := iso.label_map sourceLine
    rw [hline] at hmap
    apply (source.labels.mem_rootLabelSet source.data.layers label).mpr
    exact ⟨sourceLine, hsourceRoot, hmap.symm.trans htargetLabel⟩
  · intro hlabel
    obtain ⟨sourceLine, hsourceRoot, hsourceLabel⟩ :=
      (source.labels.mem_rootLabelSet source.data.layers label).mp hlabel
    apply (target.labels.mem_rootLabelSet target.data.layers label).mpr
    exact ⟨iso.dataIso.incidenceIso.lineEquiv sourceLine,
      (iso.dataIso.isRootLine_iff sourceLine).mpr hsourceRoot,
      (iso.label_map sourceLine).trans hsourceLabel⟩

/-- Exact equality of the initial-link counts.  The target count is placed
on the left, matching the other transport equalities in this namespace. -/
theorem linkCount_eq {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    target.data.incidence.linkCount = source.data.incidence.linkCount := by
  simpa using
    (Fintype.card_congr iso.dataIso.incidenceIso.linkEquiv).symm

/-- The exact bounds-level predicate for support on the single physical
layer `ell` is invariant under a physical-label-preserving isomorphism.

This theorem is kept in the molecule layer, so it states the conjunction
underlying `Definition57IsSingleLayerAt` without importing the hard-sphere
module that gives that predicate its paper-facing name. -/
theorem singleLayerAt_iff {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (ell : ℕ) :
    (target.data.layers.bounds.ellLo = ell ∧
        target.data.layers.bounds.ellHi = ell) ↔
      (source.data.layers.bounds.ellLo = ell ∧
        source.data.layers.bounds.ellHi = ell) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨iso.dataIso.ellLo_eq.trans hlo,
      iso.dataIso.ellHi_eq.trans hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨iso.dataIso.ellLo_eq.symm.trans hlo,
      iso.dataIso.ellHi_eq.symm.trans hhi⟩

/-- Being a C-molecule is invariant under the stored complete data
isomorphism.  The target predicate is on the left. -/
theorem isCMolecule_iff {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    target.data.IsCMolecule ↔ source.data.IsCMolecule :=
  iso.dataIso.isCMolecule_iff

end PhysicalLabeledMoleculeIso

/-- Existence of a complete carrier renaming preserving every physical
particle label. -/
def PhysicalLabeledMoleculeEquivalent
    (source target : LabeledMolecule) : Prop :=
  Nonempty (PhysicalLabeledMoleculeIso source target)

/-- The physical-label-preserving equivalence relation on all well-formed
labeled molecule representatives. -/
def physicalLabeledMoleculeSetoid : Setoid LabeledMolecule where
  r := PhysicalLabeledMoleculeEquivalent
  iseqv :=
    ⟨fun M ↦ ⟨PhysicalLabeledMoleculeIso.refl M⟩,
      fun ⟨iso⟩ ↦ ⟨iso.symm⟩,
      fun ⟨left⟩ ⟨right⟩ ↦ ⟨left.trans right⟩⟩

/-- Restrict physical-label-preserving equivalence to representatives
satisfying an arbitrary predicate.  No invariance premise is needed: the
relation is simply restricted to the subtype's existing elements. -/
def physicalRepresentativeSetoid (predicate : LabeledMolecule → Prop) :
    Setoid {M : LabeledMolecule // predicate M} where
  r := fun first second ↦
    PhysicalLabeledMoleculeEquivalent first.1 second.1
  iseqv :=
    ⟨fun M ↦ ⟨PhysicalLabeledMoleculeIso.refl M.1⟩,
      fun ⟨iso⟩ ↦ ⟨iso.symm⟩,
      fun ⟨left⟩ ⟨right⟩ ↦ ⟨left.trans right⟩⟩

/-- The stricter physical relation maps canonically to Definition-3.3
equivalence after forgetting preservation of non-root labels. -/
theorem physicalLabeledMoleculeEquivalent_implies_labeledMoleculeEquivalent
    {source target : LabeledMolecule}
    (h : PhysicalLabeledMoleculeEquivalent source target) :
    LabeledMoleculeEquivalent source target := by
  rcases h with ⟨iso⟩
  exact iso.labeledMoleculeEquivalent

/-- Pull a labeled molecule's labels back along a data isomorphism: the
artificial relabeling of the target carrier under which the given data
isomorphism becomes label-preserving.  This adapter lets every
construction parameterized by a physical labeled isomorphism be reused
for a bare data isomorphism, at the price of reading the target through
the pulled labels. -/
def MoleculeDataIso.pulledLabeledMolecule
    (source : LabeledMolecule) {targetData : MoleculeData}
    (hwf : targetData.WellFormed)
    (iso : MoleculeDataIso source.data targetData) : LabeledMolecule where
  data := targetData
  wellFormed := hwf
  labels := ⟨iso.incidenceIso.lineEquiv.symm.toEmbedding.trans
    source.labels.toEmbedding⟩

/-- The canonical label-preserving isomorphism onto the pulled
relabeling. -/
def MoleculeDataIso.toPulledPhysicalIso
    (source : LabeledMolecule) {targetData : MoleculeData}
    (hwf : targetData.WellFormed)
    (iso : MoleculeDataIso source.data targetData) :
    PhysicalLabeledMoleculeIso source
      (iso.pulledLabeledMolecule source hwf) where
  dataIso := iso
  label_map line := by
    show source.labels
        (iso.incidenceIso.lineEquiv.symm
          (iso.incidenceIso.lineEquiv line)) =
      source.labels line
    rw [Equiv.symm_apply_apply]

end

end Boltzmann.Molecule
