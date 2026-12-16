module

public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.OSurgery

/-!
# The error tree class in paper Definition 3.20(3)

This file formalizes the remaining set `T_Lambda_ell^err` from Definition
3.20(3).  A target representative belongs to the set precisely when there is
a labeled representative in `T_Lambda_ell` and one certified O-creation from
its molecule data to the target molecule data.  The two selected source edges
are distinct by the O-creation certificate.

Creation is a partial certified relation, not a total constructor.  In
particular, this definition does not choose fresh finite carrier names.  Its
edge-form relation includes the empty-end result when both external atoms on
a serial strand are absent, as indicated by Definition 3.10 and Figure 6.
Joining the edges does not relabel particle lines:
the target labeling is required to be the exact pullback of the source
labeling along the creation certificate's line equivalence.  This condition
preserves every particle-line label, not only the root label retained by the
Definition 3.3 quotient.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace OCreation

/-- Transport all physical particle labels from the molecule before creation
to the expanded molecule.  A creation certificate is a deletion certificate
in the reverse direction, so its line equivalence maps expanded target lines
back to their source lines. -/
def transportLabeling {source target : MoleculeData} {label : Type*}
    (creation : OCreation source target)
    (labels : LineLabeling source.incidence label) :
    LineLabeling target.incidence label where
  toEmbedding := creation.lineEquiv.toEmbedding.trans labels.toEmbedding

@[simp] theorem transportLabeling_apply
    {source target : MoleculeData} {label : Type*}
    (creation : OCreation source target)
    (labels : LineLabeling source.incidence label)
    (line : target.incidence.Line) :
    creation.transportLabeling labels line =
      labels (creation.lineEquiv line) :=
  rfl

/-- The transported label on the target line corresponding to a source line
is exactly the original physical label. -/
@[simp] theorem transportLabeling_apply_symm
    {source target : MoleculeData} {label : Type*}
    (creation : OCreation source target)
    (labels : LineLabeling source.incidence label)
    (line : source.incidence.Line) :
    creation.transportLabeling labels (creation.lineEquiv.symm line) =
      labels line := by
  simp [transportLabeling]

end OCreation

/-- A label-preserving certified creation of one O-atom between two selected
edges of a labeled source molecule.

The underlying `OCreation` field is partial data.  Its source-edge fields
`firstReplacement` and `secondReplacement` are the paper's selected edges
`e_1` and `e_2`; their distinctness is part of that certificate. -/
structure LabeledOCreation (source target : LabeledMolecule) where
  creation : OCreation source.data target.data
  labels_eq : target.labels = creation.transportLabeling source.labels

namespace LabeledOCreation

/-- Pointwise form of exact label preservation on expanded target lines. -/
theorem label_map {source target : LabeledMolecule}
    (created : LabeledOCreation source target)
    (line : target.data.incidence.Line) :
    target.labels line =
      source.labels (created.creation.lineEquiv line) := by
  rw [created.labels_eq]
  rfl

/-- Pointwise label preservation expressed from each original source line to
its corresponding line in the expanded target. -/
theorem label_map_symm {source target : LabeledMolecule}
    (created : LabeledOCreation source target)
    (line : source.data.incidence.Line) :
    target.labels (created.creation.lineEquiv.symm line) =
      source.labels line := by
  rw [created.labels_eq]
  exact created.creation.transportLabeling_apply_symm source.labels line

/-- The two source edges joined by the inserted O-atom are distinct. -/
theorem selected_edges_ne {source target : LabeledMolecule}
    (created : LabeledOCreation source target) :
    created.creation.firstReplacement ≠
      created.creation.secondReplacement :=
  created.creation.selected_edges_ne

/-- The atom introduced in the target is certified to be an O-atom. -/
theorem insertedAtom_isO {source target : LabeledMolecule}
    (created : LabeledOCreation source target) :
    target.data.incidence.atomKind created.creation.site.atom = .O :=
  created.creation.insertedAtom_isO

/-- The first selected source edge is the splice of the first pair of target
edge halves incident to the inserted O-atom. -/
theorem firstSelected_form {source target : LabeledMolecule}
    (created : LabeledOCreation source target) :
    OSpliceEdgeForms
      (target.data.incidence.edgeForm created.creation.site.first.lower)
      (target.data.incidence.edgeForm created.creation.site.first.upper)
      (source.data.incidence.edgeForm
        created.creation.firstReplacement) :=
  created.creation.firstSelected_form

/-- The second selected source edge is the splice of the second pair of
target edge halves incident to the inserted O-atom. -/
theorem secondSelected_form {source target : LabeledMolecule}
    (created : LabeledOCreation source target) :
    OSpliceEdgeForms
      (target.data.incidence.edgeForm created.creation.site.second.lower)
      (target.data.incidence.edgeForm created.creation.site.second.upper)
      (source.data.incidence.edgeForm
        created.creation.secondReplacement) :=
  created.creation.secondSelected_form

end LabeledOCreation

/-- Complete dependent witness that a labeled target representative is
obtained from a representative of `T_Lambda_ell` by joining two distinct
selected edges with one extra O-atom. -/
structure Definition320TErrorGeneration
    (parameters : MoleculeData.Definition320TParameters)
    (target : LabeledMolecule) where
  source : LabeledMolecule
  source_isT : MoleculeData.IsTRepresentative parameters source
  created : LabeledOCreation source target

namespace Definition320TErrorGeneration

/-- The selected source edges in a Definition 3.20(3) error generation are
distinct. -/
theorem selected_edges_ne
    {parameters : MoleculeData.Definition320TParameters}
    {target : LabeledMolecule}
    (generation : Definition320TErrorGeneration parameters target) :
    generation.created.creation.firstReplacement ≠
      generation.created.creation.secondReplacement :=
  generation.created.selected_edges_ne

/-- The generated target contains the certified extra O-atom. -/
theorem insertedAtom_isO
    {parameters : MoleculeData.Definition320TParameters}
    {target : LabeledMolecule}
    (generation : Definition320TErrorGeneration parameters target) :
    target.data.incidence.atomKind
        generation.created.creation.site.atom = .O :=
  generation.created.insertedAtom_isO

/-- Every target-line label is inherited from its corresponding source line. -/
theorem label_map
    {parameters : MoleculeData.Definition320TParameters}
    {target : LabeledMolecule}
    (generation : Definition320TErrorGeneration parameters target)
    (line : target.data.incidence.Line) :
    target.labels line =
      generation.source.labels
        (generation.created.creation.lineEquiv line) :=
  generation.created.label_map line

end Definition320TErrorGeneration

namespace MoleculeData

/-- Exact target-representative predicate for `T_Lambda_ell^err` in
Definition 3.20(3).  `Nonempty` records existence of the partial certified
creation without turning it into a chosen total operation. -/
def IsTErrorRepresentative (parameters : Definition320TParameters)
    (target : LabeledMolecule) : Prop :=
  Nonempty (Definition320TErrorGeneration parameters target)

/-- Expanded existential form of the Definition 3.20(3) error predicate. -/
theorem isTErrorRepresentative_iff
    (parameters : Definition320TParameters)
    (target : LabeledMolecule) :
    IsTErrorRepresentative parameters target ↔
      ∃ source : LabeledMolecule,
        IsTRepresentative parameters source ∧
          Nonempty (LabeledOCreation source target) := by
  constructor
  · rintro ⟨generation⟩
    exact ⟨generation.source, generation.source_isT,
      ⟨generation.created⟩⟩
  · rintro ⟨source, source_isT, ⟨created⟩⟩
    exact ⟨⟨source, source_isT, created⟩⟩

/-- Fully expanded form exposing the partial O-creation certificate and its
all-line label-transport law. -/
theorem isTErrorRepresentative_iff_exists_creation
    (parameters : Definition320TParameters)
    (target : LabeledMolecule) :
    IsTErrorRepresentative parameters target ↔
      ∃ (source : LabeledMolecule)
          (creation : OCreation source.data target.data),
        IsTRepresentative parameters source ∧
          target.labels = creation.transportLabeling source.labels := by
  constructor
  · rintro ⟨generation⟩
    exact ⟨generation.source, generation.created.creation,
      generation.source_isT, generation.created.labels_eq⟩
  · rintro ⟨source, creation, source_isT, labels_eq⟩
    exact ⟨⟨source, source_isT, ⟨creation, labels_eq⟩⟩⟩

/-- A concrete label-preserving certified creation from a `T_Lambda_ell`
representative produces a `T_Lambda_ell^err` representative. -/
theorem isTErrorRepresentative_of_creation
    {parameters : Definition320TParameters}
    {source target : LabeledMolecule}
    (source_isT : IsTRepresentative parameters source)
    (created : LabeledOCreation source target) :
    IsTErrorRepresentative parameters target :=
  ⟨⟨source, source_isT, created⟩⟩

end MoleculeData

/-- The set `T_Lambda_ell^err` of Definition 3.20(3), represented by the
Definition 3.3 quotient of its certified target representatives. -/
abbrev Definition320TError
    (parameters : MoleculeData.Definition320TParameters) :=
  Quotient (representativeSetoid
    (MoleculeData.IsTErrorRepresentative parameters))

/-- Insert a concrete generated representative into the Definition 3.3
quotient `T_Lambda_ell^err`. -/
def Definition320TError.mk
    {parameters : MoleculeData.Definition320TParameters}
    {target : LabeledMolecule}
    (generation : Definition320TErrorGeneration parameters target) :
    Definition320TError parameters :=
  Quotient.mk _ ⟨target, ⟨generation⟩⟩

end

end Boltzmann.Molecule
