module

public import Boltzmann.Molecule.Definition320TError
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Corrected error tree class in Definition 3.20(3)

The legacy `Definition320TErrorGeneration` is intentionally unchanged: its
source field uses the legacy C-atom carrier predicate `IsTRepresentative`.
This module supplies the corresponding source-exact family.  Its source must
satisfy `ExactIsTRepresentative`, whose cluster and component quantifiers use
the complete occurring-line quotients from `ExactDefinition320`.

The creation relation itself is the certified, label-preserving
`LabeledOCreation` of `Definition320TError`.  Thus the two selected source
edges are distinct, one O-atom is inserted, and every target-line label is
the pullback of its source-line label along the creation line equivalence.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

/-- Complete witness that a labeled target is obtained by one certified
O-creation from a corrected `T_Lambda_ell` representative. -/
structure ExactDefinition320TErrorGeneration
    (parameters : MoleculeData.Definition320TParameters)
    (target : LabeledMolecule) where
  source : LabeledMolecule
  source_isExactT : MoleculeData.ExactIsTRepresentative parameters source
  created : LabeledOCreation source target

namespace ExactDefinition320TErrorGeneration

/-- The two source edges selected by an exact error generation are
distinct. -/
theorem selected_edges_ne
    {parameters : MoleculeData.Definition320TParameters}
    {target : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration parameters target) :
    generation.created.creation.firstReplacement ≠
      generation.created.creation.secondReplacement :=
  generation.created.selected_edges_ne

/-- The generated target contains the certified inserted O-atom. -/
theorem insertedAtom_isO
    {parameters : MoleculeData.Definition320TParameters}
    {target : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration parameters target) :
    target.data.incidence.atomKind
        generation.created.creation.site.atom = .O :=
  generation.created.insertedAtom_isO

/-- Every target-line label is inherited from the corresponding source
line. -/
theorem label_map
    {parameters : MoleculeData.Definition320TParameters}
    {target : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration parameters target)
    (line : target.data.incidence.Line) :
    target.labels line =
      generation.source.labels
        (generation.created.creation.lineEquiv line) :=
  generation.created.label_map line

end ExactDefinition320TErrorGeneration

namespace MoleculeData

/-- Corrected target-representative predicate for
`T_Lambda_ell^err` in Definition 3.20(3). -/
def ExactIsTErrorRepresentative (parameters : Definition320TParameters)
    (target : LabeledMolecule) : Prop :=
  Nonempty (ExactDefinition320TErrorGeneration parameters target)

/-- Existential form of the corrected Definition 3.20(3) error
predicate. -/
theorem exactIsTErrorRepresentative_iff
    (parameters : Definition320TParameters)
    (target : LabeledMolecule) :
    ExactIsTErrorRepresentative parameters target ↔
      ∃ source : LabeledMolecule,
        ExactIsTRepresentative parameters source ∧
          Nonempty (LabeledOCreation source target) := by
  constructor
  · rintro ⟨generation⟩
    exact ⟨generation.source, generation.source_isExactT,
      ⟨generation.created⟩⟩
  · rintro ⟨source, source_isExactT, ⟨created⟩⟩
    exact ⟨⟨source, source_isExactT, created⟩⟩

/-- Fully expanded corrected error predicate, exposing both the partial
O-creation certificate and its all-line label-transport equation. -/
theorem exactIsTErrorRepresentative_iff_exists_creation
    (parameters : Definition320TParameters)
    (target : LabeledMolecule) :
    ExactIsTErrorRepresentative parameters target ↔
      ∃ (source : LabeledMolecule)
          (creation : OCreation source.data target.data),
        ExactIsTRepresentative parameters source ∧
          target.labels = creation.transportLabeling source.labels := by
  constructor
  · rintro ⟨generation⟩
    exact ⟨generation.source, generation.created.creation,
      generation.source_isExactT, generation.created.labels_eq⟩
  · rintro ⟨source, creation, source_isExactT, labels_eq⟩
    exact ⟨⟨source, source_isExactT, ⟨creation, labels_eq⟩⟩⟩

/-- A certified label-preserving O-creation from a corrected
`T_Lambda_ell` representative produces a corrected error
representative. -/
theorem exactIsTErrorRepresentative_of_creation
    {parameters : Definition320TParameters}
    {source target : LabeledMolecule}
    (source_isExactT : ExactIsTRepresentative parameters source)
    (created : LabeledOCreation source target) :
    ExactIsTErrorRepresentative parameters target :=
  ⟨⟨source, source_isExactT, created⟩⟩

end MoleculeData

/-- The corrected quotient set `T_Lambda_ell^err` from Definition
3.20(3). -/
abbrev ExactDefinition320TError
    (parameters : MoleculeData.Definition320TParameters) :=
  Quotient (representativeSetoid
    (MoleculeData.ExactIsTErrorRepresentative parameters))

/-- Insert one exact generated representative into the Definition 3.3
quotient. -/
def ExactDefinition320TError.mk
    {parameters : MoleculeData.Definition320TParameters}
    {target : LabeledMolecule}
    (generation : ExactDefinition320TErrorGeneration parameters target) :
    ExactDefinition320TError parameters :=
  Quotient.mk _ ⟨target, ⟨generation⟩⟩

end

end Boltzmann.Molecule
