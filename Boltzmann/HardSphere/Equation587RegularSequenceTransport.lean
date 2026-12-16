module

public import Boltzmann.HardSphere.Equation588CandidateLayerCutQualification

/-!
# Coherent transport of actual regular representative sequences

Source: complete molecule structure and root-label equivalence in
Definitions 3.1--3.3, pages 25--27; Definition 5.14 and Remark 5.15,
pages 49--51; and the source sequence in (5.87), pages 57--59.

The complete atom-set connectivity relation is transported through the
actual atom and line equivalences. Root descent retains its separate
equality alternative, including atom-free lines. Physical all-label maps
then transport the literal previous-root subset as well as descent.

The sequence constructor keeps the original root family definitionally,
including H0. It places the source labels on explicitly chosen target data
carriers using the existing pulled-label construction and proves every
exact qualification and root-descent field. No target qualification,
descent, inherited-label kernel, forest, or fullness premise is assumed.
This is explicit coherent representative transport, not preservation of an
arbitrary target labeling or a quotient/summation identity for (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

private theorem linesConnectedVia_all_of_rawIso
    {source target : RawIncidence} (iso : RawIncidenceIso source target)
    {first second : source.Line}
    (connected : source.LinesConnectedVia source.atomFinset first second) :
    target.LinesConnectedVia target.atomFinset
      (iso.lineEquiv first) (iso.lineEquiv second) := by
  have mapSame (a b : source.AtomIn source.atomFinset)
      (same : source.SameBondComponentWithin source.atomFinset a b) :
      target.SameBondComponentWithin target.atomFinset
        ⟨iso.atomEquiv a.1, target.mem_atomFinset _⟩
        ⟨iso.atomEquiv b.1, target.mem_atomFinset _⟩ := by
    induction same with
    | rel a b adjacent =>
        apply Relation.EqvGen.rel
        exact adjacent.elim (fun h => Or.inl (iso.parent h))
          (fun h => Or.inr (iso.parent h))
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ihFirst ihSecond =>
        exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond
  rcases connected with ⟨a, b, ha, hb, firstOn, secondOn, same⟩
  exact ⟨iso.atomEquiv a, iso.atomEquiv b,
    target.mem_atomFinset _, target.mem_atomFinset _,
    iso.atomOnLine firstOn, iso.atomOnLine secondOn,
    mapSame ⟨a, ha⟩ ⟨b, hb⟩ same⟩

private theorem rootDescendsIntoLabels_of_physicalIso
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (labels : Finset ℕ)
    (descends : Definition514RootDescendsIntoLabels source labels) :
    Definition514RootDescendsIntoLabels target labels := by
  refine ⟨by simpa only [iso.labelSet_eq] using descends.1, ?_⟩
  intro targetRoot targetRootMem
  obtain ⟨root, rfl⟩ := iso.dataIso.incidenceIso.lineEquiv.surjective targetRoot
  have rootMem : root ∈ source.data.layers.rootLines :=
    (source.data.layers.mem_rootLines root).mpr
      ((iso.dataIso.isRootLine_iff root).mp
        ((target.data.layers.mem_rootLines _).mp targetRootMem))
  rcases descends.2 root rootMem with
    ⟨other, otherRoot, distinct, connected⟩ | ⟨line, lineMem, shares⟩
  · refine Or.inl ⟨iso.dataIso.incidenceIso.lineEquiv other, ?_, ?_, ?_⟩
    · exact (target.data.layers.mem_rootLines _).mpr
        ((iso.dataIso.isRootLine_iff other).mpr
          ((source.data.layers.mem_rootLines _).mp otherRoot))
    · exact fun equal => distinct (iso.dataIso.incidenceIso.lineEquiv.injective equal)
    · exact linesConnectedVia_all_of_rawIso iso.dataIso.incidenceIso connected
  · refine Or.inr ⟨iso.dataIso.incidenceIso.lineEquiv line, ?_, ?_⟩
    · simpa only [LineLabeling.mem_linesLabeledBy, iso.label_map] using lineMem
    · rcases shares with equal | connected
      · exact Or.inl (congrArg iso.dataIso.incidenceIso.lineEquiv equal)
      · exact Or.inr (linesConnectedVia_all_of_rawIso iso.dataIso.incidenceIso connected)

/-- Every literal-label root-descent clause is invariant under an actual
all-label physical isomorphism, including the subset and equality cases. -/
theorem PhysicalLabeledMoleculeIso.definition514RootDescendsIntoLabels_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (labels : Finset ℕ) :
    Definition514RootDescendsIntoLabels target labels ↔
      Definition514RootDescendsIntoLabels source labels :=
  ⟨rootDescendsIntoLabels_of_physicalIso iso.symm labels,
    rootDescendsIntoLabels_of_physicalIso iso labels⟩

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere.Equation587ExactRegularRepresentativeSequence

open Boltzmann.Molecule

noncomputable section

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}
variable (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
variable (targetData : PositiveCumulantLayerIndex ell.1 → MoleculeData)
variable (targetWellFormed : ∀ piece, (targetData piece).WellFormed)
variable (dataIso : ∀ piece,
  MoleculeDataIso (sequence.pieces piece).1.data (targetData piece))

/-- Place all source labels on the chosen target data carriers, proving
their exact regular qualification and descent. The full original root
family, including its zero-layer value, is kept unchanged. -/
def transportData : Equation587ExactRegularRepresentativeSequence parameters ell H where
  roots := sequence.roots
  pieces piece :=
    ⟨(dataIso piece).pulledLabeledMolecule (sequence.pieces piece).1
        (targetWellFormed piece),
      ((dataIso piece).toPulledPhysicalIso (sequence.pieces piece).1
        (targetWellFormed piece)).exactIsFRepresentativeAtRoot_iff
          (parameters.definition57ParametersAt (equation587AmbientPositiveLayer ell piece))
          piece.1 (sequence.roots (equation587CurrentRootIndex piece)) |>.mpr
            (sequence.pieces piece).2⟩
  rootDescends piece :=
    (((dataIso piece).toPulledPhysicalIso (sequence.pieces piece).1
      (targetWellFormed piece)).definition514RootDescendsIntoLabels_iff
        (sequence.roots (equation587PreviousRootIndex piece))).mpr (sequence.rootDescends piece)
  terminalRoot_eq := sequence.terminalRoot_eq

/-- Coherent transport retains the entire literal root family. -/
@[simp] theorem transportData_roots :
    (sequence.transportData targetData targetWellFormed dataIso).roots = sequence.roots := rfl

/-- Every transported representative is the explicit pulled labeling of
the chosen data carrier, not an unspecified equivalent representative. -/
@[simp] theorem transportData_piece (piece : PositiveCumulantLayerIndex ell.1) :
    ((sequence.transportData targetData targetWellFormed dataIso).pieces piece).1 =
      (dataIso piece).pulledLabeledMolecule (sequence.pieces piece).1
        (targetWellFormed piece) := rfl

/-- The selected target data carrier is retained exactly. -/
@[simp] theorem transportData_piece_data (piece : PositiveCumulantLayerIndex ell.1) :
    ((sequence.transportData targetData targetWellFormed dataIso).pieces piece).1.data =
      targetData piece := rfl

/-- The actual source-to-transported-piece maps preserve all physical
labels and use precisely the supplied complete data isomorphisms. -/
def transportData_physicalPieceIso (piece : PositiveCumulantLayerIndex ell.1) :
    PhysicalLabeledMoleculeIso (sequence.pieces piece).1
      ((sequence.transportData targetData targetWellFormed dataIso).pieces piece).1 :=
  (dataIso piece).toPulledPhysicalIso (sequence.pieces piece).1 (targetWellFormed piece)

end

end Boltzmann.HardSphere.Equation587ExactRegularRepresentativeSequence
