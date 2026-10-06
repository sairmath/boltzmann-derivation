module

public import Boltzmann.Molecule.Definition812OrderedCutCarrier
public import Boltzmann.Molecule.Cutting.OvSegmentAtomCoordinates
public import Boltzmann.Molecule.Cutting.OvSegmentIndexedEndpoints

/-!
# Actual original bonds and the ordered nearest-selected output model

The atom selection is pulled back through the proved ORIGINAL high-to-low
atom enumeration. Its nonemptiness is derived from the actual selected
incident atoms. The exact original bond enumeration then gives a bijection
to the independent ordered output model. Original atom owners and nearest
endpoint indices are retained, not reconstructed from cardinalities.

The target is still the explicitly ordered bond-associated output model,
not the complete edge carrier of a standalone general-cut molecule. Ends,
fixed-variable assignments and complete singular operators remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence}

/-- Pull the actual atom selection back through the original atom order. -/
def originalSelectedIndices
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom) : Finset (Fin ((bondEdgesHighToLow segment).length + 1)) := by
  classical
  exact Finset.univ.filter fun index =>
    (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms index).val ∈ selection

theorem mem_originalSelectedIndices
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom) (index : Fin ((bondEdgesHighToLow segment).length + 1)) :
    index ∈ originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection ↔
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms index).val ∈ selection := by
  classical
  simp [originalSelectedIndices]

/-- A real selected incident atom supplies an index; no selected-coordinate
existence is assumed independently. -/
theorem originalSelectedIndices_nonempty
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty) :
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection).Nonempty := by
  classical
  obtain ⟨atom, member⟩ := selected
  obtain ⟨chosen, incident⟩ := Finset.mem_inter.mp member
  let actual : OriginalAtom segment := ⟨atom, incident⟩
  refine ⟨(atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms).symm actual, ?_⟩
  rw [mem_originalSelectedIndices]
  simpa only [Equiv.apply_symm_apply] using chosen

/-- The independent ordered output block with the ACTUAL selected atom
indices. It deliberately does not include inherited ends. -/
abbrev OriginalOrderedOutput
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty) :=
  Definition812OrderedCut.Output
    (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
    (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)

/-- Exact original bonds map to the independent ordered block, with both
inverse identities inherited from the actual list and nearest-anchor maps. -/
def originalBondOutputEquiv
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty) :
    OriginalBond segment ≃
      OriginalOrderedOutput hpath hacyclic segment hmax nonemptyAtoms selection selected :=
  (bondIndexEquiv segment).symm.trans
    (Definition812OrderedCut.bondOutputEquiv
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected))

/-- Read each output-model owner's SAME original atom identity. -/
def originalOutputOwner
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (edge : OriginalOrderedOutput hpath hacyclic segment hmax nonemptyAtoms selection selected) :
    OriginalAtom segment :=
  atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
    (Definition812OrderedCut.owner
      (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
      (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected) edge)

/-- The nearest-endpoint rule preserves the precise ORIGINAL atom index:
lower endpoint above the highest selected atom, upper endpoint below it. -/
theorem originalOutputOwner_originalBondOutputEquiv_index
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (bond : OriginalBond segment) :
    ((atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms).symm
      (originalOutputOwner hpath hacyclic segment hmax nonemptyAtoms selection selected
        (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected bond))).val =
      if ((bondIndexEquiv segment).symm bond).val <
        (Definition812OrderedCut.anchor
          (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
          (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val
      then ((bondIndexEquiv segment).symm bond).val + 1
      else ((bondIndexEquiv segment).symm bond).val := by
  simp only [originalOutputOwner, Equiv.symm_apply_apply]
  exact Definition812OrderedCut.owner_toOutput_val _ _ _

/-- The ordered output owner is the actual CHILD above the highest
selected atom and the actual PARENT below it. These are original incidence
endpoints, obtained through the proved joint-list identities. -/
theorem originalOutputOwner_originalBondOutputEquiv_endpoint
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (bond : OriginalBond segment) :
    (originalOutputOwner hpath hacyclic segment hmax nonemptyAtoms selection selected
      (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected bond)).val =
      if ((bondIndexEquiv segment).symm bond).val <
        (Definition812OrderedCut.anchor
          (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
          (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val
      then hpath.bondOrientation.childAtom bond.val
      else hpath.bondOrientation.parentAtom bond.val := by
  classical
  let index := (bondIndexEquiv segment).symm bond
  let atoms := atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms
  let actual := originalOutputOwner hpath hacyclic segment hmax nonemptyAtoms selection selected
    (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected bond)
  have coordinate := originalOutputOwner_originalBondOutputEquiv_index
    hpath hacyclic segment hmax nonemptyAtoms selection selected bond
  change (atoms.symm actual).val = if index.val <
      (Definition812OrderedCut.anchor
        (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
        (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val
    then index.val + 1 else index.val at coordinate
  by_cases higher : index.val <
      (Definition812OrderedCut.anchor
        (originalSelectedIndices hpath hacyclic segment hmax nonemptyAtoms selection)
        (originalSelectedIndices_nonempty hpath hacyclic segment hmax nonemptyAtoms selection selected)).val
  · rw [ite_eq_left higher]
    have indexEq : atoms.symm actual = index.succ := by
      apply Fin.ext
      simpa only [ite_eq_left higher, Fin.val_succ] using coordinate
    have actualEq : actual = atoms index.succ := by
      simpa only [Equiv.apply_symm_apply] using congrArg atoms indexEq
    have child := childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
      hpath hacyclic segment hmax nonemptyAtoms index
    calc
      actual.val = (atoms index.succ).val := congrArg Subtype.val actualEq
      _ = hpath.bondOrientation.childAtom bond.val := by
        simpa only [index, Equiv.apply_symm_apply] using child.symm
  · rw [ite_eq_right higher]
    have indexEq : atoms.symm actual = index.castSucc := by
      apply Fin.ext
      simpa only [ite_eq_right higher, Fin.val_castSucc] using coordinate
    have actualEq : actual = atoms index.castSucc := by
      simpa only [Equiv.apply_symm_apply] using congrArg atoms indexEq
    have parent := parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
      hpath hacyclic segment hmax nonemptyAtoms index
    calc
      actual.val = (atoms index.castSucc).val := congrArg Subtype.val actualEq
      _ = hpath.bondOrientation.parentAtom bond.val := by
        simpa only [index, Equiv.apply_symm_apply] using parent.symm

/-- Literal phase reindexing through the exact original-bond/output-model
bijection. No original phase is discarded, duplicated or replaced. -/
def originalOutputPhaseMeasurableEquiv
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty) (d : ℕ) :
    (OriginalBond segment → PhasePoint d) ≃ᵐ
      (OriginalOrderedOutput hpath hacyclic segment hmax nonemptyAtoms selection selected → PhasePoint d) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : OriginalOrderedOutput hpath hacyclic segment hmax nonemptyAtoms selection selected =>
      PhasePoint d)
    (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected)

/-- The named target coordinate reads precisely its original source bond. -/
theorem originalOutputPhaseMeasurableEquiv_apply_original
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty) (d : ℕ)
    (phase : OriginalBond segment → PhasePoint d) (bond : OriginalBond segment) :
    originalOutputPhaseMeasurableEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected d
      phase (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected bond) =
        phase bond :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected)
    (β := fun _ => PhasePoint d) phase bond

/-- Original native product phase volume is exactly preserved by the
proved coordinate bijection, with no Jacobian or measure-alignment premise. -/
theorem measurePreserving_originalOutputPhaseMeasurableEquiv
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty) (d : ℕ) :
    MeasurePreserving
      (originalOutputPhaseMeasurableEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected d)
      (volume : Measure (OriginalBond segment → PhasePoint d))
      (volume : Measure
        (OriginalOrderedOutput hpath hacyclic segment hmax nonemptyAtoms selection selected → PhasePoint d)) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : OriginalOrderedOutput hpath hacyclic segment hmax nonemptyAtoms selection selected =>
      PhasePoint d)
    (originalBondOutputEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected)

/-- The target model has the exact pushforward of original product volume. -/
theorem map_volume_originalOutputPhaseMeasurableEquiv
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty) (d : ℕ) :
    Measure.map
      (originalOutputPhaseMeasurableEquiv hpath hacyclic segment hmax nonemptyAtoms selection selected d)
      (volume : Measure (OriginalBond segment → PhasePoint d)) =
      (volume : Measure
        (OriginalOrderedOutput hpath hacyclic segment hmax nonemptyAtoms selection selected → PhasePoint d)) :=
  (measurePreserving_originalOutputPhaseMeasurableEquiv
    hpath hacyclic segment hmax nonemptyAtoms selection selected d).map_eq

end
end Boltzmann.Molecule.RawIncidence.OvSegment
