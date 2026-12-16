module

public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.LineCollisionGraph
public import Mathlib.Data.List.Chain

/-!
# Uniqueness of the enabled atom for a physical collision pair

Locked source: arXiv:2408.07818v3, Definition 3.1's genuine particle-line
paths and Definition 3.17's proper-descendant gate. Two distinct atoms on one
actual particle line are ordered by the certified traversal. If both were
enabled, the later atom's readiness would put the earlier atom in the
completed set, contradicting the earlier atom's readiness.

The unordered physical pair is decoded through the supplied normalized line
labeling, including its swapped presentation. Thus the existing existential
gate has a unique atom witness. The completed atom set remains arbitrary:
no trajectory, prefix oracle, C-only molecule, fullness, chronology, or
independent descendant-closure premise is needed. This is a structural
finite-history decoding theorem, not construction or acceptance of an oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

private theorem precedes_or_precedes_of_same_line
    {raw : RawIncidence} (path : raw.LinePathWellFormed)
    (line : raw.Line) (first second : raw.Atom)
    (firstOn : raw.AtomOnLine first line)
    (secondOn : raw.AtomOnLine second line) (different : first ≠ second) :
    raw.Precedes first second ∨ raw.Precedes second first := by
  classical
  have nonemptyBottom : raw.edgeForm (path.lineEnds.bottomEndOf line).1 ≠
      .emptyEnd := by
    intro emptyBottom
    have member : first ∈ raw.atomsOnLine line :=
      (raw.mem_atomsOnLine line first).mpr firstOn
    rw [raw.atomsOnLine_eq_empty_of_bottom_emptyEnd path line emptyBottom] at member
    exact Finset.notMem_empty first member
  obtain ⟨_, _, walk, _, _, exhaustive⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line nonemptyBottom
  have firstMem : first ∈ walk.atoms := List.mem_toFinset.mp
    (raw.atomsOnLine_subset_traversal_atoms path line walk exhaustive
      ((raw.mem_atomsOnLine line first).mpr firstOn))
  have secondMem : second ∈ walk.atoms := List.mem_toFinset.mp
    (raw.atomsOnLine_subset_traversal_atoms path line walk exhaustive
      ((raw.mem_atomsOnLine line second).mpr secondOn))
  have chain : walk.atoms.IsChain (Relation.TransGen raw.Child) :=
    walk.atoms_isChain_child.imp (fun _ _ step => Relation.TransGen.single step)
  have pairwise : walk.atoms.Pairwise (Relation.TransGen raw.Child) :=
    List.isChain_iff_pairwise.mp chain
  obtain ⟨firstIndex, firstReader⟩ := List.mem_iff_get.mp firstMem
  obtain ⟨secondIndex, secondReader⟩ := List.mem_iff_get.mp secondMem
  rcases lt_trichotomy firstIndex secondIndex with earlier | equal | later
  · apply Or.inl
    apply (raw.precedes_iff_transGen_child first second).mpr
    simpa only [firstReader, secondReader] using pairwise.rel_get_of_lt earlier
  · exact False.elim (different (firstReader.symm.trans
      ((congrArg walk.atoms.get equal).trans secondReader)))
  · apply Or.inr
    apply (raw.precedes_iff_transGen_child second first).mpr
    simpa only [firstReader, secondReader] using pairwise.rel_get_of_lt later

namespace MoleculeData.WellFormed

variable {data : MoleculeData}

/-- The same unordered physical pair cannot meet two distinct enabled atoms.
Both actual line presentations are decoded; no ordering of the pair is fixed. -/
theorem eq_of_enabledNextCollisionAtom_same_pair
    (hWF : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount)
    (a b : data.incidence.Atom)
    (ha : IsEnabledNextCollisionAtom data completed a)
    (hb : IsEnabledNextCollisionAtom data completed b)
    (hPairA : NormalizedParticlePairIntersectsAtAtom data labels pair a)
    (hPairB : NormalizedParticlePairIntersectsAtAtom data labels pair b) :
    a = b := by
  classical
  obtain ⟨aFirst, aSecond, pairA, aOn, _⟩ := hPairA
  obtain ⟨bFirst, bSecond, pairB, bOnFirst, bOnSecond⟩ := hPairB
  have samePair : Sym2.mk (labels aFirst) (labels aSecond) =
      Sym2.mk (labels bFirst) (labels bSecond) := pairA.symm.trans pairB
  have bOn : data.incidence.AtomOnLine b aFirst := by
    rcases Sym2.eq_iff.mp samePair with ⟨equal, _⟩ | ⟨equal, _⟩
    · rw [labels.injective equal]
      exact bOnFirst
    · rw [labels.injective equal]
      exact bOnSecond
  by_contra different
  rcases precedes_or_precedes_of_same_line hWF.linePathWellFormed aFirst
      a b aOn bOn different with before | before
  · exact ha.2.1 (hb.2.2 ((mem_properDescendantsOf data b a).mpr
      ⟨different, (data.incidence.isDescendant_iff_eq_or_precedes a b).mpr
        (Or.inr before)⟩))
  · exact hb.2.1 (ha.2.2 ((mem_properDescendantsOf data a b).mpr
      ⟨Ne.symm different, (data.incidence.isDescendant_iff_eq_or_precedes b a).mpr
        (Or.inr before)⟩))

/-- The existing Definition 3.17 gate is exactly unique enabled-atom existence
for the supplied physical pair, not an additional gate or oracle condition. -/
theorem moleculePrescribedGate_iff_existsUnique_enabledNextCollisionAtom
    (hWF : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (completed : AtomSubmolecule data)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    MoleculePrescribedGate data labels completed pair ↔
      ∃! atom : data.incidence.Atom,
        IsEnabledNextCollisionAtom data completed atom ∧
          NormalizedParticlePairIntersectsAtAtom data labels pair atom := by
  constructor
  · rintro ⟨atom, enabled, intersects⟩
    refine ⟨atom, ⟨enabled, intersects⟩, ?_⟩
    intro other properties
    exact hWF.eq_of_enabledNextCollisionAtom_same_pair labels completed pair
      other atom properties.1 enabled properties.2 intersects
  · rintro ⟨atom, properties, _⟩
    exact ⟨atom, properties⟩

end MoleculeData.WellFormed

end Boltzmann.Molecule
