module

public import Boltzmann.Molecule.AllLineAtomPrefixBranchPresentation
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# Exact associated-state restriction to the all-line raw atom prefix

Locked source: arXiv:2408.07818v3, Definition 7.3(1)--(2), equations
(7.3)--(7.4), and Definition 8.1(3), printed pages 64 and 67--68.
Every retained edge phase and atom time is its actual original coordinate.
The synthetic empty edge of a nonintersecting ORIGINAL line reads the
phase of that line's actual original bottom end. No default phase, zero
coordinate or occurring-only line carrier replaces an empty-line datum.

The transported presentation reads exactly the original ordered bottom
and top phase pairs. Consequently every selected original atom's literal
strict regular-contact conjunction is preserved, with its original C/O
kind and real time. No regularity of omitted atoms is required.

This is a restriction on the complete ALL-edge reader carrier, including
fixed ends; it does not assert that all coordinates are integrated. No
target layer assignment, associated time domain, volume transformation,
grazing-null statement, physical indicator or history oracle is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- Literal phase/time restriction. A synthetic empty edge keeps the
original bottom phase of its original line, even when that line had
unselected atoms in the source. -/
def allLineAtomPrefixRealAssociatedState {d : ℕ} (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (data.allLineAtomPrefixRawIncidence selected) :=
  (fun namedEdge ↦
    match (data.allLineAtomPrefixEdgeEquivIdentity selected).symm namedEdge with
    | .inl edge => state.1 edge.1
    | .inr line => state.1 (hWF.linePathWellFormed.lineEnds.bottomEndOf line.1).1,
    fun namedAtom ↦ state.2 ((data.allLineAtomPrefixAtomEquivIdentity selected).symm namedAtom).1)

/-- A named retained edge reads its exact original phase coordinate. -/
@[simp] theorem allLineAtomPrefixRealAssociatedState_retained {d : ℕ} (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : RetainedSubmoleculeEdge data selected) :
    (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inl edge)) = state.1 edge.1 := by
  simp only [allLineAtomPrefixRealAssociatedState, Equiv.symm_apply_apply]

/-- Each synthetic empty edge reads its own original line's actual bottom
end, not a chosen atom's incoming phase or an arbitrary constant. -/
@[simp] theorem allLineAtomPrefixRealAssociatedState_synthetic {d : ℕ} (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (line : {line : data.incidence.Line //
      ¬ data.incidence.LineIntersectsAtomSet selected line}) :
    (data.allLineAtomPrefixRealAssociatedState hWF selected state).1
        (data.allLineAtomPrefixEdgeEquivIdentity selected (.inr line)) =
      state.1 (hWF.linePathWellFormed.lineEnds.bottomEndOf line.1).1 := by
  simp only [allLineAtomPrefixRealAssociatedState, Equiv.symm_apply_apply]

/-- Each actual retained atom keeps exactly its original REAL event time. -/
@[simp] theorem allLineAtomPrefixRealAssociatedState_atomTime {d : ℕ} (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixRealAssociatedState hWF selected state).2
        (data.allLineAtomPrefixAtomEquivIdentity selected atom) = state.2 atom.1 := by
  simp only [allLineAtomPrefixRealAssociatedState, Equiv.symm_apply_apply]

/-- Every target atom satisfies the actual regular-contact equations if
its selected original atom does. Ordered phase readers and kind/time
identity are derived from the genuine transported ports, not supplied as
alignment or naturality assumptions. -/
theorem allLineAtomPrefixRealAssociatedState_regular {d : ℕ} (data : MoleculeData)
    (hWF : data.WellFormed) (selected : AtomSubmolecule data)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom ∈ selected,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom : (data.allLineAtomPrefixRawIncidence selected).Atom,
      data.allLineAtomPrefixRealAssociatedState hWF selected state ∈
        (data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).definition73RegularContactStateSet
          epsilon := by
  intro atom
  let original := (data.allLineAtomPrefixAtomEquivIdentity selected).symm atom
  let restricted := data.allLineAtomPrefixRealAssociatedState hWF selected state
  have originalRegular := hregular original.1 original.2
  obtain ⟨kind, bottomFirst, bottomSecond, topFirst, topSecond⟩ :=
    data.allLineAtomPrefixBranchPresentationFamily_readers selected presentations atom
  have portReader (port : (data.allLineAtomPrefixRawIncidence selected).Port) :
      restricted.1 ((data.allLineAtomPrefixRawIncidence selected).portEdge port) =
        state.1 (data.incidence.portEdge
          ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).1) := by
    change restricted.1 (data.allLineAtomPrefixEdgeEquivIdentity selected
      (.inl ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).edge)) = _
    exact data.allLineAtomPrefixRealAssociatedState_retained hWF selected state
      ((data.allLineAtomPrefixPortEquivIdentity selected).symm port).edge
  have incoming :
      (data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).incomingPhasePair
          restricted.1 =
        (presentations original.1).incomingPhasePair state.1 := by
    dsimp only [RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair]
    rw [portReader, portReader, bottomFirst, bottomSecond]
  have outgoing :
      (data.allLineAtomPrefixBranchPresentationFamily selected presentations atom).outgoingPhasePair
          restricted.1 =
        (presentations original.1).outgoingPhasePair state.1 := by
    dsimp only [RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair]
    rw [portReader, portReader, topFirst, topSecond]
  have time : restricted.2 atom = state.2 original.1 := rfl
  change restricted ∈ _
  simpa only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq, incoming, outgoing, time, kind] using originalRegular

end

end Boltzmann.Molecule.MoleculeData
