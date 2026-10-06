module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixIncidence

/-!
# Exact port, side and seriality laws of the constructed raw prefix

These are transport theorems for the literal construction, not additional
fields of a prefix certificate. Every retained source side incidence is
preserved and reflected. Every source port at a retained atom occurs once
in the target, so both two-port atom valences follow from genuine fiber
equivalences. Synthetic vacant-line edges have no incidences. Layer and
physical trajectory realization are not claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}

/-- Naming retains and reflects the exact edge at a retained port. -/
theorem portEdge_eq_retained_iff (port : RetainedSubmoleculePort data completed)
    (edge : RetainedSubmoleculeEdge data completed) :
    (incidence data completed).portEdge (portNaming data completed port) =
        edgeNaming data completed (.inl edge) ↔ data.incidence.portEdge port.1 = edge.1 := by
  rw [portEdge_naming, (edgeNaming data completed).injective.eq_iff, Sum.inl.injEq]
  exact Subtype.ext_iff

/-- Naming retains and reflects the exact atom at a retained port. -/
theorem portAtom_eq_naming_iff (port : RetainedSubmoleculePort data completed)
    (atom : RetainedSubmoleculeAtom data completed) :
    (incidence data completed).portAtom (portNaming data completed port) =
        atomNaming data completed atom ↔ data.incidence.portAtom port.1 = atom.1 := by
  rw [portAtom_naming, (atomNaming data completed).injective.eq_iff]
  exact Subtype.ext_iff

/-- Side incidence commutes in both directions on the actual atom and
retained edge carriers. In particular no boundary side is reversed. -/
theorem edgeAtAtomOnSide_retained_iff (atom : RetainedSubmoleculeAtom data completed)
    (side : Side) (edge : RetainedSubmoleculeEdge data completed) :
    (incidence data completed).EdgeAtAtomOnSide (atomNaming data completed atom) side
        (edgeNaming data completed (.inl edge)) ↔
      data.incidence.EdgeAtAtomOnSide atom.1 side edge.1 := by
  constructor
  · intro target
    obtain ⟨port, based, oriented, incident⟩ :=
      ((incidence data completed).edgeAtAtomOnSide_iff _ _ _).mp target
    let retained := (portNaming data completed).symm port
    have named : portNaming data completed retained = port :=
      (portNaming data completed).apply_symm_apply port
    refine (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨retained.1, ?_, ?_, ?_⟩
    · exact (portAtom_eq_naming_iff retained atom).mp (by simpa only [named] using based)
    · exact (portSide_naming retained).symm.trans (by simpa only [named] using oriented)
    · exact (portEdge_eq_retained_iff retained edge).mp (by simpa only [named] using incident)
  · intro source
    obtain ⟨port, based, oriented, incident⟩ :=
      (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp source
    let retained : RetainedSubmoleculePort data completed := ⟨port, based.symm ▸ atom.2⟩
    refine ((incidence data completed).edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨portNaming data completed retained, ?_, ?_, ?_⟩
    · exact (portAtom_eq_naming_iff retained atom).mpr based
    · exact (portSide_naming retained).trans oriented
    · exact (portEdge_eq_retained_iff retained edge).mpr incident

/-- A vacant-line empty edge has no side incidence at any target atom. -/
theorem not_edgeAtAtomOnSide_vacant (atom : (incidence data completed).Atom)
    (side : Side) (line : VacantLine data completed) :
    ¬ (incidence data completed).EdgeAtAtomOnSide atom side
      (edgeNaming data completed (.inr line)) := by
  intro incident
  obtain ⟨port, _based, _oriented, same⟩ :=
    ((incidence data completed).edgeAtAtomOnSide_iff _ _ _).mp incident
  exact portEdge_ne_vacant port line same

/-- Literal serial passages at retained atoms are neither split nor
reconnected by the all-particle raw prefix construction. -/
theorem serialAt_retained_iff (atom : RetainedSubmoleculeAtom data completed)
    (bottom top : RetainedSubmoleculeEdge data completed) :
    (incidence data completed).SerialAt (atomNaming data completed atom)
        (edgeNaming data completed (.inl bottom)) (edgeNaming data completed (.inl top)) ↔
      data.incidence.SerialAt atom.1 bottom.1 top.1 := by
  constructor
  · rintro ⟨lower, upper, owner⟩
    exact ⟨(edgeAtAtomOnSide_retained_iff atom .bottom bottom).mp lower,
      (edgeAtAtomOnSide_retained_iff atom .top top).mp upper,
      (lineOfEdge_retained bottom).symm.trans (owner.trans (lineOfEdge_retained top))⟩
  · rintro ⟨lower, upper, owner⟩
    exact ⟨(edgeAtAtomOnSide_retained_iff atom .bottom bottom).mpr lower,
      (edgeAtAtomOnSide_retained_iff atom .top top).mpr upper,
      (lineOfEdge_retained bottom).trans (owner.trans (lineOfEdge_retained top).symm)⟩

/-- The exact atom-side port fiber is transported without losing any
source port at the selected atom. -/
theorem mem_portsAtAtomOnSide_naming_iff (port : RetainedSubmoleculePort data completed)
    (atom : RetainedSubmoleculeAtom data completed) (side : Side) :
    portNaming data completed port ∈ (incidence data completed).portsAtAtomOnSide
        (atomNaming data completed atom) side ↔
      port.1 ∈ data.incidence.portsAtAtomOnSide atom.1 side := by
  exact (((incidence data completed).mem_portsAtAtomOnSide
    (atomNaming data completed atom) side (portNaming data completed port)).trans
    (and_congr (portAtom_eq_naming_iff port atom)
      (Iff.of_eq (congrArg (fun localSide : Side => localSide = side) (portSide_naming port))))).trans
    (data.incidence.mem_portsAtAtomOnSide atom.1 side port.1).symm

/-- A genuine equivalence of literal source and target atom-side ports. -/
def atomSidePortEquiv (atom : RetainedSubmoleculeAtom data completed) (side : Side) :
    ↥(data.incidence.portsAtAtomOnSide atom.1 side) ≃
      ↥((incidence data completed).portsAtAtomOnSide (atomNaming data completed atom) side) where
  toFun port :=
    let retained : RetainedSubmoleculePort data completed :=
      ⟨port.1, ((data.incidence.mem_portsAtAtomOnSide _ _ _).mp port.2).1.symm ▸ atom.2⟩
    ⟨portNaming data completed retained,
      (mem_portsAtAtomOnSide_naming_iff retained atom side).mpr port.2⟩
  invFun port :=
    let retained := (portNaming data completed).symm port.1
    ⟨retained.1, (mem_portsAtAtomOnSide_naming_iff retained atom side).mp
      (by simpa only [retained, Equiv.apply_symm_apply] using port.2)⟩
  left_inv port := by
    apply Subtype.ext
    exact congrArg (fun retained : RetainedSubmoleculePort data completed => retained.1)
      ((portNaming data completed).symm_apply_apply _)
  right_inv port := by
    apply Subtype.ext
    exact (portNaming data completed).apply_symm_apply port.1

/-- Actual port-fiber cardinalities follow from their identity-preserving
equivalence. This is not an assumption of target atom valence. -/
theorem card_portsAtAtomOnSide (atom : RetainedSubmoleculeAtom data completed) (side : Side) :
    ((incidence data completed).portsAtAtomOnSide (atomNaming data completed atom) side).card =
      (data.incidence.portsAtAtomOnSide atom.1 side).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (atomSidePortEquiv atom side)).symm

/-- The constructed target inherits the source's exact two top ports. -/
theorem atomsHaveTwoTopPorts (source : data.incidence.AtomsHaveTwoTopPorts) :
    (incidence data completed).AtomsHaveTwoTopPorts := by
  intro atom
  obtain ⟨retained, rfl⟩ := (atomNaming data completed).surjective atom
  change ((incidence data completed).portsAtAtomOnSide (atomNaming data completed retained) .top).card = 2
  rw [card_portsAtAtomOnSide]
  exact source retained.1

/-- The constructed target inherits the source's exact two bottom ports. -/
theorem atomsHaveTwoBottomPorts (source : data.incidence.AtomsHaveTwoBottomPorts) :
    (incidence data completed).AtomsHaveTwoBottomPorts := by
  intro atom
  obtain ⟨retained, rfl⟩ := (atomNaming data completed).surjective atom
  change ((incidence data completed).portsAtAtomOnSide (atomNaming data completed retained) .bottom).card = 2
  rw [card_portsAtAtomOnSide]
  exact source retained.1

end Boltzmann.Molecule.AlexanderPrescribedPrefix
