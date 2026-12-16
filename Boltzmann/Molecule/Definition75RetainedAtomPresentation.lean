module

public import Boltzmann.Molecule.OSurgery
public import Boltzmann.Molecule.Definition73AtomBranchCoordinates

/-!
# Proposition 7.5: literal retained atom presentations

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. The reduced molecule's retained atom keeps the same
four ports and serial line pairing as its source preimage.

Every target branch presentation is pulled back through the certified
deletion's actual port and atom equivalences. Bottom/top membership,
distinctness, serial pairing and exhaustivity are proved from the recorded
commuting laws. This is valid for any certified O-deletion. It asserts no
phase-reader preservation for a general interior deletion and no kernel,
trajectory or integral identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace ODeletion

variable {source target : MoleculeData} (deletion : ODeletion source target)

/-- The actual source atom of a pulled-back target port. -/
theorem pullbackPort_atom (port : target.incidence.Port) :
    source.incidence.portAtom (deletion.portEquiv.symm port).1 =
      (deletion.atomEquiv.symm (target.incidence.portAtom port)).1 := by
  have hmap := deletion.portAtom_map (deletion.portEquiv.symm port)
  have h := congrArg
    (fun atom : target.incidence.Atom ↦ (deletion.atomEquiv.symm atom).1) hmap
  simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using h.symm

/-- Pulling back a port preserves its literal bottom/top side. -/
theorem pullbackPort_side (port : target.incidence.Port) :
    source.incidence.portSide (deletion.portEquiv.symm port).1 =
      target.incidence.portSide port := by
  have h := deletion.portSide_map (deletion.portEquiv.symm port)
  simpa only [Equiv.apply_symm_apply] using h.symm

/-- The source owner line of a pulled-back port maps to the exact target
owner line. This retains line identity before comparing serial partners. -/
theorem lineEquiv_pullbackPort_line (port : target.incidence.Port) :
    deletion.lineEquiv
        (source.incidence.lineOfEdge
          (source.incidence.portEdge (deletion.portEquiv.symm port).1)) =
      target.incidence.lineOfEdge (target.incidence.portEdge port) := by
  calc
    _ = target.incidence.lineOfEdge
        (deletion.edgeMap
          (source.incidence.portEdge (deletion.portEquiv.symm port).1)) :=
      (deletion.lineOfEdge_map _).symm
    _ = target.incidence.lineOfEdge
        (target.incidence.portEdge
          (deletion.portEquiv (deletion.portEquiv.symm port))) :=
      congrArg target.incidence.lineOfEdge
        (deletion.portEdge_map (deletion.portEquiv.symm port)).symm
    _ = target.incidence.lineOfEdge (target.incidence.portEdge port) := by
      rw [Equiv.apply_symm_apply]

theorem pullbackPort_mem_bottomPortsAt
    {atom : target.incidence.Atom} {port : target.incidence.Port}
    (hport : port ∈ target.incidence.bottomPortsAt atom) :
    (deletion.portEquiv.symm port).1 ∈
      source.incidence.bottomPortsAt (deletion.atomEquiv.symm atom).1 := by
  rcases (target.incidence.mem_bottomPortsAt atom port).mp hport with ⟨hatom, hside⟩
  apply (source.incidence.mem_bottomPortsAt _ _).mpr
  constructor
  · rw [deletion.pullbackPort_atom, hatom]
  · rw [deletion.pullbackPort_side, hside]

theorem pullbackPort_mem_topPortsAt
    {atom : target.incidence.Atom} {port : target.incidence.Port}
    (hport : port ∈ target.incidence.topPortsAt atom) :
    (deletion.portEquiv.symm port).1 ∈
      source.incidence.topPortsAt (deletion.atomEquiv.symm atom).1 := by
  rcases (target.incidence.mem_topPortsAt atom port).mp hport with ⟨hatom, hside⟩
  apply (source.incidence.mem_topPortsAt _ _).mpr
  constructor
  · rw [deletion.pullbackPort_atom, hatom]
  · rw [deletion.pullbackPort_side, hside]

/-- The serial relation is pulled back through the actual line equivalence;
equality of line counts is neither used nor sufficient. -/
theorem pullbackPort_serialPair
    {atom : target.incidence.Atom} {bottom top : target.incidence.Port}
    (hserial : target.incidence.Definition73SerialPairAt atom bottom top) :
    source.incidence.Definition73SerialPairAt (deletion.atomEquiv.symm atom).1
      (deletion.portEquiv.symm bottom).1 (deletion.portEquiv.symm top).1 := by
  refine ⟨deletion.pullbackPort_mem_bottomPortsAt hserial.1,
    deletion.pullbackPort_mem_topPortsAt hserial.2.1, ?_⟩
  apply deletion.lineEquiv.injective
  rw [deletion.lineEquiv_pullbackPort_line,
    deletion.lineEquiv_pullbackPort_line]
  exact hserial.2.2

/-- The exact four-port pullback of an arbitrary target atom presentation.
Its atom is the literal retained source preimage, and each displayed port
is the value of its actual retained-port preimage. -/
def pullbackDefinition73AtomBranchPresentation
    {atom : target.incidence.Atom}
    (presentation : target.incidence.Definition73AtomBranchPresentation atom) :
    source.incidence.Definition73AtomBranchPresentation
      (deletion.atomEquiv.symm atom).1 where
  bottomFirst := (deletion.portEquiv.symm presentation.bottomFirst).1
  bottomSecond := (deletion.portEquiv.symm presentation.bottomSecond).1
  topFirst := (deletion.portEquiv.symm presentation.topFirst).1
  topSecond := (deletion.portEquiv.symm presentation.topSecond).1
  bottomFirst_mem := deletion.pullbackPort_mem_bottomPortsAt presentation.bottomFirst_mem
  bottomSecond_mem := deletion.pullbackPort_mem_bottomPortsAt presentation.bottomSecond_mem
  topFirst_mem := deletion.pullbackPort_mem_topPortsAt presentation.topFirst_mem
  topSecond_mem := deletion.pullbackPort_mem_topPortsAt presentation.topSecond_mem
  bottomFirst_ne_second := by
    intro heq
    exact presentation.bottomFirst_ne_second
      (deletion.portEquiv.symm.injective (Subtype.ext heq))
  topFirst_ne_second := by
    intro heq
    exact presentation.topFirst_ne_second
      (deletion.portEquiv.symm.injective (Subtype.ext heq))
  first_serial := deletion.pullbackPort_serialPair presentation.first_serial
  second_serial := deletion.pullbackPort_serialPair presentation.second_serial
  bottom_exhaustive := by
    intro port hport
    rcases (source.incidence.mem_bottomPortsAt _ _).mp hport with ⟨hatom, hside⟩
    let retained : RetainedODeletionPort deletion.site :=
      ⟨port, fun hdeleted ↦ (deletion.atomEquiv.symm atom).2
        (hatom.symm.trans hdeleted)⟩
    have hatomRetained :
        (⟨source.incidence.portAtom retained.1, retained.2⟩ :
          RetainedODeletionAtom deletion.site) = deletion.atomEquiv.symm atom :=
      Subtype.ext hatom
    have htarget : deletion.portEquiv retained ∈ target.incidence.bottomPortsAt atom := by
      apply (target.incidence.mem_bottomPortsAt _ _).mpr
      constructor
      · rw [deletion.portAtom_map retained, hatomRetained, Equiv.apply_symm_apply]
      · exact (deletion.portSide_map retained).trans hside
    rcases presentation.bottom_exhaustive (deletion.portEquiv retained) htarget with h | h
    · left
      have hsource := congrArg
        (fun q : target.incidence.Port ↦ (deletion.portEquiv.symm q).1) h
      simpa only [Equiv.symm_apply_apply] using hsource
    · right
      have hsource := congrArg
        (fun q : target.incidence.Port ↦ (deletion.portEquiv.symm q).1) h
      simpa only [Equiv.symm_apply_apply] using hsource
  top_exhaustive := by
    intro port hport
    rcases (source.incidence.mem_topPortsAt _ _).mp hport with ⟨hatom, hside⟩
    let retained : RetainedODeletionPort deletion.site :=
      ⟨port, fun hdeleted ↦ (deletion.atomEquiv.symm atom).2
        (hatom.symm.trans hdeleted)⟩
    have hatomRetained :
        (⟨source.incidence.portAtom retained.1, retained.2⟩ :
          RetainedODeletionAtom deletion.site) = deletion.atomEquiv.symm atom :=
      Subtype.ext hatom
    have htarget : deletion.portEquiv retained ∈ target.incidence.topPortsAt atom := by
      apply (target.incidence.mem_topPortsAt _ _).mpr
      constructor
      · rw [deletion.portAtom_map retained, hatomRetained, Equiv.apply_symm_apply]
      · exact (deletion.portSide_map retained).trans hside
    rcases presentation.top_exhaustive (deletion.portEquiv retained) htarget with h | h
    · left
      have hsource := congrArg
        (fun q : target.incidence.Port ↦ (deletion.portEquiv.symm q).1) h
      simpa only [Equiv.symm_apply_apply] using hsource
    · right
      have hsource := congrArg
        (fun q : target.incidence.Port ↦ (deletion.portEquiv.symm q).1) h
      simpa only [Equiv.symm_apply_apply] using hsource

@[simp]
theorem pullbackDefinition73AtomBranchPresentation_bottomFirst
    {atom : target.incidence.Atom}
    (presentation : target.incidence.Definition73AtomBranchPresentation atom) :
    (deletion.pullbackDefinition73AtomBranchPresentation presentation).bottomFirst =
      (deletion.portEquiv.symm presentation.bottomFirst).1 := rfl

@[simp]
theorem pullbackDefinition73AtomBranchPresentation_bottomSecond
    {atom : target.incidence.Atom}
    (presentation : target.incidence.Definition73AtomBranchPresentation atom) :
    (deletion.pullbackDefinition73AtomBranchPresentation presentation).bottomSecond =
      (deletion.portEquiv.symm presentation.bottomSecond).1 := rfl

@[simp]
theorem pullbackDefinition73AtomBranchPresentation_topFirst
    {atom : target.incidence.Atom}
    (presentation : target.incidence.Definition73AtomBranchPresentation atom) :
    (deletion.pullbackDefinition73AtomBranchPresentation presentation).topFirst =
      (deletion.portEquiv.symm presentation.topFirst).1 := rfl

@[simp]
theorem pullbackDefinition73AtomBranchPresentation_topSecond
    {atom : target.incidence.Atom}
    (presentation : target.incidence.Definition73AtomBranchPresentation atom) :
    (deletion.pullbackDefinition73AtomBranchPresentation presentation).topSecond =
      (deletion.portEquiv.symm presentation.topSecond).1 := rfl

end ODeletion

end

end Boltzmann.Molecule
