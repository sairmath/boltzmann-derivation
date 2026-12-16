module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutCarriers
public import Boltzmann.Molecule.Definition814TerminalFreeFixedEndsAreTop

/-!
# Actual free fixed-end singleton for the outgoing original orientation

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the outgoing j=3/j=4 carrier prerequisite for (9.26).

The ORIGINAL fixed ends are F.bottom0 and G.bottom1. Selecting F leaves
exactly its inherited bottom0 fixed in the actual free output. Every
actual free fixed edge is decoded through the proved inherited/new carrier
decomposition; new copies are excluded by their actual nonfree allocation,
and the inherited G bottom is excluded by its literal unselected port.
The output presentation is the existing same-port construction.

No fixed flag is changed, and no output fixed-end shape is assumed.
Arbitrary original C/O kinds and empty spectators are retained. Neither
two-atom exhaustion, a bond hypothesis, fullness nor no-empty is needed.
This is an exact carrier theorem, not a source or measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingActualFreeFixedEnd

open Classical
open RawIncidence.OvSegment
open GeneralCutRaw GeneralCutLinePath GeneralCutFixedData GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open TerminalFreeFixedEndsAreTop

noncomputable section

/-- Actual free fixed ends are precisely the literal inherited F.bottom0
when the other ORIGINAL fixed end is G.bottom1. Empty edges are excluded
by fixed edge form, not removed from the complete output carrier. -/
theorem free_output_fixed_iff_bottom_zero
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (atom : (generalCutOutputData data wellFormed {F} true).incidence.Atom)
    (edge : (generalCutOutputData data wellFormed {F} true).incidence.Edge) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let presentation := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations atom
    edge ∈ (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges ↔
      edge = presentation.bottomEdgeAtSlot 0 := by
  let hp := wellFormed.linePathWellFormed
  let ha := wellFormed.parentAcyclic
  let restriction := generalCutOutputRealization data wellFormed {F} true
  let originalAtom := (generalCutOutputAtomEquiv data wellFormed {F} true atom).val
  have originalAtom_eq : originalAtom = F :=
    Finset.mem_singleton.mp (of_decide_eq_true
      (generalCutOutputAtomEquiv data wellFormed {F} true atom).property)
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp ha {F} presentations
  let presentation := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations atom
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let named := generalCutEdgeNaming hp ha {F}
    (Sum.inl (originalFixedUntouched hp {F} firstFixed))
  have originalForm : data.incidence.edgeForm firstFixed.val = .nonemptyEnd .fixed :=
    (data.incidence.mem_fixedEndEdges _).mp firstFixed.property
  have first_nonbond : data.incidence.edgeForm
      (data.incidence.portEdge (presentations F).bottomFirst) ≠ .bond := by
    change data.incidence.edgeForm firstFixed.val ≠ .bond
    rw [originalForm]
    simp
  have bottom_decode :
      (generalCutOutputEdgeEquiv data wellFormed {F} true
        (presentation.bottomEdgeAtSlot 0)).val = named := by
    let original := wholePresentations originalAtom
    let target := restriction.targetAtomBranchPresentation (atom := atom) original
    have mapped := restriction.portEdge_map
      (restriction.portEquiv.symm target.bottomFirst)
    have inverse := congrArg (fun wholeEdge => (restriction.edgeEquiv.symm wholeEdge).val) mapped
    have inverseEdge :
        (restriction.edgeEquiv.symm
          ((generalCutOutputData data wellFormed {F} true).incidence.portEdge
            target.bottomFirst)).val =
          (generalCutData data wellFormed {F}).incidence.portEdge
            (restriction.portEquiv.symm target.bottomFirst).val := by
      simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply,
        ComponentRestrictionPort.edge] using inverse
    have direct := restriction.targetAtomBranchPresentation_source_direct (atom := atom) original
    have decoded := inverseEdge.trans
      (congrArg (generalCutData data wellFormed {F}).incidence.portEdge direct.1)
    change (generalCutOutputEdgeEquiv data wellFormed {F} true
      (presentation.bottomEdgeAtSlot 0)).val =
        (generalCutRaw hp ha {F}).portEdge (presentations originalAtom).bottomFirst at decoded
    rw [originalAtom_eq] at decoded
    exact decoded.trans (generalCutRaw_inherited_portEdge hp ha {F}
      (presentations F).bottomFirst first_nonbond)
  have namedForm : (generalCutData data wellFormed {F}).incidence.edgeForm named =
      .nonemptyEnd .fixed :=
    (generalCutRaw_untouched_edgeForm hp ha {F}
      (originalFixedUntouched hp {F} firstFixed)).trans originalForm
  have bottomFixed : presentation.bottomEdgeAtSlot 0 ∈
      (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges := by
    apply ((generalCutOutputData data wellFormed {F} true).incidence.mem_fixedEndEdges _).mpr
    rw [← generalCutOutputEdgeEquiv_edgeForm data wellFormed {F} true,
      bottom_decode]
    exact namedForm
  change edge ∈ (generalCutOutputData data wellFormed {F} true).incidence.fixedEndEdges ↔
    edge = presentation.bottomEdgeAtSlot 0
  constructor
  · intro fixed
    let wholeEdge := (generalCutOutputEdgeEquiv data wellFormed {F} true edge).val
    have wholeFixed : wholeEdge ∈ (generalCutData data wellFormed {F}).incidence.fixedEndEdges :=
      (generalCutOutputEdgeEquiv_fixed_iff data wellFormed {F} true edge).mp fixed
    have wholeFree : GeneralCutEdgeFree data wellFormed {F} wholeEdge :=
      of_decide_eq_true (generalCutOutputEdgeEquiv_allocation data wellFormed {F} true edge)
    obtain ⟨original, inherited⟩ := generalCut_free_fixed_inherited
      data wellFormed {F} wholeEdge wholeFixed wholeFree
    rcases (fixed_shape original.val).mp original.property with first | second
    · have same : original = firstFixed := Subtype.ext first
      rw [same] at inherited
      apply (generalCutOutputEdgeEquiv data wellFormed {F} true).injective
      apply Subtype.ext
      exact inherited.symm.trans bottom_decode.symm
    · let port := (presentations G).bottomPortAtSlot 1
      have originalIncident : data.incidence.portEdge port = original.val := second.symm
      have wholeIncident : (generalCutData data wellFormed {F}).incidence.portEdge port =
          wholeEdge := by
        rw [← inherited]
        exact (generalCutRaw_untouched_fiber hp ha {F}
          (originalFixedUntouched hp {F} original) port).mpr originalIncident
      have selected := wholeFree port wholeIncident
      have owner := ((data.incidence.mem_bottomPortsAt G port).mp
        ((presentations G).bottomPortAtSlot_mem 1)).1
      rw [owner] at selected
      exact False.elim (different (Finset.mem_singleton.mp selected).symm)
  · rintro rfl
    exact bottomFixed

end

end Boltzmann.Molecule.OutgoingActualFreeFixedEnd
