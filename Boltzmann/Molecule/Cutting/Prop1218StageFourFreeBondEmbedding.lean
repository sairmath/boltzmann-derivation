module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreeBondPorts

/-!
# Literal bond embedding of the actual Stage 4 free complement

Each native bond is read at its actual bottom port. Its decoded original
edge is a bond with exactly the decoded native endpoints. Two native bonds
with the same original edge have the same original bottom port, hence the
same native port and native edge. Parallel edge identities are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- The actual free-output bond carrier embeds into the original bond
carrier with both oriented endpoints and the literal decoded edge retained. -/
theorem p1218_stageFour_free_bond_embedding
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {e : data.incidence.BondEdge}
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e}) :
    let free := generalCutOutputData data wf Aᶜ true
    let wfFree := generalCutOutputData_wellFormed data wf Aᶜ true
    let native := wfFree.linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let ports := generalCutOutputPortEquiv data wf Aᶜ true
    ∃ bonds : free.incidence.BondEdge ↪ data.incidence.BondEdge,
      (∀ b, (atoms (native.parentAtom b)).val = hbond.parentAtom (bonds b)) ∧
      (∀ b, (atoms (native.childAtom b)).val = hbond.childAtom (bonds b)) ∧
      (∀ b, (bonds b).val =
        data.incidence.portEdge (ports (native.portOnSide b .bottom)).val) := by
  classical
  intro free wfFree native atoms ports
  let M := data.incidence
  obtain ⟨_, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Aᶜ true
  have portFacts (b : free.incidence.BondEdge) :
      M.portEdge (ports (native.portOnSide b .bottom)).val =
        M.portEdge (ports (native.portOnSide b .top)).val ∧
      M.edgeForm (M.portEdge (ports (native.portOnSide b .bottom)).val) = .bond := by
    apply p1218_stageFour_free_bond_original_ports data wf A boundary
    · rw [native.portEdge_portOnSide]
      exact b.property
    · rw [native.portEdge_portOnSide, native.portEdge_portOnSide]
    · exact native.portSide_portOnSide b .bottom
    · exact native.portSide_portOnSide b .top
  let original : free.incidence.BondEdge → M.BondEdge := fun b =>
    ⟨M.portEdge (ports (native.portOnSide b .bottom)).val, (portFacts b).2⟩
  have originalBottom (b : free.incidence.BondEdge) :
      M.portSide (ports (native.portOnSide b .bottom)).val = .bottom :=
    (sides _).symm.trans (native.portSide_portOnSide b .bottom)
  have originalTop (b : free.incidence.BondEdge) :
      M.portSide (ports (native.portOnSide b .top)).val = .top :=
    (sides _).symm.trans (native.portSide_portOnSide b .top)
  have via (b : free.incidence.BondEdge) : M.ParentVia (original b).val
      (atoms (native.parentAtom b)).val (atoms (native.childAtom b)).val := by
    refine ⟨(original b).property, ?_, ?_⟩
    · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨(ports (native.portOnSide b .bottom)).val,
        owner _, originalBottom b, rfl⟩
    · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
      exact ⟨(ports (native.portOnSide b .top)).val,
        owner _, originalTop b, (portFacts b).1.symm⟩
  have injective : Function.Injective original := by
    intro b c equal
    have sameEdge : M.portEdge (ports (native.portOnSide b .bottom)).val =
        M.portEdge (ports (native.portOnSide c .bottom)).val := congrArg Subtype.val equal
    have samePort : (ports (native.portOnSide b .bottom)).val =
        (ports (native.portOnSide c .bottom)).val :=
      (hbond.eq_portOnSide (original b) .bottom rfl (originalBottom b)).trans
        (hbond.eq_portOnSide (original b) .bottom sameEdge.symm (originalBottom c)).symm
    have nativePort := ports.injective (Subtype.ext samePort)
    apply Subtype.ext
    exact (native.portEdge_portOnSide b .bottom).symm.trans
      ((congrArg free.incidence.portEdge nativePort).trans (native.portEdge_portOnSide c .bottom))
  exact ⟨⟨original, injective⟩, fun b => hbond.eq_parentAtom_of_parentVia (via b),
    fun b => hbond.eq_childAtom_of_parentVia (via b), fun _ => rfl⟩

end Boltzmann.Molecule.RawIncidence
