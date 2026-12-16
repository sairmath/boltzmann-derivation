module

public import Boltzmann.Molecule.Isomorphism
public import Boltzmann.Molecule.DeletedClusterGraph

/-! An incidence equivalence fixes the ports and all full edge forms. This
is a construction used by the physical reduction uniqueness proof. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.Molecule
noncomputable section
open Classical

private def incidencePortMap {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (edges : source.incidence.Edge ≃ target.incidence.Edge)
    (incident : ∀ atom edge side,
      source.incidence.EdgeAtAtomOnSide atom side edge ↔
      target.incidence.EdgeAtAtomOnSide (atoms atom) side (edges edge))
    (port : source.incidence.Port) : target.incidence.Port :=
  Classical.choose ((target.incidence.edgeAtAtomOnSide_iff _ _ _).mp
    ((incident _ _ _).mp ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨port, rfl, rfl, rfl⟩)))

private theorem incidencePortMap_spec {source target : MoleculeData}
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (edges : source.incidence.Edge ≃ target.incidence.Edge)
    (incident : ∀ atom edge side,
      source.incidence.EdgeAtAtomOnSide atom side edge ↔
      target.incidence.EdgeAtAtomOnSide (atoms atom) side (edges edge))
    (port : source.incidence.Port) :
    target.incidence.portAtom (incidencePortMap atoms edges incident port) =
        atoms (source.incidence.portAtom port) ∧
    target.incidence.portSide (incidencePortMap atoms edges incident port) =
        source.incidence.portSide port ∧
    target.incidence.portEdge (incidencePortMap atoms edges incident port) =
        edges (source.incidence.portEdge port) :=
  Classical.choose_spec ((target.incidence.edgeAtAtomOnSide_iff _ _ _).mp
    ((incident _ _ _).mp ((source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨port, rfl, rfl, rfl⟩)))

private def incidencePortEquiv {source target : MoleculeData}
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (edges : source.incidence.Edge ≃ target.incidence.Edge)
    (incident : ∀ atom edge side,
      source.incidence.EdgeAtAtomOnSide atom side edge ↔
      target.incidence.EdgeAtAtomOnSide (atoms atom) side (edges edge)) :
    source.incidence.Port ≃ target.incidence.Port := by
  apply Equiv.ofBijective (incidencePortMap atoms edges incident)
  constructor
  · intro first second equal
    have firstSpec := incidencePortMap_spec atoms edges incident first
    have secondSpec := incidencePortMap_spec atoms edges incident second
    apply sourceWF.linePathWellFormed.eq_port_of_same_edge_on_side
      (edges.injective (firstSpec.2.2.symm.trans ((congrArg target.incidence.portEdge equal).trans
        secondSpec.2.2))) rfl
    exact secondSpec.2.1.symm.trans ((congrArg target.incidence.portSide equal).symm.trans
      firstSpec.2.1)
  · intro port
    have hinc : source.incidence.EdgeAtAtomOnSide
        (atoms.symm (target.incidence.portAtom port)) (target.incidence.portSide port)
        (edges.symm (target.incidence.portEdge port)) := by
      apply (incident _ _ _).mpr
      simp only [Equiv.apply_symm_apply]
      exact (target.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩
    obtain ⟨preimage, _, side, edge⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp hinc
    refine ⟨preimage, ?_⟩
    have spec := incidencePortMap_spec atoms edges incident preimage
    apply targetWF.linePathWellFormed.eq_port_of_same_edge_on_side
      (spec.2.2.trans (by simp only [edge, Equiv.apply_symm_apply]))
      (spec.2.1.trans side) rfl

/-- Exact atom/edge incidence and line ownership reconstruct a raw incidence
isomorphism for full molecules with no links. Port identities are recovered
uniquely from their original edge and temporal side; full edge forms are
recovered from their port valences. -/
def fullRawIncidenceIsoOfIncidence {source target : MoleculeData}
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (sourceFull : source.IsFull) (targetFull : target.IsFull)
    (sourceNoLinks : source.incidence.linkCount = 0)
    (targetNoLinks : target.incidence.linkCount = 0)
    (atoms : source.incidence.Atom ≃ target.incidence.Atom)
    (edges : source.incidence.Edge ≃ target.incidence.Edge)
    (lines : source.incidence.Line ≃ target.incidence.Line)
    (kinds : ∀ atom, target.incidence.atomKind (atoms atom) = source.incidence.atomKind atom)
    (owners : ∀ edge, target.incidence.lineOfEdge (edges edge) =
      lines (source.incidence.lineOfEdge edge))
    (incident : ∀ atom edge side,
      source.incidence.EdgeAtAtomOnSide atom side edge ↔
      target.incidence.EdgeAtAtomOnSide (atoms atom) side (edges edge)) :
    RawIncidenceIso source.incidence target.incidence := by
  let ports := incidencePortEquiv sourceWF targetWF atoms edges incident
  have spec := incidencePortMap_spec atoms edges incident
  have counts (edge : source.incidence.Edge) :
      (source.incidence.portsOfEdge edge).card =
        (target.incidence.portsOfEdge (edges edge)).card := by
    apply Finset.card_equiv ports
    intro port
    simp only [RawIncidence.mem_portsOfEdge]
    change _ ↔ target.incidence.portEdge (incidencePortMap atoms edges incident port) = _
    rw [(spec port).2.2, Equiv.apply_eq_iff_eq]
  have forms (edge : source.incidence.Edge) :
      target.incidence.edgeForm (edges edge) = source.incidence.edgeForm edge := by
    have count := counts edge
    have sourceFixed := (source.incidence.isFull_iff_no_fixedEnd.mp sourceFull) edge
    have targetFixed := (target.incidence.isFull_iff_no_fixedEnd.mp targetFull) (edges edge)
    cases sourceForm : source.incidence.edgeForm edge with
    | bond =>
      rw [sourceWF.bondsHaveTwoPorts edge sourceForm] at count
      cases targetForm : target.incidence.edgeForm (edges edge) with
      | bond => rfl
      | nonemptyEnd status =>
        rw [targetWF.nonemptyEndsHaveOnePort _ status targetForm] at count
        omega
      | emptyEnd =>
        rw [targetWF.emptyEndsHaveNoPorts _ targetForm] at count
        omega
    | nonemptyEnd sourceStatus =>
      rw [sourceWF.nonemptyEndsHaveOnePort edge sourceStatus sourceForm] at count
      cases sourceStatus with
      | fixed => exact (sourceFixed sourceForm).elim
      | free =>
        cases targetForm : target.incidence.edgeForm (edges edge) with
        | bond =>
          rw [targetWF.bondsHaveTwoPorts _ targetForm] at count
          omega
        | emptyEnd =>
          rw [targetWF.emptyEndsHaveNoPorts _ targetForm] at count
          omega
        | nonemptyEnd targetStatus =>
          cases targetStatus with
          | free => rfl
          | fixed => exact (targetFixed targetForm).elim
    | emptyEnd =>
      rw [sourceWF.emptyEndsHaveNoPorts edge sourceForm] at count
      cases targetForm : target.incidence.edgeForm (edges edge) with
      | bond =>
        rw [targetWF.bondsHaveTwoPorts _ targetForm] at count
        omega
      | nonemptyEnd status =>
        rw [targetWF.nonemptyEndsHaveOnePort _ status targetForm] at count
        omega
      | emptyEnd => rfl
  let links : source.incidence.Link ≃ target.incidence.Link :=
    Identity.equivFin.trans ((finCongr (sourceNoLinks.trans targetNoLinks.symm)).trans
      Identity.equivFin.symm)
  exact ⟨atoms, edges, ports, lines, links, kinds, forms,
    fun port => (spec port).2.2, fun port => (spec port).1,
    fun port => (spec port).2.1, owners⟩
end
end Boltzmann.Molecule
