module

public import Boltzmann.Molecule.Cutting.ToyCutOperationPorts
public import Boltzmann.Molecule.Cutting.ToyFreePieceGraph

/-!
# Actual cut outputs have the original induced atom bond graphs

Every map below follows the existing original-atom decoder. The port-copy
identities prove both directions of the parent relation on either actual
output side. The new serial-component line carrier is retained, and native
bond-component equivalences are constructed from graph reachability before
any cardinality statement is derived.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
namespace MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem parent_iff_ports (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (a b : M.Atom) :
    M.Parent a b ↔ ∃ p q : M.Port,
      M.portAtom p = a ∧ M.portSide p = .bottom ∧
      M.portAtom q = b ∧ M.portSide q = .top ∧ M.portEdge p = M.portEdge q := by
  constructor
  · rintro ⟨e, _, hp, hq⟩
    obtain ⟨p, hpa, hps, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hp
    obtain ⟨q, hqa, hqs, hqe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hq
    exact ⟨p, q, hpa, hps, hqa, hqs, hpe.trans hqe.symm⟩
  · rintro ⟨p, q, hpa, hps, hqa, hqs, he⟩
    exact ⟨M.portEdge p, M.parentVia_of_edgeAtAtomOnSide hpath
      ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, hps, rfl⟩)
      ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqa, hqs, he.symm⟩)⟩

/-- Two actual output ports share an edge exactly when their original
ports do. Both ports lie on the same literal output side. -/
theorem toyCutOutput_portEdge_eq_iff (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (p q : (data.toyCutOutput hdata A side).incidence.Port) :
    (data.toyCutOutput hdata A side).incidence.portEdge p =
      (data.toyCutOutput hdata A side).incidence.portEdge q ↔
    data.incidence.portEdge (data.toyCutOutputPorts hdata A side p).val =
      data.incidence.portEdge (data.toyCutOutputPorts hdata A side q).val := by
  constructor
  · intro he
    have hp := (data.toyCutOutput_port_incidence hdata A side p).2.2
    have hq := (data.toyCutOutput_port_incidence hdata A side q).2.2
    exact hp.symm.trans ((congrArg (data.toyCutOutputEdgeOriginal hdata A side) he).trans hq)
  · intro he
    apply (data.incidence.toyCutOutputEdgeEquiv A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side).injective
    apply Subtype.ext
    rw [(data.incidence.toyCutOutput_port_incidence A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side p).2.2,
      (data.incidence.toyCutOutput_port_incidence A (data.toyCutLayers hdata A)
      (data.toyCutLinks hdata A) (data.toyCutData_wellFormed hdata A) side q).2.2]
    apply (data.incidence.toyCutRaw_portEdge_eq_iff A _ _).mpr
    exact ⟨he, (data.toyCutOutputPorts hdata A side p).property.trans
      (data.toyCutOutputPorts hdata A side q).property.symm⟩

/-- Parent relations in either actual cut output are exactly the original
parent relations between the explicitly decoded retained atoms. -/
theorem toyCutOutput_parent (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (a b : (data.toyCutOutput hdata A side).incidence.Atom) :
    (data.toyCutOutput hdata A side).incidence.Parent a b ↔
      data.incidence.Parent (data.toyCutOutputAtoms hdata A side a).val
        (data.toyCutOutputAtoms hdata A side b).val := by
  let output := data.toyCutOutput hdata A side
  let atoms := data.toyCutOutputAtoms hdata A side
  let ports := data.toyCutOutputPorts hdata A side
  rw [parent_iff_ports output.incidence (data.toyCutOutput_wellFormed hdata A side).linePathWellFormed,
    parent_iff_ports data.incidence hdata.linePathWellFormed]
  constructor
  · rintro ⟨p, q, hpa, hps, hqa, hqs, he⟩
    have hp := data.toyCutOutput_port_incidence hdata A side p
    have hq := data.toyCutOutput_port_incidence hdata A side q
    exact ⟨(ports p).val, (ports q).val,
      hp.1.symm.trans (congrArg (fun a => (atoms a).val) hpa), hp.2.1.symm.trans hps,
      hq.1.symm.trans (congrArg (fun a => (atoms a).val) hqa), hq.2.1.symm.trans hqs,
      (data.toyCutOutput_portEdge_eq_iff hdata A side p q).mp he⟩
  · rintro ⟨p, q, hpa, hps, hqa, hqs, he⟩
    let p' := ports.symm ⟨p, by rw [hpa]; exact (atoms a).property⟩
    let q' := ports.symm ⟨q, by rw [hqa]; exact (atoms b).property⟩
    have hpd : (ports p').val = p := congrArg Subtype.val (ports.apply_symm_apply _)
    have hqd : (ports q').val = q := congrArg Subtype.val (ports.apply_symm_apply _)
    have hp := data.toyCutOutput_port_incidence hdata A side p'
    have hq := data.toyCutOutput_port_incidence hdata A side q'
    change (atoms (output.incidence.portAtom p')).val = _ ∧ _ ∧ _ at hp
    change (atoms (output.incidence.portAtom q')).val = _ ∧ _ ∧ _ at hq
    refine ⟨p', q', atoms.injective (Subtype.ext ?_), ?_,
      atoms.injective (Subtype.ext ?_), ?_, ?_⟩
    · exact hp.1.trans ((congrArg data.incidence.portAtom hpd).trans hpa)
    · exact hp.2.1.trans ((congrArg data.incidence.portSide hpd).trans hps)
    · exact hq.1.trans ((congrArg data.incidence.portAtom hqd).trans hqa)
    · exact hq.2.1.trans ((congrArg data.incidence.portSide hqd).trans hqs)
    · apply (data.toyCutOutput_portEdge_eq_iff hdata A side p' q').mpr
      exact (congrArg data.incidence.portEdge hpd).trans
        (he.trans (congrArg data.incidence.portEdge hqd).symm)

/-- The original-atom decoder gives the exact graph vertex map on either
actual output side, including its explicit inverse. -/
def toyCutOutput_graphAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutOutput hdata A side).incidence.AtomIn Finset.univ ≃
      data.incidence.AtomIn (Finset.univ.filter fun a => decide (a ∈ A) = side) :=
  (Equiv.subtypeUnivEquiv (fun a => Finset.mem_univ a)).trans
    ((data.toyCutOutputAtoms hdata A side).trans
      (Equiv.subtypeEquivRight fun _ => by simp))

/-- The vertex map is the existing actual original-atom decoder. -/
theorem toyCutOutput_graphAtoms_decode (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (a : (data.toyCutOutput hdata A side).incidence.AtomIn Finset.univ) :
    (data.toyCutOutput_graphAtoms hdata A side a).val =
      (data.toyCutOutputAtoms hdata A side a.val).val := rfl

/-- The actual output atom graph is the original graph induced on its side. -/
def toyCutOutput_bondGraphIso (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutOutput hdata A side).incidence.bondSimpleGraph Finset.univ ≃g
      data.incidence.bondSimpleGraph (Finset.univ.filter fun a => decide (a ∈ A) = side) where
  toEquiv := data.toyCutOutput_graphAtoms hdata A side
  map_rel_iff' := by
    intro a b
    rw [RawIncidence.bondSimpleGraph_adj, RawIncidence.bondSimpleGraph_adj,
      (data.toyCutOutput_graphAtoms hdata A side).injective.ne_iff]
    change (a ≠ b ∧ (data.incidence.Parent _ _ ∨ data.incidence.Parent _ _)) ↔ _
    simp only [data.toyCutOutput_graphAtoms_decode]
    rw [← data.toyCutOutput_parent hdata A side, ← data.toyCutOutput_parent hdata A side]
    rfl

/-- The composed two-cut decoder preserves parent relations on both
actual second sides, passing through the saved first fixed remainder. -/
theorem toyCutSecondOutput_parent (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (side : Bool)
    (a b : (data.toyCutSecondOutput hdata A B side).incidence.Atom) :
    (data.toyCutSecondOutput hdata A B side).incidence.Parent a b ↔
      data.incidence.Parent (data.toyCutSecondOutputAtoms hdata A B side a).val
        (data.toyCutSecondOutputAtoms hdata A B side b).val := by
  rw [(data.toyCutOutput hdata A false).toyCutOutput_parent
    (data.toyCutOutput_wellFormed hdata A false)
    (data.toyCutRemainingSelection hdata A B) side, data.toyCutOutput_parent hdata A false]
  rfl

/-- For disjoint cuts, the second free graph's vertices are exactly the
original second selection, using the actual two-cut atom equivalence. -/
def toyCutSecondFree_graphAtoms (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.AtomIn Finset.univ ≃
      data.incidence.AtomIn B :=
  (Equiv.subtypeUnivEquiv (fun a => Finset.mem_univ a)).trans
    (data.toyCutSecondFreeAtoms_of_disjoint hdata A B hdis)

/-- The second free vertex map keeps the original two-cut decoded identity. -/
theorem toyCutSecondFree_graphAtoms_decode (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (hdis : Disjoint A B)
    (a : (data.toyCutSecondOutput hdata A B true).incidence.AtomIn Finset.univ) :
    (data.toyCutSecondFree_graphAtoms hdata A B hdis a).val =
      (data.toyCutSecondOutputAtoms hdata A B true a.val).val := rfl

/-- The second free output has exactly the original second selection's
induced graph, rather than an isomorphism manufactured from counts. -/
def toyCutSecondFree_bondGraphIso (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.bondSimpleGraph Finset.univ ≃g
      data.incidence.bondSimpleGraph B where
  toEquiv := data.toyCutSecondFree_graphAtoms hdata A B hdis
  map_rel_iff' := by
    intro a b
    rw [RawIncidence.bondSimpleGraph_adj, RawIncidence.bondSimpleGraph_adj,
      (data.toyCutSecondFree_graphAtoms hdata A B hdis).injective.ne_iff]
    change (a ≠ b ∧ (data.incidence.Parent _ _ ∨ data.incidence.Parent _ _)) ↔ _
    simp only [data.toyCutSecondFree_graphAtoms_decode]
    rw [← data.toyCutSecondOutput_parent hdata A B true,
      ← data.toyCutSecondOutput_parent hdata A B true]
    rfl

private def components_of_graphIso {M N : RawIncidence}
    {A : Finset M.Atom} {B : Finset N.Atom}
    (iso : M.bondSimpleGraph A ≃g N.bondSimpleGraph B) :
    M.BondComponent A ≃ N.BondComponent B :=
  Quotient.congr iso.toEquiv (by
    intro a b
    change M.SameBondComponentWithin A a b ↔ N.SameBondComponentWithin B (iso a) (iso b)
    rw [← M.bondSimpleGraph_reachable_iff, ← N.bondSimpleGraph_reachable_iff]
    exact SimpleGraph.Iso.reachable_iff.symm)

/-- The native atom-component quotient follows the actual side graph
isomorphism, and therefore also retains isolated atoms. -/
def toyCutOutput_bondComponentEquiv (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutOutput hdata A side).incidence.BondComponent Finset.univ ≃
      data.incidence.BondComponent (Finset.univ.filter fun a => decide (a ∈ A) = side) :=
  components_of_graphIso (data.toyCutOutput_bondGraphIso hdata A side)

/-- On a named component, the quotient map is exactly the decoded original atom. -/
theorem toyCutOutput_bondComponentEquiv_atom (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool)
    (a : (data.toyCutOutput hdata A side).incidence.AtomIn Finset.univ) :
    data.toyCutOutput_bondComponentEquiv hdata A side
      ((data.toyCutOutput hdata A side).incidence.atomBondComponent Finset.univ a) =
      data.incidence.atomBondComponent (Finset.univ.filter fun a => decide (a ∈ A) = side)
        (data.toyCutOutput_graphAtoms hdata A side a) := rfl

/-- The component number equality is derived from the actual component map. -/
theorem toyCutOutput_bondComponentNumber (data : MoleculeData) (hdata : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) :
    (data.toyCutOutput hdata A side).incidence.bondComponentNumber Finset.univ =
      data.incidence.bondComponentNumber (Finset.univ.filter fun a => decide (a ∈ A) = side) :=
  Fintype.card_congr (data.toyCutOutput_bondComponentEquiv hdata A side)

/-- The native components of a disjoint second free output are exactly
those of the original second selection. -/
def toyCutSecondFree_bondComponentEquiv (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.BondComponent Finset.univ ≃
      data.incidence.BondComponent B :=
  components_of_graphIso (data.toyCutSecondFree_bondGraphIso hdata A B hdis)

/-- The second free component map follows the original composed atom decoder. -/
theorem toyCutSecondFree_bondComponentEquiv_atom (data : MoleculeData)
    (hdata : data.WellFormed) (A B : Finset data.incidence.Atom) (hdis : Disjoint A B)
    (a : (data.toyCutSecondOutput hdata A B true).incidence.AtomIn Finset.univ) :
    data.toyCutSecondFree_bondComponentEquiv hdata A B hdis
      ((data.toyCutSecondOutput hdata A B true).incidence.atomBondComponent Finset.univ a) =
      data.incidence.atomBondComponent B (data.toyCutSecondFree_graphAtoms hdata A B hdis a) := rfl

/-- The exact second free component count follows from its named quotient map. -/
theorem toyCutSecondFree_bondComponentNumber (data : MoleculeData) (hdata : data.WellFormed)
    (A B : Finset data.incidence.Atom) (hdis : Disjoint A B) :
    (data.toyCutSecondOutput hdata A B true).incidence.bondComponentNumber Finset.univ =
      data.incidence.bondComponentNumber B :=
  Fintype.card_congr (data.toyCutSecondFree_bondComponentEquiv hdata A B hdis)

end
end MoleculeData
end Boltzmann.Molecule
