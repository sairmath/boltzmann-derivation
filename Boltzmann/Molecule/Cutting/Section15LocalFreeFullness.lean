module

public import Boltzmann.Molecule.Cutting.ToyCutLayerPortBounds

/-!
# Exact local fullness of an actual free cut

Locked source: arXiv:2408.07818v3, Definition 3.2 and the free cut of the
top layer on printed page 178. A free cut changes crossing bonds to free
ends; it does not change a fixed end already incident to a selected atom.
Consequently the actual free output is full precisely when the selected
atoms have no original fixed end. Neither ambient fullness nor a modified
edge-form carrier is assumed. This criterion does not reduce every
non-full input of Proposition 15.1 to the full case.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- An actual free-output port is fixed exactly when its literal original
port was fixed. The edge and port decoders are those of the genuine cut. -/
theorem section15FreeOutput_port_fixed_iff (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (p : (data.toyCutOutput wf A true).incidence.Port) :
    (data.toyCutOutput wf A true).incidence.edgeForm
        ((data.toyCutOutput wf A true).incidence.portEdge p) = .nonemptyEnd .fixed ↔
      data.incidence.edgeForm
        (data.incidence.portEdge (data.toyCutOutputPorts wf A true p).val) =
          .nonemptyEnd .fixed := by
  rw [data.toyCutOutput_port_edgeForm wf A true p]
  simp only [↓reduceIte]
  split_ifs with crosses
  · have bond := data.incidence.toyCutCrosses_form_bond A wf.linePathWellFormed crosses
    simp [bond]
  · rfl

/-- Fullness of the literal free output is a local condition on the
original selected ports, not fullness of an artificially retagged input. -/
theorem section15FreeOutput_full_iff (data : MoleculeData)
    (wf : data.WellFormed) (A : Finset data.incidence.Atom) :
    (data.toyCutOutput wf A true).incidence.IsFull ↔
      ∀ p : data.incidence.Port, data.incidence.portAtom p ∈ A →
        data.incidence.edgeForm (data.incidence.portEdge p) ≠ .nonemptyEnd .fixed := by
  classical
  constructor
  · intro full p member fixed
    let q := (data.toyCutOutputPorts wf A true).symm ⟨p, by simpa using member⟩
    apply (data.toyCutOutput wf A true).incidence.isFull_iff_no_fixedEnd.mp full
      ((data.toyCutOutput wf A true).incidence.portEdge q)
    apply (data.section15FreeOutput_port_fixed_iff wf A q).mpr
    simpa only [q, Equiv.apply_symm_apply] using fixed
  · intro noFixed
    apply (data.toyCutOutput wf A true).incidence.isFull_iff_no_fixedEnd.mpr
    intro edge fixed
    have arity := (data.toyCutOutput_wellFormed wf A true).nonemptyEndsHaveOnePort
      edge .fixed fixed
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 <
      ((data.toyCutOutput wf A true).incidence.portsOfEdge edge).card)
    have pe := ((data.toyCutOutput wf A true).incidence.mem_portsOfEdge edge p).mp hp
    have original := (data.section15FreeOutput_port_fixed_iff wf A p).mp (pe ▸ fixed)
    exact noFixed _ (by simpa using (data.toyCutOutputPorts wf A true p).property) original

/-- Cutting the whole atom carrier as free does not remove any fixed end.
In particular it cannot serve as an unrestricted non-full-to-full reduction. -/
theorem section15FreeOutput_univ_full_iff (data : MoleculeData)
    (wf : data.WellFormed) :
    (data.toyCutOutput wf Finset.univ true).incidence.IsFull ↔ data.incidence.IsFull := by
  classical
  rw [data.section15FreeOutput_full_iff wf Finset.univ]
  constructor
  · intro noFixed
    apply data.incidence.isFull_iff_no_fixedEnd.mpr
    intro edge fixed
    have arity := wf.nonemptyEndsHaveOnePort edge .fixed fixed
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 <
      (data.incidence.portsOfEdge edge).card)
    have pe := (data.incidence.mem_portsOfEdge edge p).mp hp
    exact noFixed p (Finset.mem_univ _) (pe ▸ fixed)
  · intro full p _
    exact data.incidence.isFull_iff_no_fixedEnd.mp full _

end
end Boltzmann.Molecule.MoleculeData
