module

public import Boltzmann.Estimates.Prop1217ActualNonweakTallyBAtomicCarriers
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# Actual historical/direct B edge carriers on their atomic restrictions

Every actual nonempty end has exactly one port. Two distinct ports on
one edge therefore meet a bond. Each genuine two-C B carrier has its
unique bond proved before restriction; both canonical atomic targets
inherit that uniqueness. The calculated full port-form correspondence
thus supplies both directions of the port-edge kernel.

The full edge equivalence is only between the actual atomic singleton
restrictions. Their empty subtypes are genuinely empty by the preceding
atom-bearing component proof; original ALL EMPTY is still exterior once.
This does not yet identify physical endpoint layers, internal links or
canonical source measures.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem atomic_bonds_equal {source : MoleculeData} {wf : source.WellFormed}
    (carrier : q164ActualBAtomicCarrier source wf)
    (first second : carrier.data.incidence.Edge)
    (firstBond : carrier.data.incidence.edgeForm first = .bond)
    (secondBond : carrier.data.incidence.edgeForm second = .bond) : first = second := by
  let r := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
    {source.incidence.moleculeComponentOfEdge carrier.bond}
  let a := r.edgeEquiv.symm first
  let b := r.edgeEquiv.symm second
  have firstForm := r.edgeForm_map a
  have secondForm := r.edgeForm_map b
  rw [Equiv.apply_symm_apply] at firstForm secondForm
  have aBond : source.incidence.edgeForm a.val = .bond := firstForm.symm.trans firstBond
  have bBond : source.incidence.edgeForm b.val = .bond := secondForm.symm.trans secondBond
  apply r.edgeEquiv.symm.injective
  exact Subtype.ext ((carrier.uniqueBond a.val aBond).trans (carrier.uniqueBond b.val bBond).symm)

private theorem shared_distinct_ports_bond (source : MoleculeData) (wf : source.WellFormed)
    (first second : source.incidence.Port) (different : first ≠ second)
    (shared : source.incidence.portEdge first = source.incidence.portEdge second) :
    source.incidence.edgeForm (source.incidence.portEdge first) = .bond := by
  cases form : source.incidence.edgeForm (source.incidence.portEdge first) with
  | bond => rfl
  | emptyEnd =>
      exact (source.incidence.edgeForm_portEdge_ne_emptyEnd wf.linePathWellFormed first form).elim
  | nonemptyEnd status =>
      have count := wf.nonemptyEndsHaveOnePort (source.incidence.portEdge first) status form
      have same : first = second := Finset.card_le_one.mp count.le first
        ((source.incidence.mem_portsOfEdge _ _).mpr rfl) second
        ((source.incidence.mem_portsOfEdge _ _).mpr shared.symm)
      exact (different same).elim

private theorem port_kernel_unique_bonds
    (source target : MoleculeData) (sourceWf : source.WellFormed) (targetWf : target.WellFormed)
    (ports : source.incidence.Port ≃ target.incidence.Port)
    (forms : ∀ p : source.incidence.Port,
      target.incidence.edgeForm (target.incidence.portEdge (ports p)) =
        source.incidence.edgeForm (source.incidence.portEdge p))
    (sourceUnique : ∀ e f : source.incidence.Edge,
      source.incidence.edgeForm e = .bond → source.incidence.edgeForm f = .bond → e = f)
    (targetUnique : ∀ e f : target.incidence.Edge,
      target.incidence.edgeForm e = .bond → target.incidence.edgeForm f = .bond → e = f)
    (first second : source.incidence.Port) :
    source.incidence.portEdge first = source.incidence.portEdge second ↔
      target.incidence.portEdge (ports first) = target.incidence.portEdge (ports second) := by
  by_cases same : first = second
  · subst second
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  constructor
  · intro shared
    have firstBond := shared_distinct_ports_bond source sourceWf first second same shared
    have secondBond := (congrArg source.incidence.edgeForm shared.symm).trans firstBond
    exact targetUnique _ _ ((forms first).trans firstBond) ((forms second).trans secondBond)
  · intro shared
    have different : ports first ≠ ports second := fun equal => same (ports.injective equal)
    have firstBond := shared_distinct_ports_bond target targetWf (ports first) (ports second) different shared
    have secondBond := (congrArg target.incidence.edgeForm shared.symm).trans firstBond
    exact sourceUnique _ _ ((forms first).symm.trans firstBond) ((forms second).symm.trans secondBond)

private def atomic_empty_equiv {source target : MoleculeData}
    {sourceWf : source.WellFormed} {targetWf : target.WellFormed}
    (first : q164ActualBAtomicCarrier source sourceWf)
    (second : q164ActualBAtomicCarrier target targetWf) :
    {e : first.data.incidence.Edge // first.data.incidence.edgeForm e = .emptyEnd} ≃
      {e : second.data.incidence.Edge // second.data.incidence.edgeForm e = .emptyEnd} where
  toFun e := False.elim (first.atomicNoEmpty e.val e.property)
  invFun e := False.elim (second.atomicNoEmpty e.val e.property)
  left_inv e := False.elim (first.atomicNoEmpty e.val e.property)
  right_inv e := False.elim (second.atomicNoEmpty e.val e.property)

/-- The genuine atomic port-edge kernel follows from actual WF arities,
produced unique bonds and the already proved full port forms. -/
theorem q164_actual_historical_direct_B_atomic_port_kernel {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    ∀ p q : h.data.incidence.Port,
      h.data.incidence.portEdge p = h.data.incidence.portEdge q ↔
        f.data.incidence.portEdge
            (q164ActualHistoricalDirectBAtomicPortEquiv (d := d) data wf regular noTwo T start j shape p) =
          f.data.incidence.portEdge
            (q164ActualHistoricalDirectBAtomicPortEquiv (d := d) data wf regular noTwo T start j shape q) := by
  intro h f p q
  exact port_kernel_unique_bonds h.data f.data h.wellFormed f.wellFormed
    (q164ActualHistoricalDirectBAtomicPortEquiv (d := d) data wf regular noTwo T start j shape)
    (q164_actual_historical_direct_B_atomic_port_forms (d := d) data wf regular noTwo T start j shape)
    (atomic_bonds_equal h) (atomic_bonds_equal f) p q

/-- Full edges of the true canonical atomic targets. ALL original EMPTY
is not part of this iso and remains outside in the actual whole source. -/
def q164ActualHistoricalDirectBAtomicEdgeEquiv {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    h.data.incidence.Edge ≃ f.data.incidence.Edge := by
  intro h f
  exact edgeEquivOfPortKernelAndEmptyEdges h.data.incidence f.data.incidence
    h.wellFormed.linePathWellFormed f.wellFormed.linePathWellFormed
    (q164ActualHistoricalDirectBAtomicPortEquiv (d := d) data wf regular noTwo T start j shape)
    (q164_actual_historical_direct_B_atomic_port_kernel (d := d) data wf regular noTwo T start j shape)
    (atomic_empty_equiv h f)

/-- The produced full atomic edge map is exact on every actual port. -/
theorem q164_actual_historical_direct_B_atomic_edge_port {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    ∀ p : h.data.incidence.Port,
      q164ActualHistoricalDirectBAtomicEdgeEquiv (d := d) data wf regular noTwo T start j shape
          (h.data.incidence.portEdge p) =
        f.data.incidence.portEdge
          (q164ActualHistoricalDirectBAtomicPortEquiv (d := d) data wf regular noTwo T start j shape p) := by
  intro h f p
  exact edgeEquivOfPortKernelAndEmptyEdges_portEdge h.data.incidence f.data.incidence
    h.wellFormed.linePathWellFormed f.wellFormed.linePathWellFormed
    (q164ActualHistoricalDirectBAtomicPortEquiv (d := d) data wf regular noTwo T start j shape)
    (q164_actual_historical_direct_B_atomic_port_kernel (d := d) data wf regular noTwo T start j shape)
    (atomic_empty_equiv h f) p

/-- Every atomic edge, including each actual free/fixed end, retains its form. -/
theorem q164_actual_historical_direct_B_atomic_edge_form {d : ℕ}
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (noTwo : data.incidence.NoTwoOvSegments)
    (T : data.incidence.proposition1217Tally) (start : T.start = Finset.univ)
    (j : Fin T.steps.length)
    (shape : data.incidence.PieceIsThirtyThreeB (T.steps.get j).1 (T.steps.get j).2) :
    let h := q164ActualHistoricalBAtomicCarrier (d := d) data wf regular noTwo T start j shape
    let f := q164ActualDirectBAtomicCarrier data wf regular noTwo
      (T.steps.get j).1 (T.steps.get j).2 (T.piece_subset _ (List.get_mem T.steps j)) shape
    ∀ e : h.data.incidence.Edge,
      f.data.incidence.edgeForm
          (q164ActualHistoricalDirectBAtomicEdgeEquiv (d := d) data wf regular noTwo T start j shape e) =
        h.data.incidence.edgeForm e := by
  intro h f e
  obtain ⟨p, rfl⟩ := (h.data.incidence.edge_ne_emptyEnd_iff_exists_port
    h.wellFormed.linePathWellFormed e).mp (h.atomicNoEmpty e)
  rw [q164_actual_historical_direct_B_atomic_edge_port (d := d) data wf regular noTwo T start j shape p]
  exact q164_actual_historical_direct_B_atomic_port_forms (d := d) data wf regular noTwo T start j shape p

end
end Boltzmann.HardSphere
