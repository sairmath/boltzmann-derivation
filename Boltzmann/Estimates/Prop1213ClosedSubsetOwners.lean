module

public import Boltzmann.Estimates.Prop1213PhysicalOwnerConnection

/-!
# Literal complete owners of bond-closed physical subsets

A subset component uses an incident line of its actual representative
atom. The owner is independent of that atom or line. For a bond-closed
physical subset the map is injective, and a crossing root of its complete
owner is attained by a real atom in that same subset component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def incidentLine (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    data.ExactLayerLine layer :=
  let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom.val
  data.exactLayerLineOfAtomOnLine wf layer atom.val
    ((data.layers.mem_atomsAt layer atom.val).mp atom.property)
    (data.incidence.lineOfEdge (data.incidence.portEdge pair.first))
    (data.atomOnLine_lineOfEdge_portEdge pair.first_mem)

private theorem incidentLine_on (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (atom : data.incidence.AtomIn (data.layers.atomsAt layer)) :
    data.incidence.AtomOnLine atom.val (incidentLine data wf layer atom).val :=
  data.atomOnLine_lineOfEdge_portEdge
    (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom.val).first_mem

/-- The complete physical owner of a subset component, through a literal
incident particle line of its actual representative atom. -/
def q1213PhysicalSubsetOwner (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (S : Finset data.incidence.Atom)
    (subset : S ⊆ data.layers.atomsAt layer) (component : data.incidence.BondComponent S) :
    data.ExactLayerComponent layer :=
  data.exactLayerComponentOfLine layer
    (incidentLine data wf layer ⟨(Quotient.out component).val, subset (Quotient.out component).property⟩)

/-- Every incident line of every atom of the SAME subset component gives
exactly its stored complete physical owner. -/
theorem q1213_physical_subset_owner_onLine
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (S : Finset data.incidence.Atom) (subset : S ⊆ data.layers.atomsAt layer)
    (component : data.incidence.BondComponent S) (atom : data.incidence.AtomIn S)
    (belongs : data.incidence.atomBondComponent S atom = component)
    (line : data.ExactLayerLine layer) (onLine : data.incidence.AtomOnLine atom.val line.val) :
    q1213PhysicalSubsetOwner data wf layer S subset component = data.exactLayerComponentOfLine layer line := by
  have same : data.incidence.SameBondComponentWithin S (Quotient.out component) atom :=
    (data.incidence.bondComponentMk_eq_iff S _ _).mp ((Quotient.out_eq component).trans belongs.symm)
  exact exactLayerComponentOfLine_eq_of_linesConnectedVia data wf layer _ line
    ⟨(Quotient.out component).val, atom.val, subset (Quotient.out component).property, subset atom.property,
      incidentLine_on data wf layer ⟨(Quotient.out component).val, subset (Quotient.out component).property⟩,
      onLine, data.incidence.forestUnion_sameBondComponentWithin_mono subset same⟩

/-- Every stored subset owner has a literal physical atom on a line it owns;
it cannot be an atomless complete component. -/
theorem q1213_physical_subset_owner_has_atom
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (S : Finset data.incidence.Atom) (subset : S ⊆ data.layers.atomsAt layer)
    (component : data.incidence.BondComponent S) :
    ∃ line : data.ExactLayerLine layer,
      data.incidence.LineIntersectsAtomSet (data.layers.atomsAt layer) line.val ∧
        q1213PhysicalSubsetOwner data wf layer S subset component = data.exactLayerComponentOfLine layer line := by
  let atom : data.incidence.AtomIn (data.layers.atomsAt layer) :=
    ⟨(Quotient.out component).val, subset (Quotient.out component).property⟩
  exact ⟨incidentLine data wf layer atom, ⟨atom.val, atom.property, incidentLine_on data wf layer atom⟩, rfl⟩

/-- Closing the physical subset under physical bonds makes its complete
owner map injective; the proof reconstructs an actual path inside S. -/
theorem q1213_physical_subset_owner_injective
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (S : Finset data.incidence.Atom) (subset : S ⊆ data.layers.atomsAt layer)
    (closed : data.incidence.tr129BondClosedIn (data.layers.atomsAt layer) S) :
    Function.Injective (q1213PhysicalSubsetOwner data wf layer S subset) := by
  intro first second owners
  let a : data.incidence.AtomIn (data.layers.atomsAt layer) :=
    ⟨(Quotient.out first).val, subset (Quotient.out first).property⟩
  let b : data.incidence.AtomIn (data.layers.atomsAt layer) :=
    ⟨(Quotient.out second).val, subset (Quotient.out second).property⟩
  obtain ⟨reached, path, onLine⟩ := q1213_physical_atom_reaches_same_owner data wf layer a
    (incidentLine data wf layer a) (incidentLine data wf layer b)
    (incidentLine_on data wf layer a) owners
  have convex := data.incidence.r105Remark105i wf.linePathWellFormed
    (data.incidence.r105LineConvex_atomsAt wf.linePathWellFormed wf.parentLayersMonotone layer)
  have physical := Relation.EqvGen.trans _ _ _ path
    (convex (incidentLine data wf layer b).val reached b onLine (incidentLine_on data wf layer b))
  have within := (data.incidence.tr129Component_closure closed physical).2
    (Quotient.out first).property (Quotient.out second).property
  exact (Quotient.out_eq first).symm.trans ((Quotient.sound within).trans (Quotient.out_eq second))

/-- Rooted complete ownership is equivalent to a genuine crossing line
meeting this subset component, not merely the ambient physical component. -/
theorem q1213_physical_subset_owner_rooted_iff
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (S : Finset data.incidence.Atom) (subset : S ⊆ data.layers.atomsAt layer)
    (closed : data.incidence.tr129BondClosedIn (data.layers.atomsAt layer) S)
    (component : data.incidence.BondComponent S) :
    q1213PhysicalSubsetOwner data wf layer S subset component ∈ q1213RootedPhysicalComponents data layer ↔
      ∃ line : data.incidence.Line, data.layers.LineCrossesAt line layer ∧
        data.incidence.tr129ComponentMeetsLine S component line := by
  classical
  constructor
  · intro rooted
    obtain ⟨line, crossing, owner⟩ := (Finset.mem_filter.mp rooted).2
    let a : data.incidence.AtomIn (data.layers.atomsAt layer) :=
      ⟨(Quotient.out component).val, subset (Quotient.out component).property⟩
    obtain ⟨reached, path, onLine⟩ := q1213_physical_atom_reaches_same_owner data wf layer a
      (incidentLine data wf layer a) line (incidentLine_on data wf layer a) owner.symm
    obtain ⟨inside, within⟩ := data.incidence.tr129SameBondComponentWithin_of_closed closed path
      (Quotient.out component).property
    refine ⟨line.val, crossing, ⟨reached.val, inside⟩, ?_, onLine⟩
    exact (Quotient.sound (Relation.EqvGen.symm _ _ within)).trans (Quotient.out_eq component)
  · rintro ⟨line, crossing, atom, belongs, onLine⟩
    let exactLine : data.ExactLayerLine layer := ⟨line,
      data.layers.linesCrossingAt_subset_linesOccurringAt layer
        ((data.layers.mem_linesCrossingAt layer line).mpr crossing)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, exactLine, crossing,
      (q1213_physical_subset_owner_onLine data wf layer S subset component atom belongs exactLine onLine).symm⟩

/-- Missing roots of a bond-closed subset inject into literal rootless
complete physical components. This applies to the actual zero thin fiber. -/
theorem q1213_physical_subset_unrooted_count_le
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (S : Finset data.incidence.Atom) (subset : S ⊆ data.layers.atomsAt layer)
    (closed : data.incidence.tr129BondClosedIn (data.layers.atomsAt layer) S) :
    Nat.card {component : data.incidence.BondComponent S //
      ¬ ∃ line : data.incidence.Line, data.layers.LineCrossesAt line layer ∧
        data.incidence.tr129ComponentMeetsLine S component line} ≤
      (q1213UnrootedPhysicalComponents data layer).card := by
  classical
  let owner := q1213PhysicalSubsetOwner data wf layer S subset
  have inside : ∀ component : {component : data.incidence.BondComponent S //
      ¬ ∃ line : data.incidence.Line, data.layers.LineCrossesAt line layer ∧
        data.incidence.tr129ComponentMeetsLine S component line},
      owner component.val ∈ q1213UnrootedPhysicalComponents data layer := by
    intro component
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun rooted => component.property
      ((q1213_physical_subset_owner_rooted_iff data wf layer S subset closed component.val).mp rooted)⟩
  have bound := Nat.card_le_card_of_injective
    (fun component => (⟨owner component.val, inside component⟩ :
      {physical // physical ∈ q1213UnrootedPhysicalComponents data layer}))
    (fun first second equal => Subtype.ext
      (q1213_physical_subset_owner_injective data wf layer S subset closed (congrArg Subtype.val equal)))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using bound

end
end Boltzmann.HardSphere
