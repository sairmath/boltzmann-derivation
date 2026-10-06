module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ComponentRestrictionBondGraph
public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Molecule.Cutting.ToyUp

/-!
# The actual atom-bearing component and the separate empty-edge carrier

Source: arXiv:2408.07818v3, Definition 3.20(4), page 32, and the proof
of Proposition 6.3 on page 178. The truncation-error top layer is connected
apart from empty root lines; those empty lines remain separate components,
not additional atoms of the connected component used by Proposition 15.1.

The existing native edge-component restriction is used literally. No
regular-F hypothesis is substituted for the truncation-error carrier, and
no empty edge is silently deleted. In particular restriction does not turn
fixed ends into free ends: fullness of the atom-bearing restriction is
equivalent to fullness of its source when every atom is connected.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
attribute [local instance] Classical.propDecidable

namespace RawIncidence

/-- An empty edge is an isolated vertex of the native edge-component
quotient, not merely an absent vertex of the atom graph. -/
theorem section15_empty_component_eq (M : RawIncidence)
    (path : M.LinePathWellFormed) {empty edge : M.Edge}
    (form : M.edgeForm empty = .emptyEnd)
    (same : M.SameMoleculeComponent empty edge) : edge = empty := by
  have noIncidence {atom : M.Atom} {side : Side} :
      ¬ M.EdgeAtAtomOnSide atom side empty := by
    intro incidence
    obtain ⟨port, _, _, attached⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp incidence
    exact ((M.edge_ne_emptyEnd_iff_exists_port path empty).mpr ⟨port, attached⟩) form
  have preserved (first second : M.Edge) (route : M.SameMoleculeComponent first second) :
      first = empty ↔ second = empty := by
    induction route with
    | rel first second adjacent =>
        obtain ⟨atom, side, otherSide, firstIncidence, secondIncidence⟩ := adjacent
        constructor
        · intro equal
          exact (noIncidence (equal ▸ firstIncidence)).elim
        · intro equal
          exact (noIncidence (equal ▸ secondIncidence)).elim
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH
  exact (preserved empty edge same).mp rfl

/-- A native component which owns an actual atom contains no empty edge. -/
theorem section15_atom_component_edge_not_empty (M : RawIncidence)
    (path : M.LinePathWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    (atom : M.Atom) (edge : M.Edge)
    (owner : M.moleculeComponentOfEdge edge = M.moleculeComponentOfAtom bottom atom) :
    M.edgeForm edge ≠ .emptyEnd := by
  intro form
  have same := (M.moleculeComponentOfEdge_eq_iff edge
    (M.portEdge (M.bottomPortPair bottom atom).first)).mp owner
  have equal := M.section15_empty_component_eq path form same
  exact ((M.edge_ne_emptyEnd_iff_exists_port path edge).mpr
    ⟨(M.bottomPortPair bottom atom).first, equal⟩) form

/-- Genuine native connectedness plus one atom excludes all empty ends;
atom-graph connectedness alone intentionally is not used here. -/
theorem section15_native_connected_no_empty (M : RawIncidence)
    (path : M.LinePathWellFormed) (bottom : M.AtomsHaveTwoBottomPorts)
    (connected : Subsingleton M.MoleculeComponent) (atom : M.Atom) :
    M.emptyEndEdges = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro edge member
  exact M.section15_atom_component_edge_not_empty path bottom atom edge
    (connected.elim _ _) ((M.mem_emptyEndEdges edge).mp member)

end RawIncidence

namespace MoleculeData

private theorem native_owner_parent (data : MoleculeData) (wf : data.WellFormed)
    {a b : data.incidence.Atom} (parent : data.incidence.Parent a b) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts b := by
  obtain ⟨edge, _, first, second⟩ := parent
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts a .bottom edge first).symm.trans
    (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wf.atomsHaveTwoBottomPorts b .top edge second)

private theorem native_owner_eq (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (connected : data.incidence.IsOvConnected Finset.univ)
    (a b : data.incidence.Atom) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts a =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts b := by
  have route := connected a (Finset.mem_univ _) b (Finset.mem_univ _)
  induction route with
  | refl => rfl
  | tail _ adjacent ih =>
      apply ih.trans
      rcases adjacent with parent | parent
      · exact native_owner_parent data wf
          ((data.incidence.toy_ovParent_iff_parent wf.linePathWellFormed allC).mp parent)
      · exact (native_owner_parent data wf
          ((data.incidence.toy_ovParent_iff_parent wf.linePathWellFormed allC).mp parent)).symm

/-- The sole atom-bearing native component retains every original atom. -/
theorem section15_atom_component_all_atoms (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (connected : data.incidence.IsOvConnected Finset.univ)
    (anchor : data.incidence.Atom) :
    data.atomsInMoleculeComponents
      {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor} = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro atom
  apply (data.mem_atomsInMoleculeComponents_iff _ _).mpr
  refine ⟨data.incidence.portEdge (data.incidence.bottomPortPair
    wf.atomsHaveTwoBottomPorts atom).first, .bottom, ?_, ?_⟩
  · exact Finset.mem_singleton.mpr (native_owner_eq data wf allC connected atom anchor)
  · exact RawIncidence.edgeAtAtomOnBottom_portEdge
      (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom).first_mem

/-- Every port is retained with its original atom and edge; no port is
represented only by a cardinality equality. -/
theorem section15_atom_component_all_ports (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (connected : data.incidence.IsOvConnected Finset.univ)
    (anchor : data.incidence.Atom) :
    data.portsInMoleculeComponents
      {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor} = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro port
  apply (data.mem_portsInMoleculeComponents_iff _ _).mpr
  apply Finset.mem_singleton.mpr
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts _ _ _
    ((data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩)).trans
    (native_owner_eq data wf allC connected _ anchor)

/-- Exact edge partition: the atom-bearing component consists of all
original nonempty edges; the complementary actual edges are precisely the
original empty ends. Their identities remain in the complement. -/
theorem section15_atom_component_edges (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (connected : data.incidence.IsOvConnected Finset.univ)
    (anchor : data.incidence.Atom) :
    data.edgesInMoleculeComponents
      {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor} =
        Finset.univ \ data.incidence.emptyEndEdges := by
  ext edge
  simp only [data.mem_edgesInMoleculeComponents_iff, EdgeInMoleculeComponents,
    Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and,
    data.incidence.mem_emptyEndEdges]
  constructor
  · exact data.incidence.section15_atom_component_edge_not_empty wf.linePathWellFormed
      wf.atomsHaveTwoBottomPorts anchor edge
  · intro notEmpty
    obtain ⟨port, attached⟩ :=
      (data.incidence.edge_ne_emptyEnd_iff_exists_port wf.linePathWellFormed edge).mp notEmpty
    exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wf.atomsHaveTwoBottomPorts _ _ edge
      ((data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, attached⟩)).trans
      (native_owner_eq data wf allC connected _ anchor)

/-- The canonically constructed native atom-component has no empty ends.
This requires neither source fullness nor an exact regular-F premise. -/
theorem section15_atom_component_restriction_no_empty (data : MoleculeData)
    (wf : data.WellFormed) (anchor : data.incidence.Atom) :
    (componentRestrictionData data wf
      {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor}).incidence.emptyEndEdges = ∅ := by
  let selected : Finset data.incidence.MoleculeComponent :=
    {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor}
  let actual := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf selected
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro edge member
  let original := actual.edgeEquiv.symm edge
  have form : data.incidence.edgeForm original.1 = .emptyEnd := by
    rw [← actual.edgeForm_map original]
    simpa only [original, Equiv.apply_symm_apply] using
      ((componentRestrictionData data wf selected).incidence.mem_emptyEndEdges edge).mp member
  have owner : data.incidence.moleculeComponentOfEdge original.1 =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor :=
    Finset.mem_singleton.mp ((data.mem_edgesInMoleculeComponents_iff selected original.1).mp original.2)
  exact data.incidence.section15_atom_component_edge_not_empty wf.linePathWellFormed
    wf.atomsHaveTwoBottomPorts anchor original.1 owner form

/-- The same actual complete-component restriction retains the exact
original bond rank, with parallel edges preserved by the existing graph
isomorphism rather than by an invented simple-graph replacement. -/
theorem section15_atom_component_restriction_rank (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (connected : data.incidence.IsOvConnected Finset.univ) (anchor : data.incidence.Atom) :
    let selected := {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor}
    let actual := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf selected
    ((componentRestrictionData data wf selected).incidence.atomBondMultigraph
      actual.targetWellFormed.bondOrientation).circuitRank =
        data.incidence.recollisionNumber wf.bondOrientation Finset.univ := by
  have result := (ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf
    {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor}).atomBondMultigraph_circuitRank_eq_selectedSourceRecollisionNumber
  simpa only [data.section15_atom_component_all_atoms wf allC connected anchor] using result

/-- Removing the separate empty-edge components does NOT repair a
nonfull input. All actual fixed ends remain in the atom-bearing part. -/
theorem section15_atom_component_restriction_full_iff (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (connected : data.incidence.IsOvConnected Finset.univ) (anchor : data.incidence.Atom) :
    (componentRestrictionData data wf
      {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor}).incidence.IsFull ↔
        data.incidence.IsFull := by
  let selected : Finset data.incidence.MoleculeComponent :=
    {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor}
  let actual := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf selected
  rw [RawIncidence.isFull_iff_no_fixedEnd, data.incidence.isFull_iff_no_fixedEnd]
  constructor
  · intro target edge fixed
    have notEmpty : data.incidence.edgeForm edge ≠ .emptyEnd := by simp [fixed]
    have retained : edge ∈ data.edgesInMoleculeComponents selected := by
      rw [data.section15_atom_component_edges wf allC connected anchor]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun member => notEmpty ((data.incidence.mem_emptyEndEdges edge).mp member)⟩
    let original : ComponentRestrictionEdge data selected := ⟨edge, retained⟩
    exact target (actual.edgeEquiv original) ((actual.edgeForm_map original).trans fixed)
  · intro source edge fixed
    let original := actual.edgeEquiv.symm edge
    apply source original.1
    rw [← actual.edgeForm_map original]
    simpa only [original, Equiv.apply_symm_apply] using fixed

/-- The complementary native-component restriction retains exactly the
original empty-edge identities, rather than suppressing their carrier. -/
theorem section15_atom_component_complement_edges (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (connected : data.incidence.IsOvConnected Finset.univ) (anchor : data.incidence.Atom) :
    data.edgesInMoleculeComponents (Finset.univ \
      {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor}) =
        data.incidence.emptyEndEdges := by
  ext edge
  have selected := congrArg (fun edges : Finset data.incidence.Edge => edge ∈ edges)
    (data.section15_atom_component_edges wf allC connected anchor)
  simp only [data.mem_edgesInMoleculeComponents_iff, EdgeInMoleculeComponents,
    Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and] at selected ⊢
  exact not_iff_not.mpr (iff_of_eq selected) |>.trans not_not

/-- Every original atom remains in the atom-bearing restriction; the
separately retained empty-edge component restriction has no atom. -/
theorem section15_atom_component_complement_atoms (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (connected : data.incidence.IsOvConnected Finset.univ) (anchor : data.incidence.Atom) :
    data.atomsInMoleculeComponents (Finset.univ \
      {data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts anchor}) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro atom member
  obtain ⟨edge, side, outside, incidence⟩ :=
    (data.mem_atomsInMoleculeComponents_iff _ atom).mp member
  have same := (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts atom side edge incidence).trans
    (native_owner_eq data wf allC connected atom anchor)
  exact (Finset.mem_sdiff.mp outside).2 (Finset.mem_singleton.mpr same)

end MoleculeData
end
end Boltzmann.Molecule
