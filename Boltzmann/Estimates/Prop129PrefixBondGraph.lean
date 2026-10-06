module

public import Boltzmann.Estimates.Prop129ActualPrefixLineGraph
public import Boltzmann.Molecule.AllLineAtomPrefixBondOrientation

/-!
# Literal bonds of the actual all-line atom restriction

The existing raw restriction keeps precisely the original internal bonds.
Their original two endpoint atoms and local sides determine the entire
target bond graph through the same finite naming maps. This is valid for
any selected atom set, without a descendant-closure or path premise.
Parallel bonds retain separate identities. No physical source is replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

private theorem selected_bond_internal (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data) (bond : data.incidence.BondIn wf.bondOrientation A) :
    BondInternalToAtomSubmolecule data A bond.val.val := by
  have endpoints := wf.bondOrientation.parentVia_endpoints bond.val
  have retained := (data.incidence.mem_bondsWithin wf.bondOrientation A bond.val).mp bond.property
  refine ⟨bond.val.property, ?_⟩
  intro port member
  have atEdge := (data.incidence.mem_portsOfEdge bond.val.val port).mp member
  cases side : data.incidence.portSide port with
  | bottom =>
      have via : data.incidence.ParentVia bond.val.val (data.incidence.portAtom port)
          (wf.bondOrientation.childAtom bond.val) := by
        refine ⟨bond.val.property, ?_, endpoints.2.2⟩
        rw [data.incidence.edgeAtAtomOnSide_iff]
        exact ⟨port, rfl, side, atEdge⟩
      exact (wf.bondOrientation.eq_parentAtom_of_parentVia via).symm ▸ retained.1
  | top =>
      have via : data.incidence.ParentVia bond.val.val (wf.bondOrientation.parentAtom bond.val)
          (data.incidence.portAtom port) := by
        refine ⟨bond.val.property, endpoints.2.1, ?_⟩
        rw [data.incidence.edgeAtAtomOnSide_iff]
        exact ⟨port, rfl, side, atEdge⟩
      exact (wf.bondOrientation.eq_childAtom_of_parentVia via).symm ▸ retained.2

private noncomputable def selected_bond_edge (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data) (bond : data.incidence.BondIn wf.bondOrientation A) :
    RetainedSubmoleculeEdge data A :=
  ⟨bond.val.val, wf.bondOrientation.portOnSide bond.val .bottom,
    wf.bondOrientation.portEdge_portOnSide bond.val .bottom,
    ((data.incidence.mem_bondsWithin wf.bondOrientation A bond.val).mp bond.property).1⟩

private noncomputable def named_selected_bond (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data) (bond : data.incidence.BondIn wf.bondOrientation A) :
    (data.allLineAtomPrefixRawIncidence A).BondEdge :=
  ⟨data.allLineAtomPrefixEdgeEquivIdentity A (.inl (selected_bond_edge data wf A bond)), by
    rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming]
    exact (data.allLineAtomPrefixEdgeForm_retained A (selected_bond_edge data wf A bond)).unique
      (.internalBond (selected_bond_internal data wf A bond))⟩

/-- The actual target bonds are in bijection with original bond IDs whose
two original endpoints lie in the selected region. -/
noncomputable def q129PrefixBondEquiv (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data) :
    data.incidence.BondIn wf.bondOrientation A ≃
      (data.allLineAtomPrefixRawIncidence A).BondEdge := by
  apply Equiv.ofBijective (named_selected_bond data wf A)
  constructor
  · intro first second same
    have edgeSame := congrArg (fun bond : (data.allLineAtomPrefixRawIncidence A).BondEdge => bond.val) same
    have retainedSame := Sum.inl.inj ((data.allLineAtomPrefixEdgeEquivIdentity A).injective edgeSame)
    have value : first.val.val = second.val.val :=
      congrArg (fun edge : RetainedSubmoleculeEdge data A => edge.val) retainedSame
    exact Subtype.ext (Subtype.ext value)
  · intro target
    obtain ⟨retained, decode, internal⟩ :=
      data.allLineAtomPrefixRawIncidence_bond_decode A target.val target.property
    let original : data.incidence.BondEdge := ⟨retained.val, internal.1⟩
    have inside : original ∈ data.incidence.bondsWithin wf.bondOrientation A := by
      apply (data.incidence.mem_bondsWithin wf.bondOrientation A original).mpr
      constructor
      · apply internal.2 (wf.bondOrientation.portOnSide original .bottom)
        exact (data.incidence.mem_portsOfEdge _ _).mpr
          (wf.bondOrientation.portEdge_portOnSide original .bottom)
      · apply internal.2 (wf.bondOrientation.portOnSide original .top)
        exact (data.incidence.mem_portsOfEdge _ _).mpr
          (wf.bondOrientation.portEdge_portOnSide original .top)
    refine ⟨⟨original, inside⟩, ?_⟩
    apply Subtype.ext
    have retainedSame : selected_bond_edge data wf A ⟨original, inside⟩ = retained := Subtype.ext rfl
    change data.allLineAtomPrefixEdgeEquivIdentity A
      (.inl (selected_bond_edge data wf A ⟨original, inside⟩)) = target.val
    rw [retainedSame]
    exact (congrArg (data.allLineAtomPrefixEdgeEquivIdentity A) decode).symm.trans
      ((data.allLineAtomPrefixEdgeEquivIdentity A).apply_symm_apply target.val)

private theorem named_selected_bond_parent (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data) (bond : data.incidence.BondIn wf.bondOrientation A) :
    (data.allLineAtomPrefixRawIncidence A).ParentVia (named_selected_bond data wf A bond).val
      (data.allLineAtomPrefixAtomEquivIdentity A
        ⟨wf.bondOrientation.parentAtom bond.val,
          ((data.incidence.mem_bondsWithin wf.bondOrientation A bond.val).mp bond.property).1⟩)
      (data.allLineAtomPrefixAtomEquivIdentity A
        ⟨wf.bondOrientation.childAtom bond.val,
          ((data.incidence.mem_bondsWithin wf.bondOrientation A bond.val).mp bond.property).2⟩) := by
  refine ⟨(named_selected_bond data wf A bond).property, ?_, ?_⟩
  · exact (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff A _ .bottom
      (selected_bond_edge data wf A bond)).mpr (wf.bondOrientation.parentVia_endpoints bond.val).2.1
  · exact (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff A _ .top
      (selected_bond_edge data wf A bond)).mpr (wf.bondOrientation.parentVia_endpoints bond.val).2.2

/-- The entire actual raw bond graph is exactly the original graph induced
on the selected atoms, preserving literal bond IDs and both endpoint atoms. -/
noncomputable def q129PrefixBondGraphIso (data : MoleculeData) (wf : data.WellFormed)
    (A : AtomSubmolecule data) :
    FiniteUndirectedMultigraphIso
      (data.incidence.inducedBondMultigraph wf.bondOrientation A)
      ((data.allLineAtomPrefixRawIncidence A).atomBondMultigraph
        (data.allLineAtomPrefixRawIncidence_bondOrientationWellFormed A wf.bondOrientation)) where
  vertexEquiv := data.allLineAtomPrefixAtomEquivIdentity A
  edgeEquiv := q129PrefixBondEquiv data wf A
  endpoints_map := by
    intro bond
    let orientation := data.allLineAtomPrefixRawIncidence_bondOrientationWellFormed A wf.bondOrientation
    have parent := orientation.eq_parentAtom_of_parentVia (named_selected_bond_parent data wf A bond)
    have child := orientation.eq_childAtom_of_parentVia (named_selected_bond_parent data wf A bond)
    change Sym2.mk (orientation.parentAtom (named_selected_bond data wf A bond))
      (orientation.childAtom (named_selected_bond data wf A bond)) =
        Sym2.mk (data.allLineAtomPrefixAtomEquivIdentity A
          ⟨wf.bondOrientation.parentAtom bond.val,
            ((data.incidence.mem_bondsWithin wf.bondOrientation A bond.val).mp bond.property).1⟩)
          (data.allLineAtomPrefixAtomEquivIdentity A
            ⟨wf.bondOrientation.childAtom bond.val,
              ((data.incidence.mem_bondsWithin wf.bondOrientation A bond.val).mp bond.property).2⟩)
    rw [← parent, ← child]
    rfl

end Boltzmann.HardSphere
