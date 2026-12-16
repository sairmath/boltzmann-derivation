module

public import Boltzmann.Molecule.Cutting.Section15Select2MacroMap
public import Boltzmann.Molecule.Cutting.Section15Select2MacroGraph
public import Boltzmann.Molecule.Cutting.Section15Select2MacroDegree
public import Boltzmann.Molecule.Cutting.Section15TransInvariantTerminal

/-!
# Terminal component marks on the actual free/fixed carrier

The already constructed actual incidence map identifies every retained
atom and port with its original identity. This transports the genuine
terminal component marks, with degrees in the original current state,
to the actual macro or remainder on which UP/DOWN is run.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

theorem section15AtomBondMultigraph_adjacent
    (orientation : M.BondOrientationWellFormed) {a b : M.Atom}
    (adj : (M.atomBondMultigraph orientation).Adjacent a b) : M.BondAdjacent a b := by
  obtain ⟨e, he⟩ := adj
  change Sym2.mk (orientation.parentAtom e) (orientation.childAtom e) = Sym2.mk a b at he
  rw [Sym2.eq_iff] at he
  have parent : M.Parent (orientation.parentAtom e) (orientation.childAtom e) :=
    ⟨e.1, orientation.parentVia_endpoints e⟩
  rcases he with ⟨hp, hc⟩ | ⟨hp, hc⟩
  · exact Or.inl (hp ▸ hc ▸ parent)
  · exact Or.inr (hp ▸ hc ▸ parent)

theorem section15AtomBondMultigraph_sameComponent
    (orientation : M.BondOrientationWellFormed) {a b : M.Atom}
    (same : (M.atomBondMultigraph orientation).SameComponent a b) :
    M.SameBondComponentWithin Finset.univ ⟨a, Finset.mem_univ a⟩ ⟨b, Finset.mem_univ b⟩ := by
  induction same with
  | rel a b adjacent => exact Relation.EqvGen.rel _ _ (M.section15AtomBondMultigraph_adjacent orientation adjacent)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Marks transport along the actual original-identity map. The source
degree is in `S`, including fixed ends inherited before the free macro cut. -/
theorem section15Trans_actual_component_marks
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed) {S A : Finset M.Atom} (hAS : A ⊆ S)
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S A).ToyCutIncidenceMap data.incidence)
    (marked : ∀ r : M.AtomIn A, ∃ b : M.AtomIn A,
      M.SameBondComponentWithin A r b ∧ M.degreeIn S b.1 ≤ 3) :
    ∀ r : data.incidence.AtomIn Finset.univ,
      ∃ b : data.incidence.AtomIn Finset.univ,
        data.incidence.SameBondComponentWithin Finset.univ r b ∧
        data.incidence.degreeIn Finset.univ b.1 ≤ 3 := by
  let protoOrientation := M.section15RefinementPiece_bondOrientation hC orientation S A
  let iso := (map.section15BondGraphIso protoOrientation wf.bondOrientation).symm.trans
    (M.section15RefinementBondGraphIso path hC orientation hAS)
  intro r
  obtain ⟨b, hsame, hdegree⟩ := marked (iso.vertexEquiv r.1)
  let q := iso.vertexEquiv.symm b
  have connected := iso.sameComponent_symm_map
    ((M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mpr hsame)
  have connected' : (data.incidence.atomBondMultigraph wf.bondOrientation).SameComponent r.1 q := by
    simpa only [Equiv.symm_apply_apply, q] using connected
  refine ⟨⟨q, Finset.mem_univ q⟩,
    data.incidence.section15AtomBondMultigraph_sameComponent wf.bondOrientation connected', ?_⟩
  have hR := M.toyRefinementPiece_isCMolecule hC S A
  have degree := toyReline_degreeIn map.atoms map.ports map.edges hR (map.isCMolecule hR)
    map.portAtom map.portEdge map.edgeForm Finset.univ (map.atoms.symm q)
  rw [Finset.map_univ_equiv, Equiv.apply_symm_apply,
    M.section15RefinementPiece_initial_degree path hC] at degree
  rw [degree, M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule hC)
    (M.toyFreeAtomEquiv A (map.atoms.symm q)).2]
  have decode : (M.toyFreeAtomEquiv A (map.atoms.symm q)).1 = b.1 := by
    exact congrArg Subtype.val (iso.vertexEquiv.apply_symm_apply b)
  simpa only [decode] using hdegree

/-- Source no-fixed-end data on either side is inherited by the actual
macro/current carrier, port by port. -/
theorem section15Trans_actual_noFixedSide
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (data : MoleculeData)
    (map : (M.toyRefinementPiece S A).ToyCutIncidenceMap data.incidence)
    (side : Side)
    (noFixed : ∀ p : M.Port, M.portAtom p ∈ A → M.portSide p = side →
      M.portForm S p ≠ .nonemptyEnd .fixed) :
    ∀ p : data.incidence.Port, data.incidence.portSide p = side →
      data.incidence.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
  intro port hside hfixed
  obtain ⟨p, rfl⟩ := map.ports.surjective port
  let original := (M.toyFreePortEquiv A p).1
  have retained : M.portAtom original ∈ A :=
    (M.mem_toyFreePiecePorts A _).mp (M.toyFreePortEquiv A p).2
  have side' : M.portSide original = side := by
    simpa only [map.portSide, toyRefinementPiece, M.toyFreePiece_portSide, original] using hside
  have nonfixed : original ∈ M.nonFixedPiecePortsIn S A (M.portAtom original) := by
    rw [M.nonFixedPiecePortsIn_eq path (M.isRegular_of_isCMolecule hC) retained]
    exact (M.mem_nonFixedPortsIn _ _ _).mpr ⟨rfl, noFixed original retained side'⟩
  have form : data.incidence.portForm Finset.univ (map.ports p) = M.piecePortForm S A original := by
    rw [data.incidence.portForm_univ, map.portEdge, map.edgeForm]
    exact M.toyRefinementPiece_initial_form path hC S A p
  exact ((M.mem_nonFixedPiecePortsIn _ _ _ _).mp nonfixed).2 (form ▸ hfixed)

end
end Boltzmann.Molecule.RawIncidence
