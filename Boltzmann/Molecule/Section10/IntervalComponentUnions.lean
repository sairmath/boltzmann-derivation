module

public import Boltzmann.Molecule.Section10.IntervalCarriers
public import Boltzmann.Molecule.Cutting.ToyComponentCount
public import Boltzmann.Molecule.Cutting.ToyLayerPaths

/-!
# Remark 10.5: unions of actual interval components

Locked source: arXiv:2408.07818v3, printed page 98 and Figure 19.
The union is the existing `toySelectedComponentAtoms`, indexed by the original
induced bond-component quotient. Its line convexity follows from interval
convexity and path closure of component unions. No component-connectivity or
line-convexity conclusion is added to molecule membership.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

variable {M : RawIncidence}

/-- Actual particle-line intersections of every layer interval are connected
inside the original induced bond graph. Atomless lines require no witness. -/
theorem section10IntervalAtoms_sameLine_connected (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected) (line : M.Line)
    (first second : M.AtomIn (data.section10IntervalAtoms I))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    M.SameBondComponentWithin (data.section10IntervalAtoms I) first second :=
  data.toy_sameLine_connected_of_layer_convex hdata hpath _
    (data.section10IntervalAtoms_layer_convex hI) line first second hfirst hsecond


/-- Remark 10.5's component-union case: two selected atoms on the same
original particle line are connected inside the selected component union. -/
theorem section10IntervalComponentUnion_sameLine_connected (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected)
    (components : Finset (M.BondComponent (data.section10IntervalAtoms I)))
    (line : M.Line)
    (first second : M.AtomIn
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    M.SameBondComponentWithin
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components) first second := by
  have sub := M.toySelectedComponentAtoms_subset (data.section10IntervalAtoms I) components
  have connected := data.section10IntervalAtoms_sameLine_connected hdata hpath hI line
    ⟨first.1, sub first.2⟩ ⟨second.1, sub second.2⟩ hfirst hsecond
  exact M.toy_sameBondComponent_restrict_closed
    (fun _ hn _ hm hnm => M.toySelectedComponentAtoms_closed _ components hn hm hnm)
    connected first.2 second.2

/-- The exact positions selected by a union of interval components form an
interval in every complete original line traversal. This is the first
sentence of Remark 10.5, with literal intermediate atom identities. -/
theorem section10IntervalComponentUnion_traversalIndex_ordConnected
    (data : LayerData M) (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected)
    (components : Finset (M.BondComponent (data.section10IntervalAtoms I)))
    (line : M.Line) {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (complete : walk.edges.toFinset = M.edgesOfLine line) :
    Set.OrdConnected {index : Fin walk.atoms.length |
      walk.atoms.get index ∈
        M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components} := by
  refine ⟨?_⟩
  intro first hfirst last hlast middle between
  have sub := M.toySelectedComponentAtoms_subset (data.section10IntervalAtoms I) components
  have hmiddle := (data.section10IntervalAtoms_traversalIndex_ordConnected
    hdata hI walk).out (sub hfirst) (sub hlast) between
  change walk.atoms.get middle ∈ data.section10IntervalAtoms I at hmiddle
  have onLine (index : Fin walk.atoms.length) :
      M.AtomOnLine (walk.atoms.get index) line := by
    exact (M.mem_atomsOnLine line _).mp
      (M.traversal_atoms_subset_atomsOnLine line walk complete
        (List.mem_toFinset.mpr (List.get_mem _ _)))
  have connected := data.section10IntervalAtoms_sameLine_connected hdata hpath hI line
    ⟨_, sub hfirst⟩ ⟨_, hmiddle⟩ (onLine first) (onLine middle)
  have same : M.atomBondComponent (data.section10IntervalAtoms I)
      ⟨walk.atoms.get first, sub hfirst⟩ =
        M.atomBondComponent (data.section10IntervalAtoms I)
          ⟨walk.atoms.get middle, hmiddle⟩ :=
    (M.bondComponentMk_eq_iff _ _ _).mpr connected
  apply (M.mem_toySelectedComponentAtoms _ components ⟨_, hmiddle⟩).mpr
  rw [← same]
  exact (M.mem_toySelectedComponentAtoms _ components ⟨_, sub hfirst⟩).mp hfirst

/-- One original particle line meets at most one original component of the
selected union. The two atoms may coincide, and no atom is required on an
empty line. -/
theorem section10IntervalComponentUnion_component_unique (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected)
    (components : Finset (M.BondComponent (data.section10IntervalAtoms I)))
    (line : M.Line)
    (first second : M.AtomIn
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    M.atomBondComponent _ first = M.atomBondComponent _ second :=
  (M.bondComponentMk_eq_iff _ _ _).mpr
    (data.section10IntervalComponentUnion_sameLine_connected
      hdata hpath hI components line first second hfirst hsecond)

/-- The same uniqueness assertion on the literal multigraph component
carrier consumed by Section 11, with every original bond identity retained. -/
theorem section10IntervalComponentUnion_multigraph_component_unique (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected)
    (components : Finset (M.BondComponent (data.section10IntervalAtoms I)))
    (line : M.Line)
    (first second : (M.inducedBondMultigraph orientation
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components)).Component)
    (hfirst : data.LineMeetsToyComponent orientation
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components) first line)
    (hsecond : data.LineMeetsToyComponent orientation
      (M.toySelectedComponentAtoms (data.section10IntervalAtoms I) components) second line) :
    first = second := by
  obtain ⟨a, ha, haline⟩ := hfirst
  obtain ⟨b, hb, hbline⟩ := hsecond
  have connected := data.section10IntervalComponentUnion_sameLine_connected
    hdata hpath hI components line a b haline hbline
  exact ha.symm.trans
    (((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr connected)) |>.trans hb

/-- Remark 10.5(i) for the layer interval itself, on its original component
quotient. -/
theorem section10IntervalAtoms_component_unique (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    {I : Set ℕ} (hI : I.OrdConnected) (line : M.Line)
    (first second : M.AtomIn (data.section10IntervalAtoms I))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    M.atomBondComponent _ first = M.atomBondComponent _ second :=
  (M.bondComponentMk_eq_iff _ _ _).mpr
    (data.section10IntervalAtoms_sameLine_connected hdata hpath hI line first second hfirst hsecond)

end
end Boltzmann.Molecule.LayerData
