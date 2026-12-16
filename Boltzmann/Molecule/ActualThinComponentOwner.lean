module

public import Boltzmann.Molecule.ActualComponentTreeSplitting
public import Boltzmann.Molecule.Cutting.Definition128

/-!
# The actual complete component used by the pure thin-layer construction

Definition 12.8(2) and Proposition 12.9, proof Parts 2--3, printed
pages 137--138 of the locked arXiv:2408.07818v3 paper. On the CURRENT
well-formed molecule, the whole-atom bond component of an atom is exactly
the atom set of its actual complete edge-incidence component. Parent
steps preserve the literal complete-component owner; the converse uses
the proved connectedness of that same complete component's atom set.

Consequently a proved cap for every actual complete component supplies
the exact rank input required by `def128ThinIndex` with `T = univ`.
This uses only the pure thin-layer postprocessing on the current carrier,
not the old ambient-erasure process or `LayerData.Refinement`.
There is no global no-empty, fullness, all-C, or forest premise. Isolated
empty-edge components are not removed; they simply own no atom. The
actual cut, its component cap, and the positive exact-cluster criterion
are supplied/proved separately by their existing actual consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

noncomputable section

private theorem component_atoms_mem_iff_owner
    {data : MoleculeData} (wf : data.WellFormed)
    (component : data.incidence.MoleculeComponent) (atom : data.incidence.Atom) :
    atom ∈ data.incidence.moleculeComponentAtoms component ↔
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom = component := by
  rw [data.incidence.mem_moleculeComponentAtoms]
  constructor
  · rintro ⟨edge, side, owner, incident⟩
    exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wf.atomsHaveTwoBottomPorts atom side edge incident).symm.trans owner
  · intro owner
    exact ⟨data.incidence.portEdge
        (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom).first,
      .bottom, owner, RawIncidence.edgeAtAtomOnBottom_portEdge
        (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom).first_mem⟩

private theorem owner_eq_of_parent
    {data : MoleculeData} (wf : data.WellFormed)
    {first second : data.incidence.Atom} (parent : data.incidence.Parent first second) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts first =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts second := by
  obtain ⟨edge, _, firstIncident, secondIncident⟩ := parent
  exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
    wf.atomsHaveTwoBottomPorts first .bottom edge firstIncident).symm.trans
      (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
        wf.atomsHaveTwoBottomPorts second .top edge secondIncident)

private theorem owner_eq_of_same_bond_component
    {data : MoleculeData} (wf : data.WellFormed)
    {first second : data.incidence.AtomIn Finset.univ}
    (connected : data.incidence.SameBondComponentWithin Finset.univ first second) :
    data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts first.1 =
      data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts second.1 := by
  induction connected with
  | rel first second adjacent =>
      rcases adjacent with parent | parent
      · exact owner_eq_of_parent wf parent
      · exact (owner_eq_of_parent wf parent).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

/-- The pure thin-layer component is the SAME actual complete component's
atom set, for general well-formed mixed C/O data including empty edges.
No equivalence onto atom-free components is claimed or needed. -/
theorem def128CompOf_univ_eq_moleculeComponentAtoms
    {data : MoleculeData} (wf : data.WellFormed) (atom : data.incidence.Atom) :
    data.incidence.def128CompOf Finset.univ atom =
      data.incidence.moleculeComponentAtoms
        (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom) := by
  classical
  ext other
  rw [data.incidence.def128_mem_compOf, component_atoms_mem_iff_owner wf]
  constructor
  · rintro ⟨_, _, connected⟩
    exact owner_eq_of_same_bond_component wf connected
  · intro owner
    have otherMem := (component_atoms_mem_iff_owner wf
      (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom) other).mpr owner
    have atomMem := (component_atoms_mem_iff_owner wf
      (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom) atom).mpr rfl
    have connected := wf.lemma127IsConnectedIn_moleculeComponentAtoms
      (data.incidence.moleculeComponentOfAtom wf.atomsHaveTwoBottomPorts atom)
      ⟨other, otherMem⟩ ⟨atom, atomMem⟩
    exact ⟨Finset.mem_univ other, Finset.mem_univ atom,
      data.incidence.lemma127_sameBondComponentWithin_mono
        (Finset.subset_univ _) connected⟩

/-- An actual all-complete-component cap supplies exactly the `hrank`
argument of the existing pure `def128ThinIndex` on the current molecule.
The component identification is proved, and the cap itself is unchanged. -/
theorem def128_componentRank_le_of_componentCap
    {data : MoleculeData} (wf : data.WellFormed) (gamma : ℕ)
    (cap : ∀ component : data.incidence.MoleculeComponent,
      data.incidence.moleculeComponentRecollisionNumber wf.bondOrientation component ≤
        (gamma : ℤ)) :
    ∀ atom ∈ (Finset.univ : Finset data.incidence.Atom),
      data.incidence.IsCyclic wf.bondOrientation
        (data.incidence.def128CompOf Finset.univ atom) →
      data.incidence.recollisionNumber wf.bondOrientation
        (data.incidence.def128CompOf Finset.univ atom) ≤ (gamma : ℤ) := by
  intro atom _ _
  rw [wf.def128CompOf_univ_eq_moleculeComponentAtoms atom]
  exact cap _

end

end Boltzmann.Molecule.MoleculeData.WellFormed
