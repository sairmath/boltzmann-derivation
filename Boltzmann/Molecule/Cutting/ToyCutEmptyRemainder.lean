module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.HardSphere.TruncatedDynamics
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# A zero-atom remainder without empty edges has no complete components

The native component quotient contains all actual edges, including empty
ends. Thus zero atom count alone is insufficient. With the separate
no-empty hypothesis, every possible edge would have a genuine incident
port and therefore an atom, a contradiction. Quotient induction then
eliminates the complete component carrier. No C-only or link assumption
is needed, and no carrier is replaced using an equality of counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

/-- An actual well-formed zero-atom molecule with no empty edges has no
complete edge-incidence component. Both emptiness hypotheses are explicit. -/
theorem toy_emptyRemainder_moleculeComponent_isEmpty (data : MoleculeData)
    (hdata : data.WellFormed) (hatoms : data.incidence.atomCount = 0)
    (hempty : data.incidence.emptyEndEdges = ∅) :
    IsEmpty data.incidence.MoleculeComponent := by
  classical
  have hcard : Fintype.card data.incidence.Atom = 0 := by
    simpa only [Identity.card] using hatoms
  have hatom : IsEmpty data.incidence.Atom := Fintype.card_eq_zero_iff.mp hcard
  refine ⟨fun component => ?_⟩
  refine Quotient.inductionOn component (fun edge => ?_)
  have hne : data.incidence.edgeForm edge ≠ .emptyEnd := by
    intro he
    have hm := (data.incidence.mem_emptyEndEdges edge).mpr he
    rw [hempty] at hm
    exact Finset.notMem_empty edge hm
  obtain ⟨port, _⟩ := (data.incidence.edge_ne_emptyEnd_iff_exists_port
    hdata.linePathWellFormed edge).mp hne
  exact hatom.false (data.incidence.portAtom port)

/-- Zero cardinality of the full native component carrier follows from
the proved absence of components, rather than from atom count alone. -/
theorem toy_emptyRemainder_moleculeComponent_card (data : MoleculeData)
    (hdata : data.WellFormed) (hatoms : data.incidence.atomCount = 0)
    (hempty : data.incidence.emptyEndEdges = ∅) :
    Nat.card data.incidence.MoleculeComponent = 0 := by
  letI := data.toy_emptyRemainder_moleculeComponent_isEmpty hdata hatoms hempty
  exact Nat.card_of_isEmpty

end
end Boltzmann.Molecule.MoleculeData
