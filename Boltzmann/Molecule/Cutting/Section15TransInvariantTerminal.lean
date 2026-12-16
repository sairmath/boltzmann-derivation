module

public import Boltzmann.Molecule.Cutting.Section15TransInvariantFour
public import Boltzmann.Molecule.Section15ComponentNormalization
public import Boltzmann.Molecule.Cutting.ToyComponentCarriers

/-!
# Terminal TRANS component marks on the original surviving carrier

Locked source: arXiv:2408.07818v3, printed page 182, Proposition 15.6.
The upper region is cut out as free in the final sweeps, so its degrees
must be measured in the preceding whole surviving state `S`, not in the
smaller region `S ∩ A⁺`. We prove precisely this original-carrier mark.
Actual free-cut degree transport and complete sweep-output bookkeeping
remain separate interfaces; this module does not label them completed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A degree-four atom retains every original adjacent atom in the
current whole carrier. No cardinality-only connectivity surrogate is used. -/
theorem section15Trans_full_atom_neighbor_survives
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {a b : M.Atom}
    (hfour : M.degreeIn S a = 4) (hadj : M.BondAdjacent a b) : b ∈ S := by
  obtain ⟨p, hp, hb⟩ := M.exists_port_mem_segmentAtoms_of_ovAdjacent
    (M.ovAdjacent_of_bondAdjacent hadj)
  exact (M.segmentIntact_of_degreeIn_eq_four hpath htop hbottom hfour hp) hb

/-- Every component of the surviving normalized upper set contains an
actual non-full atom, measured BEFORE that upper set is cut out as free. -/
theorem section15Trans_upper_component_mark
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {A S : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    (attached : ∀ a : M.AtomIn w.plus, ∃ b : M.AtomIn w.plus, ∃ c ∈ A,
      M.SameBondComponentWithin w.plus a b ∧ M.Parent b.1 c)
    (hdone : A ∩ S = ∅) (r : M.AtomIn (S ∩ w.plus)) :
    ∃ b : M.AtomIn (S ∩ w.plus), M.SameBondComponentWithin (S ∩ w.plus) r b ∧
      M.degreeIn S b.1 ≤ 3 := by
  let R := S ∩ w.plus
  let component := M.atomBondComponent R r
  let F := M.toyBondComponentAtoms R component
  by_contra hmarked
  have hfull : ∀ a ∈ F, M.degreeIn S a = 4 := by
    intro a ha
    have haR := M.toyBondComponentAtoms_subset R component ha
    have hsame : M.SameBondComponentWithin R r ⟨a, haR⟩ := by
      apply (M.bondComponentMk_eq_iff R r ⟨a, haR⟩).mp
      exact ((M.toy_mem_bondComponentAtoms R component ⟨a, haR⟩).mp ha).symm
    have hnot : ¬ M.degreeIn S a ≤ 3 := fun h => hmarked ⟨⟨a, haR⟩, hsame, h⟩
    have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
    omega
  have hclosed : ∀ a ∈ F, ∀ b ∈ w.plus, M.BondAdjacent a b → b ∈ F := by
    intro a ha b hb hadj
    have hbS := M.section15Trans_full_atom_neighbor_survives hpath htop hbottom (hfull a ha) hadj
    have hbR : b ∈ R := Finset.mem_inter.mpr ⟨hbS, hb⟩
    have haR := M.toyBondComponentAtoms_subset R component ha
    apply (M.toy_mem_bondComponentAtoms R component ⟨b, hbR⟩).mpr
    have hba : M.atomBondComponent R ⟨b, hbR⟩ = M.atomBondComponent R ⟨a, haR⟩ := by
      apply (M.bondComponentMk_eq_iff R _ _).mpr
      exact Relation.EqvGen.rel _ _ (M.bondAdjacent_symm hadj)
    exact hba.trans ((M.toy_mem_bondComponentAtoms R component ⟨a, haR⟩).mp ha)
  obtain ⟨b, c, hc, hrb, hbc⟩ := attached ⟨r.1, (Finset.mem_inter.mp r.2).2⟩
  have hrF : r.1 ∈ F := (M.toy_mem_bondComponentAtoms R component r).mpr rfl
  have hbF : b.1 ∈ F := (M.toy_sameBondComponent_closed_membership hclosed hrb).mp hrF
  have hcS : c ∉ S := by
    intro hcS
    have h := Finset.mem_inter.mpr ⟨hc, hcS⟩
    rw [hdone] at h
    exact Finset.notMem_empty _ h
  have hle := M.toy_degree_le_three_of_missing_neighbor hpath hacyclic hC htop hbottom
    (Finset.mem_univ b.1) (Finset.mem_univ c) hcS (Or.inl hbc)
  have heq := hfull b.1 hbF
  omega

/-- The normalization already constructed in Proposition 15.4(1) supplies
the terminal upper mark automatically. -/
theorem section15Trans_normalized_upper_component_mark
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {A S : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (hdone : A ∩ S = ∅)
    (r : M.AtomIn (S ∩ (M.section15NormalizeTransversal w).plus)) :
    ∃ b : M.AtomIn (S ∩ (M.section15NormalizeTransversal w).plus),
      M.SameBondComponentWithin (S ∩ (M.section15NormalizeTransversal w).plus) r b ∧
        M.degreeIn S b.1 ≤ 3 :=
  M.section15Trans_upper_component_mark hpath hacyclic hC htop hbottom
    (M.section15NormalizeTransversal w) (M.section15AttachedPlus_has_bond w) hdone r

/-- In a connected original molecule, every surviving component after a
genuine deletion contains an actual non-full atom in the fixed remainder. -/
theorem section15Trans_remainder_component_mark
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {S : Finset M.Atom} (hmissing : ∃ a : M.Atom, a ∉ S) (r : M.AtomIn S) :
    ∃ b : M.AtomIn S, M.SameBondComponentWithin S r b ∧ M.degreeIn S b.1 ≤ 3 := by
  obtain ⟨a, ha⟩ := hmissing
  have hp := hconn ⟨a, Finset.mem_univ a⟩ ⟨r.1, Finset.mem_univ r.1⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  have hboundary := M.toy_last_boundary_on_path (A := Finset.univ \ S) hp
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
    (fun h => (Finset.mem_sdiff.mp h).2 r.2)
  obtain ⟨q, ⟨b, hb, hbq⟩, hqr⟩ := hboundary
  have hsub : (Finset.univ : Finset M.Atom) \ (Finset.univ \ S) ⊆ S := by
    intro x hx
    by_contra hnot
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
  have hqr' : M.SameBondComponentWithin S ⟨q.1, hsub q.2⟩ r :=
    M.toy_sameBondComponent_mono hsub hqr
  exact ⟨⟨q.1, hsub q.2⟩, Relation.EqvGen.symm _ _ hqr',
    M.toy_degree_le_three_of_missing_neighbor hpath hacyclic hC htop hbottom
      (Finset.mem_univ q.1) (Finset.mem_univ b) (Finset.mem_sdiff.mp hb).2
      (M.bondAdjacent_symm hbq)⟩

/-- After the upper region has been removed, all lower terminal components
are non-full because the nonempty original base has already been deleted.
The degree is that of the actual fixed remainder, including both deletions. -/
theorem section15Trans_lower_component_mark
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (hconn : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (hne : A.Nonempty) (hdone : A ∩ S = ∅) (r : M.AtomIn (S \ w.plus)) :
    ∃ b : M.AtomIn (S \ w.plus), M.SameBondComponentWithin (S \ w.plus) r b ∧
      M.degreeIn (S \ w.plus) b.1 ≤ 3 := by
  apply M.section15Trans_remainder_component_mark hpath hacyclic hC htop hbottom hconn ?_ r
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ?_⟩
  intro h
  have hmem := Finset.mem_inter.mpr ⟨ha, (Finset.mem_sdiff.mp h).1⟩
  rw [hdone] at hmem
  exact Finset.notMem_empty _ hmem

end
end Boltzmann.Molecule.RawIncidence
