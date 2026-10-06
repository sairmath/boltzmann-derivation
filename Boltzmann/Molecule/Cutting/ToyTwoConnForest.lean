module

public import Boltzmann.Molecule.Cutting.ToyTwoConnMono

/-!
# Model III: degree loss inside a lower tree with an ambient upper carrier

The forest carrier is the original lower layer `D`; the degree state is the
whole ambient molecule `R`. Keeping these two carriers separate is essential
because the union of the layers contains cycles. The one-port bound is proved
at each surviving lower atom before any summation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Every lower survivor loses either zero or one degree when a connected
set of lower atoms is removed. The initial degree is the ambient degree. -/
theorem toyTwoConn_lower_degree_after_connected_cut (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    {R D A : Finset M.Atom} (hDR : D ⊆ R) (hAD : A ⊆ D)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    {q : M.Atom} (hq : q ∈ D \ A) :
    M.degreeIn (R \ A) q = M.degreeIn R q ∨
      M.degreeIn (R \ A) q + 1 = M.degreeIn R q := by
  have hqR : q ∈ R \ A := Finset.mem_sdiff.mpr
    ⟨hDR (Finset.mem_sdiff.mp hq).1, (Finset.mem_sdiff.mp hq).2⟩
  by_cases hadj : ∃ a ∈ A, M.BondAdjacent a q
  · obtain ⟨a, ha, haq⟩ := hadj
    exact Or.inr (M.toy_lower_connected_degree_cut hpath hacyclic hC h104
      hDR hAD hforest hAconn ha hq haq)
  · exact Or.inl (M.toy_degree_cut_of_not_adjacent hpath hC hqR
      (fun a ha haq => hadj ⟨a, ha, haq⟩))

/-- A lower survivor adjacent to the connected removed set has degree three
when the original ambient molecule was full (degree four at every atom). -/
theorem toyTwoConn_lower_three_at_boundary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (hfull : M.IsFull) {D A : Finset M.Atom} (hAD : A ⊆ D)
    (hforest : (M.bondSimpleGraph D).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    {a q : M.Atom} (ha : a ∈ A) (hq : q ∈ D \ A)
    (hadj : M.BondAdjacent a q) :
    M.degreeIn (Finset.univ \ A) q = 3 := by
  have hfour : M.degreeIn Finset.univ q = 4 := by
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hfull q
  have hsum := M.toy_lower_connected_degree_cut hpath hacyclic hC h104
    (Finset.subset_univ D) hAD hforest hAconn ha hq hadj
  omega

end Boltzmann.Molecule.RawIncidence
