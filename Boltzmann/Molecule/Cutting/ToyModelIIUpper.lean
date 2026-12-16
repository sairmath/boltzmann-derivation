module

public import Boltzmann.Molecule.Cutting.ToyCrossEffects
public import Boltzmann.Molecule.Cutting.ToyMainElementary
public import Boltzmann.Molecule.Cutting.ToyThreeCompOne

/-!
# Model II: the upper carrier after the initial free cut of the lower layer

The original crossing atoms are exactly the degree-three atoms in the
remaining upper carrier. Each crossing atom has one actual lower neighbor;
removing all other lower atoms leaves its degree unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The two original disjoint layers are literal complementary atom sets. -/
theorem ToyTwoLayerStructure.upper_complement
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho) :
    (Finset.univ : Finset M.Atom) \ D = U := by
  ext n
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hn
    have hc : n ∈ U ∪ D := hmodel.cover.symm ▸ Finset.mem_univ n
    exact (Finset.mem_union.mp hc).resolve_right hn
  · intro hn hd
    exact Finset.disjoint_left.mp hmodel.disjoint hn hd

/-- Cutting the lower layer introduces no top fixed end in the upper layer. -/
theorem toyModelII_upper_noTop
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho) : M.NoCTopFixedEndIn U U := by
  have hinit := M.toy_full_initial_noTop hmodel.full U
  have hcut := M.toy_noTop_cut hpath hacyclic hmodel.cMolecule
    (S := Finset.univ) (by simpa only [Finset.univ_inter] using hinit)
    (A := D) (by
      intro p hp q hq
      exact hmodel.noReverseParent p hp q (Finset.mem_inter.mp hq).2)
  simpa only [hmodel.upper_complement, Finset.inter_self] using hcut

/-- An upper atom outside `X` retains all four non-fixed ports. -/
theorem toyModelII_upper_degree_four_of_not_X
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    {n : M.Atom} (hn : n ∈ U) (hnot : n ∉ M.toyX orientation U D) :
    M.degreeIn U n = 4 := by
  have heq := M.toy_degree_cut_of_not_adjacent hpath hmodel.cMolecule
    (hmodel.upper_complement.symm ▸ hn) (by
      intro d hd hadj
      exact M.toy_no_lower_neighbor_of_not_mem_X orientation hmodel.noReverseParent hn hd hnot
        (M.bondAdjacent_symm hadj))
  rw [hmodel.upper_complement, M.degreeIn_univ_eq_degree hpath hacyclic] at heq
  exact heq.trans ((M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hmodel.full n)

/-- A crossing atom becomes degree three after the whole lower layer is
cut. The proof follows its unique original cross-bond neighbor. -/
theorem toyModelII_upper_degree_three_of_X
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    (hcross : M.ToyAtMostOneCross orientation U D)
    {n : M.Atom} (hnX : n ∈ M.toyX orientation U D) :
    M.degreeIn U n = 3 := by
  obtain ⟨hnU, e, he⟩ := (M.mem_toyX orientation U D n).mp hnX
  obtain ⟨hecross, hen⟩ := (M.mem_toyCrossAt orientation U D n e).mp he
  have hmD := ((M.mem_toyCrossBonds orientation U D e).mp hecross).2
  let m := orientation.childAtom e
  have hnm : M.BondAdjacent n m := Or.inl (hen ▸ ⟨e.1, orientation.parentVia_endpoints e⟩)
  have hne : n ≠ m := fun h => Finset.disjoint_left.mp hmodel.disjoint hnU (h.symm ▸ hmD)
  have hnErase : n ∈ (Finset.univ : Finset M.Atom).erase m := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hbounds := M.degreeIn_erase_bounds hpath hacyclic (M.isRegular_of_isCMolecule hmodel.cMolecule)
    hmodel.noTwoOvSegments hne hnErase
  have hnew : (M.newlyFixedPortsAt Finset.univ (Finset.univ.erase m) n).Nonempty := by
    simpa only [Finset.sdiff_singleton_eq_erase] using M.toy_boundary_newlyFixed_nonempty hpath hacyclic
      hmodel.cMolecule (Finset.subset_univ ({m} : Finset M.Atom)) (Finset.mem_singleton_self m)
      (show n ∈ (Finset.univ : Finset M.Atom) \ {m} by simpa using hnErase) (M.bondAdjacent_symm hnm)
  have hsum := M.degreeIn_add_card_newlyFixedPortsAt hpath (M.isRegular_of_isCMolecule hmodel.cMolecule)
    (Finset.erase_subset m Finset.univ) hnErase
  have hpositive := Finset.card_pos.mpr hnew
  have hfour : M.degreeIn Finset.univ n = 4 := by
    rw [M.degreeIn_univ_eq_degree hpath hacyclic]
    exact (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mpr hmodel.full n
  have hthree : M.degreeIn (Finset.univ.erase m) n = 3 := by omega
  have hcarrier : (Finset.univ.erase m) \ (D.erase m) = U := by
    rw [← hmodel.upper_complement]
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    have hm : m ∈ D := hmD
    constructor
    · tauto
    · intro hnot
      exact ⟨fun heq => hnot (heq.symm ▸ hm), fun h => hnot h.2⟩
  have hrest := M.toy_degree_cut_of_not_adjacent hpath hmodel.cMolecule
    (hcarrier.symm ▸ hnU) (by
      intro d hd hadj
      have heq := hcross.lower_neighbor_unique hmodel.noReverseParent hnU
        (Finset.mem_erase.mp hd).2 hmD (M.bondAdjacent_symm hadj) hnm
      exact (Finset.mem_erase.mp hd).1 heq)
  rw [hcarrier] at hrest
  exact hrest.trans hthree

/-- The current upper marked carrier is exactly the original fixed set `X`. -/
theorem toyModelII_upper_three_eq_X
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ}
    (hmodel : M.ToyTwoLayerStructure orientation U D rho)
    (hcross : M.ToyAtMostOneCross orientation U D) :
    M.toyDegreeThreeAtoms U = M.toyX orientation U D := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnU, hn3⟩ := (M.mem_toyDegreeThreeAtoms U n).mp hn
    by_contra hnot
    have hn4 := toyModelII_upper_degree_four_of_not_X hpath hacyclic htop hbottom hmodel hnU hnot
    omega
  · intro hn
    exact (M.mem_toyDegreeThreeAtoms U n).mpr ⟨((M.mem_toyX orientation U D n).mp hn).1,
      toyModelII_upper_degree_three_of_X hpath hacyclic htop hbottom hmodel hcross hn⟩

/-- In a connected carrier every existing component has that exact atom carrier. -/
theorem toyBondComponentAtoms_eq_of_preconnected (M : RawIncidence)
    {S : Finset M.Atom} (hconn : (M.bondSimpleGraph S).Preconnected)
    (c : M.BondComponent S) : M.toyBondComponentAtoms S c = S := by
  induction c using Quotient.inductionOn with
  | _ a =>
      apply Finset.Subset.antisymm (M.toyBondComponentAtoms_subset S _)
      intro n hn
      exact (M.toy_mem_bondComponentAtoms S _ ⟨n, hn⟩).mpr
        (M.toy_atomBondComponent_eq_of_preconnected hconn ⟨n, hn⟩ a)

/-- All initial hypotheses of the actual upper 3COMPUP iteration, derived
from toy model II on its original two-layer incidence carrier. -/
theorem toyModelII_upper_initial
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {orientation : M.BondOrientationWellFormed} {U D : Finset M.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : M.ToyModelII orientation U D rho c) :
    M.NoCTopFixedEndIn U U ∧ (M.bondSimpleGraph U).IsAcyclic ∧
      (∀ n ∈ U, M.degreeIn U n = 3 ∨ M.degreeIn U n = 4) ∧
      (∀ component : M.BondComponent U,
        2 ≤ (M.toyBondComponentAtoms U component ∩ M.toyDegreeThreeAtoms U).card) ∧
      M.toyDegreeThreeAtoms U = M.toyX orientation U D ∧
      (M.bondComponentNumber (M.toyX orientation U D) : ℚ) / 10 ≤ M.toyComponentPotential U := by
  have hthree := toyModelII_upper_three_eq_X hpath hacyclic htop hbottom hmodel.1 hmodel.2.1
  refine ⟨toyModelII_upper_noTop hpath hacyclic hmodel.1, hmodel.1.upperTree.isAcyclic, ?_, ?_, hthree, ?_⟩
  · intro n hn
    by_cases hnX : n ∈ M.toyX orientation U D
    · exact Or.inl (toyModelII_upper_degree_three_of_X hpath hacyclic htop hbottom hmodel.1 hmodel.2.1 hnX)
    · exact Or.inr (toyModelII_upper_degree_four_of_not_X hpath hacyclic htop hbottom hmodel.1 hn hnX)
  · intro component
    rw [M.toyBondComponentAtoms_eq_of_preconnected hmodel.1.upperTree.connected.preconnected,
      Finset.inter_eq_right.mpr (show M.toyDegreeThreeAtoms U ⊆ U from Finset.filter_subset _ _), hthree]
    exact hmodel.2.2.1
  · unfold toyComponentPotential
    rw [hthree]
    have hnonnegative : (0 : ℚ) ≤ (M.bondComponentNumber U : ℚ) / 5 := by positivity
    linarith

end Boltzmann.Molecule.RawIncidence
