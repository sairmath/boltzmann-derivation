module

public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocessInvariant
public import Boltzmann.Molecule.Cutting.ToyComponentMerge

/-!
# Section 15: the preprocessing degree-three boundary count

Locked source: arXiv:2408.07818v3, proof of Proposition 15.10, page 185.
A surviving degree-three atom has genuinely lost a port from the original
full state, hence is adjacent to a removed atom. Original valence four bounds
the union of those neighbor sets. This proves the printed `4(|Z₀|+|X₀⁺|)`
bound on the actual degree-three set after the constructed preprocessing.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Actual degree-three base atoms in the terminal full original carrier. -/
def section15MaintrPreprocessZ (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Finset M.Atom :=
  (A ∩ (M.section15MaintrPreprocess orientation A).2).filter
    (fun n => M.degreeIn (M.section15MaintrPreprocess orientation A).2 n = 3)

/-- Removing `C` from a full all-C molecule creates degree-three atoms only
at actual neighbors of `C`. Counting live original ports yields valence four. -/
theorem section15_degreeThree_cut_card_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (A C : Finset M.Atom) :
    ((A ∩ (Finset.univ \ C)).filter
      (fun n => M.degreeIn (Finset.univ \ C) n = 3)).card ≤ 4 * C.card := by
  let neighbors := fun a => Finset.univ.filter (fun n => M.BondAdjacent a n)
  have reaches : (A ∩ (Finset.univ \ C)).filter
      (fun n => M.degreeIn (Finset.univ \ C) n = 3) ⊆ C.biUnion neighbors := by
    intro n hn
    obtain ⟨inBase, degree⟩ := Finset.mem_filter.mp hn
    have member := (Finset.mem_inter.mp inBase).2
    have oldDegree : M.degreeIn Finset.univ n = 4 := by
      rw [M.degreeIn_univ_eq_degree path acyclic]
      exact (M.forall_degree_eq_four_iff_isFull path acyclic top bottom).mpr full n
    have law := M.degreeIn_add_card_newlyFixedPortsAt path
      (M.isRegular_of_isCMolecule allC) Finset.sdiff_subset member
    have positive : 0 < (M.newlyFixedPortsAt Finset.univ (Finset.univ \ C) n).card := by
      omega
    obtain ⟨p, port⟩ := Finset.card_pos.mp positive
    obtain ⟨a, removed, adjacent, _⟩ := M.toy_newlyFixed_cut_neighbor path allC member port
    exact Finset.mem_biUnion.mpr ⟨a, removed,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, adjacent⟩⟩
  calc
    _ ≤ (C.biUnion neighbors).card := Finset.card_le_card reaches
    _ ≤ ∑ a ∈ C, (neighbors a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ C, 4 := by
      apply Finset.sum_le_sum
      intro a _
      have bound := M.toy_neighbor_card_le_degreeIn path acyclic allC
        (S := Finset.univ) (q := a) (Finset.mem_univ _)
      have valence := M.degreeIn_add_card_fixedPortsIn top bottom Finset.univ a
      change (neighbors a).card ≤ _ at bound
      omega
    _ = 4 * C.card := by simp [Nat.mul_comm]

/-- The source's exact degree-three boundary estimate after Option 2(1). -/
theorem section15MaintrPreprocessZ_card_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    (M.section15MaintrPreprocessZ orientation A).card ≤
      4 * ((M.section15MaintrPreprocessZ0 orientation A).card +
        (M.section15XPlusZero orientation A).card) := by
  have bound := M.section15_degreeThree_cut_card_le path acyclic allC full top bottom A
    (M.section15XPlusZero orientation A ∪ M.section15MaintrPreprocessZ0 orientation A)
  rw [← M.section15MaintrPreprocess_remaining] at bound
  have unionBound := Finset.card_union_le (M.section15XPlusZero orientation A)
    (M.section15MaintrPreprocessZ0 orientation A)
  change (M.section15MaintrPreprocessZ orientation A).card ≤ _ at bound
  omega

end

end Boltzmann.Molecule.RawIncidence
