module

public import Boltzmann.Molecule.Cutting.ToySelectedState
public import Boltzmann.Molecule.Cutting.ToyComponentCarriers
public import Boltzmann.Molecule.Cutting.ToyForestCount

/-!
# Model II: untouched components retain their original marked atoms

A complement component without a boundary attachment is an entire original
component. Its atom identities and individual degrees stay unchanged, so a
source component with at least two marks is retained by cleanup.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A complement component with no boundary atom is closed under every
neighbor in the original carrier, not just its complement. -/
theorem toy_complement_component_closed_of_no_boundary (M : RawIncidence)
    (S B : Finset M.Atom) (c : M.BondComponent (S \ B))
    (hc : c ∉ Finset.univ.image (M.toyBoundaryComponent S B)) :
    ∀ n ∈ M.toyBondComponentAtoms (S \ B) c, ∀ m ∈ S,
      M.BondAdjacent n m → m ∈ M.toyBondComponentAtoms (S \ B) c := by
  intro n hn m hm hadj
  have hnR := M.toyBondComponentAtoms_subset (S \ B) c hn
  have hnc := (M.toy_mem_bondComponentAtoms (S \ B) c ⟨n, hnR⟩).mp hn
  by_cases hmB : m ∈ B
  · have hnBd : n ∈ M.toyBoundaryAtoms S B :=
      Finset.mem_filter.mpr ⟨hnR, m, hmB, M.bondAdjacent_symm hadj⟩
    exact False.elim (hc (Finset.mem_image.mpr ⟨⟨n, hnBd⟩, Finset.mem_univ _, hnc⟩))
  · have hmR : m ∈ S \ B := Finset.mem_sdiff.mpr ⟨hm, hmB⟩
    have heq : M.atomBondComponent (S \ B) ⟨n, hnR⟩ = M.atomBondComponent (S \ B) ⟨m, hmR⟩ :=
      (M.bondComponentMk_eq_iff (S \ B) _ _).mpr (Relation.EqvGen.rel _ _ hadj)
    exact (M.toy_mem_bondComponentAtoms (S \ B) c ⟨m, hmR⟩).mpr (heq.symm.trans hnc)

/-- An untouched complement component is precisely its original component,
with equality of the literal atom carriers. -/
theorem toy_complement_component_carrier_of_no_boundary (M : RawIncidence)
    (S B : Finset M.Atom) (c : M.BondComponent (S \ B))
    (hc : c ∉ Finset.univ.image (M.toyBoundaryComponent S B)) :
    M.toyBondComponentAtoms (S \ B) c =
      M.toyBondComponentAtoms S (M.toyComplementComponentMap S B c) := by
  induction c using Quotient.inductionOn with
  | _ n =>
      let T := M.toyBondComponentAtoms (S \ B) (M.atomBondComponent (S \ B) n)
      have hnT : n.1 ∈ T := (M.toy_mem_bondComponentAtoms (S \ B) _ n).mpr rfl
      have hTR : T ⊆ S \ B := M.toyBondComponentAtoms_subset _ _
      have hTS : T ⊆ S := hTR.trans Finset.sdiff_subset
      have hclosed := M.toy_complement_component_closed_of_no_boundary S B _ hc
      have h1 := M.toyBondComponentAtoms_restrict_closed hTR
        (fun a ha b hb hab => hclosed a ha b (Finset.mem_sdiff.mp hb).1 hab) ⟨n.1, hnT⟩
      have h2 := M.toyBondComponentAtoms_restrict_closed hTS hclosed ⟨n.1, hnT⟩
      exact h1.symm.trans h2

/-- Every atom in an untouched component retains its actual degree. -/
theorem toy_complement_component_degree_of_no_boundary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S B : Finset M.Atom) (c : M.BondComponent (S \ B))
    (hc : c ∉ Finset.univ.image (M.toyBoundaryComponent S B))
    {n : M.Atom} (hn : n ∈ M.toyBondComponentAtoms (S \ B) c) :
    M.degreeIn (S \ B) n = M.degreeIn S n := by
  have hnR := M.toyBondComponentAtoms_subset (S \ B) c hn
  have hnc := (M.toy_mem_bondComponentAtoms (S \ B) c ⟨n, hnR⟩).mp hn
  apply M.toy_no_boundary_degree_unchanged hpath hC hnR
  rintro ⟨b, hb, hbn⟩
  have hnBd : n ∈ M.toyBoundaryAtoms S B := Finset.mem_filter.mpr ⟨hnR, b, hb, hbn⟩
  exact hc (Finset.mem_image.mpr ⟨⟨n, hnBd⟩, Finset.mem_univ _, hnc⟩)

/-- The marked-atom carrier of an untouched component is unchanged. -/
theorem toy_complement_component_marks_of_no_boundary (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S B : Finset M.Atom) (c : M.BondComponent (S \ B))
    (hc : c ∉ Finset.univ.image (M.toyBoundaryComponent S B)) :
    M.toyBondComponentAtoms (S \ B) c ∩ M.toyDegreeThreeAtoms (S \ B) =
      M.toyBondComponentAtoms S (M.toyComplementComponentMap S B c) ∩ M.toyDegreeThreeAtoms S := by
  rw [← M.toy_complement_component_carrier_of_no_boundary S B c hc]
  ext n
  by_cases hn : n ∈ M.toyBondComponentAtoms (S \ B) c
  · have hnR := M.toyBondComponentAtoms_subset (S \ B) c hn
    have hnS := (Finset.mem_sdiff.mp hnR).1
    simp only [Finset.mem_inter, mem_toyDegreeThreeAtoms, hn, hnR, hnS, true_and,
      M.toy_complement_component_degree_of_no_boundary hpath hC S B c hc hn]
  · simp only [Finset.mem_inter, hn, false_and]

/-- If every source component has at least two marks, every untouched
component belongs to the actual retained family after the cut. -/
theorem toy_untouched_components_retained (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S B : Finset M.Atom)
    (hsource : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    Finset.univ \ Finset.univ.image (M.toyBoundaryComponent S B) ⊆
      M.toyThreeRetainedComponents (S \ B) := by
  intro c hc
  rw [M.mem_toyThreeRetainedComponents,
    M.toy_complement_component_marks_of_no_boundary hpath hC S B c (Finset.mem_sdiff.mp hc).2]
  exact hsource _

end Boltzmann.Molecule.RawIncidence
