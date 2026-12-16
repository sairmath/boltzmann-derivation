module

public import Boltzmann.Molecule.Cutting.ToyComponentMerge
public import Boltzmann.Molecule.Cutting.ToyThreeClosure

/-!
# Model II: retained components and insertion of new degree-three atoms

The retained family is the literal set of complement components having at
least two degree-three atoms after the connected closure cut. Component
counts are taken only after the actual carrier maps have been proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual components retained by Definition 11.17(5), on a carrier
whose components each have at least one degree-three atom. -/
noncomputable def toyThreeRetainedComponents (M : RawIncidence) (R : Finset M.Atom) :
    Finset (M.BondComponent R) :=
  Finset.univ.filter fun c =>
    2 ≤ (M.toyBondComponentAtoms R c ∩ M.toyDegreeThreeAtoms R).card

/-- The surviving atom carrier after the one-mark components are removed. -/
noncomputable def toyThreeRetainedAtoms (M : RawIncidence) (R : Finset M.Atom) :
    Finset M.Atom := M.toySelectedComponentAtoms R (M.toyThreeRetainedComponents R)

/-- Membership in the retained family is the literal count in that component. -/
@[simp] theorem mem_toyThreeRetainedComponents (M : RawIncidence) (R : Finset M.Atom)
    (c : M.BondComponent R) :
    c ∈ M.toyThreeRetainedComponents R ↔
      2 ≤ (M.toyBondComponentAtoms R c ∩ M.toyDegreeThreeAtoms R).card := by
  simp [toyThreeRetainedComponents]

/-- Adding a finite set of actual degree-three atoms costs at most two
old components per added atom. Each local bound uses its actual live ports. -/
theorem toy_degreeThree_union_component_drop (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {R T Q : Finset M.Atom}
    (hTR : T ⊆ R) (hQR : Q ⊆ R)
    (hdegree : ∀ q ∈ Q, M.degreeIn R q = 3) :
    (M.bondComponentNumber T : ℤ) - M.bondComponentNumber (T ∪ Q) ≤ 2 * Q.card := by
  induction Q using Finset.induction_on generalizing T with
  | empty => simp
  | @insert q Q hq ih =>
      have hqR := hQR (Finset.mem_insert_self _ _)
      have hQ : Q ⊆ R := (Finset.subset_insert _ _).trans hQR
      have hdq := hdegree q (Finset.mem_insert_self _ _)
      have hds : ∀ a ∈ Q, M.degreeIn R a = 3 := fun a ha => hdegree a (Finset.mem_insert_of_mem ha)
      by_cases hqT : q ∈ T
      · have htail := ih hTR hQ hds
        rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hqT)]
        rw [Finset.card_insert_of_notMem hq]
        omega
      · have hhead := M.toy_degreeThree_insertion_component_drop hpath hacyclic hC hTR hqR hqT hdq
        have htail := ih (Finset.insert_subset_iff.mpr ⟨hqR, hTR⟩) hQ hds
        rw [Finset.insert_union] at htail
        rw [Finset.union_insert, Finset.card_insert_of_notMem hq]
        omega

/-- Complementing a selected family of whole components complements its
actual atom carrier within the original carrier. -/
theorem toySelectedComponentAtoms_compl (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S)) :
    M.toySelectedComponentAtoms S (Finset.univ \ C) =
      S \ M.toySelectedComponentAtoms S C := by
  ext n
  by_cases hn : n ∈ S
  · simp only [M.mem_toySelectedComponentAtoms S _ ⟨n, hn⟩,
      Finset.mem_sdiff, Finset.mem_univ, true_and, hn]
  · have hnot (E : Finset (M.BondComponent S)) : n ∉ M.toySelectedComponentAtoms S E :=
        fun h => hn (M.toySelectedComponentAtoms_subset S E h)
    simp only [hnot, Finset.mem_sdiff, hn, false_and]

/-- Removing exactly a family of old marked components gives the exact
old-component partition before any new degree-three atom is inserted. -/
theorem toyThreeClosure_old_component_partition (M : RawIncidence)
    (S A : Finset M.Atom) :
    M.bondComponentNumber (M.toyDegreeThreeAtoms S) =
      (M.toyThreeAdjacentComponents S A).card +
        M.bondComponentNumber (M.toyDegreeThreeAtoms S \ M.toyThreeClosure S A) := by
  have hcarrier : M.toyDegreeThreeAtoms S \ M.toyThreeClosure S A =
      M.toySelectedComponentAtoms (M.toyDegreeThreeAtoms S)
        (Finset.univ \ M.toyThreeAdjacentComponents S A) := by
    rw [M.toySelectedComponentAtoms_compl, ← M.toyThreeClosure_inter_three]
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hcarrier, M.toy_componentNumber_selected_eq]
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (M.toyThreeAdjacentComponents S A))
  change (Finset.univ : Finset (M.BondComponent (M.toyDegreeThreeAtoms S))).card = _
  omega

end Boltzmann.Molecule.RawIncidence
