module

public import Boltzmann.Molecule.Cutting.ToyThreeCompOne
public import Boltzmann.Molecule.Cutting.ToyRelativeSelection
public import Boltzmann.Molecule.Cutting.ToySelectedState

/-!
# Section 11: selecting the next region in a surviving forest

Lemma 11.16 is applied to an actual component, using the unchanged port
forms and marked atom carrier of that component. Its no-bottom property
then lifts to the complete surviving forest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A current component keeps exactly the current marked atoms belonging to it. -/
theorem toy_component_three_carrier (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (S : Finset M.Atom) (c : M.BondComponent S) :
    M.toyDegreeThreeAtoms (M.toyBondComponentAtoms S c) =
      M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S := by
  rw [M.toyBondComponentAtoms_eq_selected, M.toy_three_selected_components hpath hC]

/-- Every nonempty current forest with at least two marks per component has
an actual connected no-bottom region containing exactly two current marks. -/
theorem toyThreeComp_select_region_exists (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    {S : Finset M.Atom} (hS : S.Nonempty)
    (hnoTop : M.NoCTopFixedEndIn S S)
    (hdegree : ∀ n ∈ S, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (hcomponents : ∀ c : M.BondComponent S,
      2 ≤ (M.toyBondComponentAtoms S c ∩ M.toyDegreeThreeAtoms S).card) :
    ∃ A : Finset M.Atom, M.ToyNoBottomIn S A ∧
      (M.bondSimpleGraph A).Preconnected ∧ (A ∩ M.toyDegreeThreeAtoms S).card = 2 := by
  obtain ⟨n, hn⟩ := hS
  let c := M.atomBondComponent S ⟨n, hn⟩
  let C := M.toyBondComponentAtoms S c
  have hCS := M.toyBondComponentAtoms_subset S c
  have hCtop : M.NoCTopFixedEndIn C C := by
    dsimp only [C]
    rw [M.toyBondComponentAtoms_eq_selected]
    exact M.toy_selected_noTop hpath hC hnoTop {c}
  have hCdegree : ∀ a ∈ C, M.degreeIn C a = 3 ∨ M.degreeIn C a = 4 := by
    intro a ha
    have heq : M.degreeIn C a = M.degreeIn S a := by
      change M.degreeIn (M.toyBondComponentAtoms S c) a = _
      change a ∈ M.toyBondComponentAtoms S c at ha
      rw [M.toyBondComponentAtoms_eq_selected] at ha ⊢
      exact M.toy_degree_selected_components hpath hC S {c} ha
    rw [heq]
    exact hdegree a (hCS ha)
  have hCmarks : 2 ≤ (M.toyDegreeThreeAtoms C).card := by
    rw [M.toy_component_three_carrier hpath hC]
    exact hcomponents c
  obtain ⟨A, hA, hAconn, htwo⟩ := M.toy_lemma1116_relative hpath hacyclic hC htop
    hCtop (M.toyBondComponentAtoms_preconnected S c) hCdegree hCmarks
  refine ⟨A, ⟨hA.1.trans hCS, ?_⟩, hAconn, ?_⟩
  · intro a ha b hb hab
    exact hA.2 a ha b (M.toyBondComponentAtoms_closed S c (hA.1 ha) hb (Or.inl hab)) hab
  · have hinter : A ∩ M.toyDegreeThreeAtoms C = A ∩ M.toyDegreeThreeAtoms S := by
      rw [M.toy_component_three_carrier hpath hC, ← Finset.inter_assoc,
        Finset.inter_eq_left.mpr hA.1]
    rwa [hinter] at htwo

end Boltzmann.Molecule.RawIncidence
