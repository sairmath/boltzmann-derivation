module

public import Boltzmann.Molecule.ActualTwoOCutPrefix
public import Boltzmann.Molecule.ActualNormalOThreeCount
public import Boltzmann.Molecule.Definition73FullRealAssociatedCoordinates

/-!
# The first actual O remainder is good in its chosen clock-window subcase

The original event is intersected with the literal first-site/decoded-second-
site clock window. Its image under the original full-real chart supplies the
restriction of the existing Definition 9.4 context. The actual two-cut prefix
and native three-count producer supply every geometric witness internally.
No claim is made that this subcase exhausts or contains the full source event,
or that the remaining records are terminal elementary components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFirstOTimeGood

open Classical RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualTwoOCutPrefix ActualNormalOThreeCount

noncomputable section

private abbrev freeOutput {source target : MoleculeData}
    (first : ODeletion source target) : MoleculeData :=
  generalCutOutputData source first.sourceWellFormed
    (Finset.univ.erase first.site.atom) true

/-- One actual Definition 9.4 time branch on the SAME original coordinates.
The earlier list is exactly the prefix of the constructed two-cut list up
to, but excluding, the first fixed singleton. The arbitrary original event
is only restricted, never assumed to satisfy the clock condition already. -/
theorem first_original_remainder_isGoodThree_of_clock_subcase
    {source target secondTarget : MoleculeData} (first : ODeletion source target) :
    let A := freeOutput first
    ∀ (second : ODeletion A secondTarget) (full : source.IsFull)
      (_shape : (generalCutOutputData source first.sourceWellFormed
        (Finset.univ.erase first.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ)
      {d : ℕ} (epsilon : ℝ)
      (event : Set (Definition73RealAssociatedVariables d source.incidence)),
    let S₁ := Finset.univ.erase first.site.atom
    let n₂ := (generalCutOutputAtomEquiv source first.sourceWellFormed S₁ true
      second.site.atom).val
    let S₂ := S₁.erase n₂
    let C := CutComponent.whole source.incidence
    let X := C.remainder S₁
    let Z := (C.piece S₁).piece S₂
    let afterFirst := CutMolecule.cutAt [C] 0 S₁
    let afterSecond := CutMolecule.cutAt afterFirst 0 S₂
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let window : Set (Definition73RealAssociatedVariables d source.incidence) :=
      {input | |input.2 first.site.atom - input.2 n₂| ≤ epsilon ^ initialLinkUpsilon d}
    let context : GoodnessContext d source.incidence :=
      { epsilon := epsilon
        restriction := chart '' (event ∩ window)
        links := source.links
        layers := source.layers }
    context.IsGoodThree (afterSecond.take ((CutMolecule.optional Z).length + 1)) X := by
  intro A second full shape d epsilon event S₁ n₂ S₂ C X Z afterFirst afterSecond
    chart window context
  obtain ⟨atoms, three, fixed, fixedAtom, _fixedSide, fixedPort, _uniqueFixed⟩ :=
    original_remainder_isThree_and_fixed_port first full shape
  obtain ⟨_legalFirst, _legalSecond, _list, earlierPort, _earlierAtom, earlierLive⟩ :=
    exists_earlier_port_in_two_cut_prefix first second full
  have time : context.TimesNear first.site.atom n₂ := by
    intro state member
    obtain ⟨input, inside, rfl⟩ := member
    change |input.2 first.site.atom - input.2 n₂| ≤ epsilon ^ initialLinkUpsilon d
    exact inside.2
  exact ⟨three, first.site.atom, atoms, fixed, fixedPort, fixedAtom,
    Or.inl ⟨n₂, earlierPort, earlierLive, Or.inl time⟩⟩

end

end Boltzmann.Molecule.ActualFirstOTimeGood
