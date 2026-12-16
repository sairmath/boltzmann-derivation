module

public import Boltzmann.Molecule.Cutting.Prop1218PostCutComponents
public import Boltzmann.Molecule.Cutting.Prop1218FullComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedCarrier
public import Boltzmann.Molecule.Cutting.Option1Run

/-!
# Current marks in the surviving original large carrier

The original large carrier is a union of actual lower components containing
degree-three atoms in the original whole state. After further cuts, every
nonempty current component inside that carrier is still nonfull. Indeed, a
full current component retains all its original adjacent atoms and therefore
contains an original degree-three mark. The degree deletion law forbids that
mark from becoming degree four.

Current lower no-bottom and completed degree-two cleanup then turn this
nonfullness into an actual current degree-three atom in the same surviving
ordinary component. The proof does not assume that an original marked atom
itself survives, and requires neither a cutting history nor a current tree.
No boundary-component bijection or quantitative gain is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- An original component containing a degree-three mark cannot produce a
full surviving component. All degrees are read in their respective whole
states, and the lower carrier may be strictly smaller than either state. -/
theorem p1218_currentComponent_not_full_of_original_mark
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S T L : Finset M.Atom} {a : M.Atom} (subset : T ⊆ S)
    (ha : a ∈ L ∩ T)
    (mark : ∃ b ∈ M.proposition1218StageTwoLowerComponent S L a,
      M.degreeIn S b = 3) :
    ¬ M.r106IsFullIn T (M.proposition1218StageTwoLowerComponent T (L ∩ T) a) := by
  classical
  intro full
  have postFull : M.r106IsFullIn T
      (M.postCutComponentOfAtomIn T (L ∩ T) ⟨a, ha⟩) := by
    rwa [p1218_lowerComponent_eq_postCutComponent ha] at full
  have postEq := p1218_postCutComponent_eq_of_postCutFull hpath htop hbottom postFull
  rw [postEq] at postFull
  have layerEq := p1218_full_layer_component_eq hpath htop hbottom
    (T := T) (U := L) (V := L ∩ T) rfl postFull
  obtain ⟨b, hb, degree⟩ := mark
  have haL : a ∈ L := (Finset.mem_inter.mp ha).1
  have oldPost : b ∈ M.postCutComponentOfAtomIn S L ⟨a, haL⟩ := by
    rwa [p1218_lowerComponent_eq_postCutComponent haL] at hb
  have oldAmbient := M.postCutComponentOfAtomIn_subset_componentOfAtomIn
    S L ⟨a, haL⟩ oldPost
  have currentAmbient : b ∈ M.componentOfAtomIn (L ∩ T) ⟨a, ha⟩ := by
    rw [← layerEq]
    exact oldAmbient
  have currentPost : b ∈ M.postCutComponentOfAtomIn T (L ∩ T) ⟨a, ha⟩ := by
    rw [postEq]
    exact currentAmbient
  have hbT : b ∈ T := (Finset.mem_inter.mp
    (M.postCutComponentOfAtomIn_subset T (L ∩ T) ⟨a, ha⟩ currentPost)).2
  have four := postFull b currentAmbient
  have deletion := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg subset hbT
  omega

/-- Every surviving atom of the fixed original large carrier has a current
degree-three atom in its current ordinary lower component. The original
mark, the nonfullness and the new witness are all produced internally. -/
theorem proposition1218_stageTwo_survivor_mark
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {U : M.proposition1217UD}
    {T : Finset M.Atom} {a : M.Atom} (subset : T ⊆ U.state)
    (noBottom : M.NoCBottomFixedEndIn T (U.lower ∩ T))
    (terminal : ∀ b ∈ U.lower ∩ T, M.degreeIn T b ≠ 2)
    (member : a ∈ M.proposition1218StageTwoLargeCarrier U.state U.lower ∩ T) :
    ∃ b ∈ M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) a,
      M.degreeIn T b = 3 := by
  classical
  obtain ⟨haH, haT⟩ := Finset.mem_inter.mp member
  have haL : a ∈ U.lower := p1218_componentHull_subset U.state U.lower _ haH
  have ha : a ∈ U.lower ∩ T := Finset.mem_inter.mpr ⟨haL, haT⟩
  have marks := p1218_largeCarrier_component_marks haH
  have mark : ∃ b ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a,
      M.degreeIn U.state b = 3 := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega :
      0 < (M.proposition1218StageTwoLowerComponent U.state U.lower a ∩
        M.proposition1218StageTwoDegreeThree U.state U.lower).card)
    obtain ⟨hbComponent, hbThree⟩ := Finset.mem_inter.mp hb
    exact ⟨b, hbComponent, (Finset.mem_filter.mp hbThree).2⟩
  have nonfull := p1218_currentComponent_not_full_of_original_mark
    hpath hreg htop hbottom subset ha mark
  have degreeLower : ∀ b ∈ U.lower ∩ T, 3 ≤ M.degreeIn T b := by
    intro b hb
    have two := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
      (Finset.mem_inter.mp hb).2 hb noBottom
    have notTwo := terminal b hb
    omega
  have postNonfull : ¬ M.r106IsFullIn T
      (M.postCutComponentOfAtomIn T (U.lower ∩ T) ⟨a, ha⟩) := by
    rwa [p1218_lowerComponent_eq_postCutComponent ha] at nonfull
  obtain ⟨b, same, degree⟩ := p1218_nonfull_postCutComponent_degreeThree
    htop hbottom degreeLower postNonfull
  exact ⟨b.1, (p1218_mem_lowerComponent_iff ha b.2).mpr same, degree⟩

end Boltzmann.Molecule.RawIncidence
