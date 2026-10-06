module

public import Boltzmann.Molecule.Cutting.Prop132OneConnectionLabels

/-!
# Distinct original M1 atoms have distinct crossing labels

The defining no-intervening-lower-degree-three clause of M1 excludes two
M1 atoms on the same crossing segment. Each original M1 therefore injects
into the actual original family of labels containing M1, furnishing the
M1 term in the later time-ordered charge without a cardinality premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The literal no-intervening-degree-three clause separates different
M1 atoms on every original intact upper-crossing maximal segment. -/
theorem p132_lower_one_atoms_eq_of_common_crossing
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    {n k x : M.Atom} (nOne : n ∈ M.proposition132LowerOneConnections U)
    (kOne : k ∈ M.proposition132LowerOneConnections U) (upper : x ∈ U.upper)
    {e : M.Edge} (intact : M.SegmentIntact U.state e)
    (ne : n ∈ M.segmentAtoms e) (ke : k ∈ M.segmentAtoms e) (xe : x ∈ M.segmentAtoms e) : n = k := by
  classical
  by_contra different
  obtain ⟨nLower, nDegree, f, fIntact, nf, a, aUpper, af, nFirst⟩ := (Finset.mem_filter.mp nOne).2
  obtain ⟨kLower, kDegree, g, gIntact, kg, b, bUpper, bg, kFirst⟩ := (Finset.mem_filter.mp kOne).2
  have sameF := p132_lower_three_crossing_segment_unique path acyclic regular noTwo top bottom
    noReverse noBottom nLower nDegree upper aUpper intact fIntact ne xe nf af
  have sameG := p132_lower_three_crossing_segment_unique path acyclic regular noTwo top bottom
    noReverse noBottom kLower kDegree upper bUpper intact gIntact ke xe kg bg
  have kf : k ∈ M.segmentAtoms f := M.segmentAtoms_congr sameF ▸ ke
  have ng : n ∈ M.segmentAtoms g := M.segmentAtoms_congr sameG ▸ ne
  rcases M.ovParentIn_or_of_common_segment path intact ne ke different with nBefore | kBefore
  · have distinct : b ≠ n := fun equal => Finset.disjoint_left.mp U.disjoint_parts (equal ▸ bUpper) nLower
    have before : M.OvParentIn U.state b n :=
      (M.ovParentIn_or_of_common_segment path gIntact bg ng distinct).resolve_right
        (p1218_not_ovParentIn_lower_upper path noReverse nLower bUpper)
    exact kFirst n nLower ng before nBefore nDegree
  · have distinct : a ≠ k := fun equal => Finset.disjoint_left.mp U.disjoint_parts (equal ▸ aUpper) kLower
    have before : M.OvParentIn U.state a k :=
      (M.ovParentIn_or_of_common_segment path fIntact af kf distinct).resolve_right
        (p1218_not_ovParentIn_lower_upper path noReverse kLower aUpper)
    exact nFirst k kLower kf before kBefore kDegree

/-- Original maximal-segment labels containing at least one M1 atom. -/
noncomputable def proposition132OneConnectionLabels (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.MaximalOvSegment :=
  M.proposition1218StageThreeUpperCrossingSegments U (M.proposition132LowerOneConnections U)

/-- Every original M1 atom injects into its actual crossing-label family.
The source definition and geometry prove the cardinal inequality used in
(13.3); no independent label assignment or numerical bound is assumed. -/
theorem p132_lower_one_card_le_labels
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower) :
    (M.proposition132LowerOneConnections U).card ≤ (M.proposition132OneConnectionLabels U).card := by
  classical
  have existsLabel (n : ↥(M.proposition132LowerOneConnections U)) :
      ∃ label, label ∈ M.proposition1218StageThreeUpperCrossingSegments U {n.1} := by
    obtain ⟨label, equal⟩ := p132_lower_one_exact_one_label path acyclic regular noTwo top bottom
      noReverse noBottom n.2
    exact ⟨label, equal.symm ▸ Finset.mem_singleton_self label⟩
  let selected (n : ↥(M.proposition132LowerOneConnections U)) := Classical.choose (existsLabel n)
  have selectedMember (n : ↥(M.proposition132LowerOneConnections U)) :
      selected n ∈ M.proposition1218StageThreeUpperCrossingSegments U {n.1} := Classical.choose_spec (existsLabel n)
  have inFamily (n : ↥(M.proposition132LowerOneConnections U)) : selected n ∈ M.proposition132OneConnectionLabels U := by
    obtain ⟨e, he, equal⟩ := Finset.mem_image.mp (selectedMember n)
    obtain ⟨_, intact, a, singleton, onSegment, crossing⟩ := Finset.mem_filter.mp he
    have aOne : a ∈ M.proposition132LowerOneConnections U := (Finset.mem_singleton.mp singleton).symm ▸ n.2
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, intact, a, aOne, onSegment, crossing⟩, equal⟩
  let assign (n : ↥(M.proposition132LowerOneConnections U)) : ↥(M.proposition132OneConnectionLabels U) :=
    ⟨selected n, inFamily n⟩
  have injective : Function.Injective assign := by
    intro n k equal
    have labels : selected n = selected k := congrArg Subtype.val equal
    obtain ⟨e, he, eLabel⟩ := Finset.mem_image.mp (selectedMember n)
    obtain ⟨f, hf, fLabel⟩ := Finset.mem_image.mp (selectedMember k)
    obtain ⟨_, intact, a, aSingle, ae, x, xUpper, xe⟩ := Finset.mem_filter.mp he
    obtain ⟨_, _, b, bSingle, bf, _⟩ := Finset.mem_filter.mp hf
    have ne : n.1 ∈ M.segmentAtoms e := (Finset.mem_singleton.mp aSingle) ▸ ae
    have kf : k.1 ∈ M.segmentAtoms f := (Finset.mem_singleton.mp bSingle) ▸ bf
    have same := (p1218_boundary_segmentOf_eq f e).mp (fLabel.trans (labels.symm.trans eLabel.symm))
    have ke : k.1 ∈ M.segmentAtoms e := M.segmentAtoms_congr same ▸ kf
    exact Subtype.ext (p132_lower_one_atoms_eq_of_common_crossing path acyclic regular noTwo top bottom
      noReverse noBottom n.2 k.2 xUpper intact ne ke xe)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective assign injective

end Boltzmann.Molecule.RawIncidence
