module

public import Boltzmann.Molecule.Cutting.Prop132UpperBrokenLabels

/-!
# Simultaneously broken labels are not adjacent in the original auxiliary graph

Two distinct atoms cannot both lie on two distinct maximal ov-segments.
Every label broken at an actual upper step contains its chosen upper
atom, so the step breaks at most one of any original lower atom's
crossing labels. In particular, the two endpoints of an original M2
edge cannot have equal breaking times at an upper step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Labels incident to two different atoms coincide, by the original
no-two-ov-segments property, independently of representative edges. -/
theorem p132_common_incident_labels_eq
    (noTwo : M.NoTwoOvSegments) {U : M.proposition1217UD}
    {m n : M.Atom} (different : m ≠ n) {i j : M.MaximalOvSegment}
    (mi : i ∈ M.proposition132IncidentLabels U m)
    (mj : j ∈ M.proposition132IncidentLabels U m)
    (ni : i ∈ M.proposition132IncidentLabels U n)
    (nj : j ∈ M.proposition132IncidentLabels U n) : i = j := by
  classical
  obtain ⟨_, e, eLabel, me⟩ := Finset.mem_filter.mp mi
  obtain ⟨_, f, fLabel, mf⟩ := Finset.mem_filter.mp mj
  obtain ⟨_, g, gLabel, ng⟩ := Finset.mem_filter.mp ni
  obtain ⟨_, h, hLabel, nh⟩ := Finset.mem_filter.mp nj
  have ge := (p1218_boundary_segmentOf_eq g e).mp (gLabel.trans eLabel.symm)
  have hf := (p1218_boundary_segmentOf_eq h f).mp (hLabel.trans fLabel.symm)
  have ne : n ∈ M.segmentAtoms e := M.segmentAtoms_congr ge ▸ ng
  have nf : n ∈ M.segmentAtoms f := M.segmentAtoms_congr hf ▸ nh
  exact eLabel.symm.trans (((p1218_boundary_segmentOf_eq e f).mpr
    (noTwo m n different e f me ne mf nf)).trans fLabel)

/-- A singleton crossing label is incident to its lower atom whenever
it belongs to the fixed original family. -/
theorem p132_singleton_crossing_label_incident
    {U : M.proposition1217UD} {n : M.Atom} {label : M.MaximalOvSegment}
    (original : label ∈ M.proposition132CrossingLabels U)
    (member : label ∈ M.proposition1218StageThreeUpperCrossingSegments U {n}) :
    label ∈ M.proposition132IncidentLabels U n := by
  classical
  obtain ⟨e, he, equal⟩ := Finset.mem_image.mp member
  obtain ⟨_, _, a, singleton, onSegment, _⟩ := Finset.mem_filter.mp he
  obtain rfl := Finset.mem_singleton.mp singleton
  exact Finset.mem_filter.mpr ⟨original, e, equal, onSegment⟩

/-- An actual upper cut breaks at most one crossing label at any fixed
original lower atom. Hence distinct endpoints of an original M2 edge
cannot be charged to the same upper step. -/
theorem p132_upper_cut_lower_label_inter_card_le_one
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD}
    (upperID : current.upper = source.upper ∩ current.state)
    (lowerID : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    {m : M.Atom} (upper : m ∈ current.upper) {B : Finset M.Atom}
    (cut : M.proposition132UpperCut source current.state m B)
    {n : M.Atom} (lower : n ∈ source.lower) :
    (M.proposition132BrokenAtCut source current.state B ∩
      M.proposition1218StageThreeUpperCrossingSegments source {n}).card ≤ 1 := by
  classical
  have mOriginal : m ∈ source.upper := by
    rw [upperID] at upper
    exact (Finset.mem_inter.mp upper).1
  have different : m ≠ n := fun equal =>
    Finset.disjoint_left.mp source.disjoint_parts (equal ▸ mOriginal) lower
  have cover := p132_upper_cut_broken_labels_subset path acyclic regular noTwo
    top bottom upperID lowerID noReverse noBottom upper cut
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨iBroken, iLower⟩ := Finset.mem_inter.mp hi
  obtain ⟨jBroken, jLower⟩ := Finset.mem_inter.mp hj
  have iUpper := cover iBroken
  have jUpper := cover jBroken
  exact p132_common_incident_labels_eq noTwo different iUpper jUpper
    (p132_singleton_crossing_label_incident (Finset.mem_filter.mp iUpper).1 iLower)
    (p132_singleton_crossing_label_incident (Finset.mem_filter.mp jUpper).1 jLower)

end Boltzmann.Molecule.RawIncidence
