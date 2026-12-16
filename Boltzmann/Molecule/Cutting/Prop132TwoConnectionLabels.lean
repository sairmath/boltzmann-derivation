module

public import Boltzmann.Molecule.Cutting.Prop132IncidenceForestCount

/-!
# Proposition 13.2: two original segment endpoints per lower M2 atom

Each literal lower two-connection has exactly two upper-crossing maximal
segment labels. Restricting to atoms whose two endpoints lie in any given
label family and applying the original incidence forest gives the actual
internal-edge bound, without assuming the auxiliary graph is a forest.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Every original M2 atom has exactly two distinct upper-crossing labels;
the labels are supplied by its source witnesses, and exhaustivity follows
from the actual two top ports. -/
theorem p132_lowerTwo_exact_two_labels
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n : M.Atom} (seed : M.proposition132LowerTwoConnection U n) :
    ∃ i j : M.MaximalOvSegment, i ≠ j ∧
      M.proposition1218StageThreeUpperCrossingSegments U {n} = {i, j} := by
  classical
  obtain ⟨lower, e, f, lines, b, hb, c, hc, _, ie, iff, ne, be, nf, cf⟩ := seed
  have different : M.maximalOvSegmentOf e ≠ M.maximalOvSegmentOf f := by
    intro equal
    exact lines (M.lineOfEdge_eq_of_sameMaximalOvSegment ((p1218_boundary_segmentOf_eq e f).mp equal))
  have eMember : M.maximalOvSegmentOf e ∈ M.proposition1218StageThreeUpperCrossingSegments U {n} :=
    Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ie, n, Finset.mem_singleton_self _, ne, b, hb, be⟩, rfl⟩
  have fMember : M.maximalOvSegmentOf f ∈ M.proposition1218StageThreeUpperCrossingSegments U {n} :=
    Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, iff, n, Finset.mem_singleton_self _, nf, c, hc, cf⟩, rfl⟩
  have bound := p1218_upperCrossingSegments_card_le path noTwo top noReverse
    (Finset.singleton_subset_iff.mpr lower)
  refine ⟨M.maximalOvSegmentOf e, M.maximalOvSegmentOf f, different, Eq.symm ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨eMember, Finset.singleton_subset_iff.mpr fMember⟩
  · simpa only [Finset.card_pair different, Finset.card_singleton, Nat.mul_one] using bound

/-- A singleton upper-crossing label gives the original incidence edge
at that lower atom. No chosen representative changes its support. -/
theorem p132_singleton_label_support
    {U : M.proposition1217UD} {n : M.Atom} (lower : n ∈ U.lower)
    {label : M.MaximalOvSegment}
    (member : label ∈ M.proposition1218StageThreeUpperCrossingSegments U {n}) :
    (⟨n, lower⟩ : M.AtomIn U.lower) ∈ M.proposition1218BoundarySegmentSupport U label := by
  classical
  obtain ⟨e, he, equal⟩ := Finset.mem_image.mp member
  obtain ⟨_, intact, a, singleton, onSegment, _⟩ := Finset.mem_filter.mp he
  obtain rfl := Finset.mem_singleton.mp singleton
  exact ⟨e, equal, intact, onSegment⟩

/-- Original two-connections whose two endpoints lie in a label family
are the auxiliary graph's actual internal edge identities. -/
noncomputable def proposition132InternalTwoConnections (M : RawIncidence)
    (U : M.proposition1217UD) (labels : Finset M.MaximalOvSegment) : Finset M.Atom := by
  classical
  exact (M.proposition132LowerTwoConnections U).filter
    (fun n => M.proposition1218StageThreeUpperCrossingSegments U {n} ⊆ labels)

/-- The number of internal M2 edge identities is at most the number of
original segment vertices, by restriction of the actual lower forest. -/
theorem p132_internal_twoConnections_card_le
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} (forest : M.IsForestIn hbond U.lower)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (labels : Finset M.MaximalOvSegment) :
    (M.proposition132InternalTwoConnections U labels).card ≤ labels.card := by
  classical
  have source {a : M.Atom} (member : a ∈ M.proposition132InternalTwoConnections U labels) :
      M.proposition132LowerTwoConnection U a ∧
        M.proposition1218StageThreeUpperCrossingSegments U {a} ⊆ labels := by
    obtain ⟨selected, covered⟩ := Finset.mem_filter.mp member
    exact ⟨(p132_mem_lowerTwoConnections U a).mp selected, covered⟩
  apply p132_lower_two_segment_card_le path noTwo hbond forest noReverse
    (M.proposition132InternalTwoConnections U labels) (fun _ member => (source member).1.1) labels
  intro a
  obtain ⟨seed, covered⟩ := source a.2
  obtain ⟨i, j, different, exactLabels⟩ := p132_lowerTwo_exact_two_labels path noTwo top noReverse seed
  have iMember : i ∈ M.proposition1218StageThreeUpperCrossingSegments U {a.1} := by
    rw [exactLabels]
    exact Finset.mem_insert_self _ _
  have jMember : j ∈ M.proposition1218StageThreeUpperCrossingSegments U {a.1} := by
    rw [exactLabels]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact ⟨i, covered iMember, j, covered jMember, different,
    p132_singleton_label_support seed.1 iMember, p132_singleton_label_support seed.1 jMember⟩

end Boltzmann.Molecule.RawIncidence
