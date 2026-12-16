module

public import Boltzmann.Molecule.Cutting.Prop132PairRetention
public import Boltzmann.Molecule.Cutting.Prop132BrokenCrossingSegments

/-!
# Actual crossing-label loss at an original 2CONNUP upper cut

The label family is fixed in the original source and includes M1 and M2.
At each actual upper step, the labels newly broken in the whole state
are incident to its upper atom. Its two original bottom ports give the
capacity two, including when the step removes a lower partner as well.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original crossing family L, with both fixed connection sets. -/
noncomputable def proposition132CrossingLabels (M : RawIncidence)
    (U : M.proposition1217UD) : Finset M.MaximalOvSegment :=
  M.proposition1218StageThreeUpperCrossingSegments U (M.proposition132Connections U)

/-- Original crossing labels incident to the displayed atom. -/
noncomputable def proposition132IncidentLabels (M : RawIncidence)
    (U : M.proposition1217UD) (n : M.Atom) : Finset M.MaximalOvSegment :=
  (M.proposition132CrossingLabels U).filter fun label =>
    ∃ e : M.Edge, M.maximalOvSegmentOf e = label ∧ n ∈ M.segmentAtoms e

/-- Those same original labels still intact in the actual whole state. -/
noncomputable def proposition132IntactLabels (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom) : Finset M.MaximalOvSegment :=
  (M.proposition132CrossingLabels U).filter fun label =>
    ∃ e : M.Edge, M.maximalOvSegmentOf e = label ∧ M.SegmentIntact S e

/-- Exactly the previously intact original labels lost at this cut. -/
noncomputable def proposition132BrokenAtCut (M : RawIncidence)
    (U : M.proposition1217UD) (S B : Finset M.Atom) : Finset M.MaximalOvSegment :=
  M.proposition132IntactLabels U S \ M.proposition132IntactLabels U (S \ B)

/-- An upper atom meets at most two original crossing labels: each is
one of its actual two bottom-port labels. -/
theorem p132_upper_incident_labels_card_le
    (path : M.LinePathWellFormed) (noTwo : M.NoTwoOvSegments)
    (bottom : M.AtomsHaveTwoBottomPorts) {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {n : M.Atom} (upper : n ∈ U.upper) :
    (M.proposition132IncidentLabels U n).card ≤ 2 := by
  classical
  have cover : M.proposition132IncidentLabels U n ⊆
      (M.bottomPortsAt n).image (fun r => M.maximalOvSegmentOf (M.portEdge r)) := by
    intro label member
    obtain ⟨crossing, e, eLabel, onE⟩ := Finset.mem_filter.mp member
    obtain ⟨f, hf, fLabel⟩ := Finset.mem_image.mp crossing
    obtain ⟨_, intact, k, selected, kSegment, _⟩ := Finset.mem_filter.mp hf
    have same := (p1218_boundary_segmentOf_eq e f).mp (eLabel.trans fLabel.symm)
    have onF : n ∈ M.segmentAtoms f := M.segmentAtoms_congr same ▸ onE
    obtain ⟨r, port, sameR, _, _⟩ := p1218_bottomPort_to_lower_of_common_segment
      path noTwo noReverse upper (p132_connections_subset_lower U selected) intact onF kSegment
    exact Finset.mem_image.mpr ⟨r, port,
      ((p1218_boundary_segmentOf_eq f (M.portEdge r)).mpr sameR).symm.trans fLabel⟩
  have bound := (Finset.card_le_card cover).trans Finset.card_image_le
  simpa only [M.card_bottomPortsAt bottom n] using bound

/-- For every segment with an original upper witness, the actual cut
has exactly the upper singleton's intactness effect. Surviving witnesses
are transported by the literal current upper-carrier identity. -/
theorem p132_upper_cut_intact_iff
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
    {e : M.Edge} (crossing : ∃ x ∈ source.upper, x ∈ M.segmentAtoms e) :
    M.SegmentIntact (current.state \ B) e ↔ M.SegmentIntact (current.state \ {m}) e := by
  classical
  cases cut with
  | single _ => rfl
  | pair _ member degree adjacent =>
      constructor
      · intro intact a onSegment
        obtain ⟨alive, notCut⟩ := Finset.mem_sdiff.mp (intact onSegment)
        exact Finset.mem_sdiff.mpr ⟨alive, fun singleton => notCut
          (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp singleton)))⟩
      · intro intact
        obtain ⟨x, xUpper, xSegment⟩ := crossing
        have xCurrent : x ∈ current.upper := by
          rw [upperID]
          exact Finset.mem_inter.mpr ⟨xUpper, (Finset.mem_sdiff.mp (intact xSegment)).1⟩
        exact (p132_pair_breaks_segment_only_at_upper path acyclic regular noTwo top bottom
          noReverse noBottom upper (p132_connection_lower_of_retained lowerID member)
          degree adjacent ⟨x, xCurrent, xSegment⟩).mpr intact

/-- Every label newly broken by an actual upper cut is incident to its
upper atom, even for a pair with an original lower connection. -/
theorem p132_upper_cut_broken_labels_subset
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD}
    (upperID : current.upper = source.upper ∩ current.state)
    (lowerID : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    {m : M.Atom} (upper : m ∈ current.upper) {B : Finset M.Atom}
    (cut : M.proposition132UpperCut source current.state m B) :
    M.proposition132BrokenAtCut source current.state B ⊆ M.proposition132IncidentLabels source m := by
  classical
  intro label member
  obtain ⟨before, after⟩ := Finset.mem_sdiff.mp member
  obtain ⟨original, e, eLabel, intact⟩ := Finset.mem_filter.mp before
  refine Finset.mem_filter.mpr ⟨original, e, eLabel, ?_⟩
  by_contra absent
  have retained : M.SegmentIntact (current.state \ {m}) e := by
    intro a onE
    exact Finset.mem_sdiff.mpr ⟨intact onE,
      fun equal => absent ((Finset.mem_singleton.mp equal) ▸ onE)⟩
  obtain ⟨f, hf, fLabel⟩ := Finset.mem_image.mp original
  obtain ⟨_, _, _, _, _, x, xUpper, onF⟩ := Finset.mem_filter.mp hf
  have same := (p1218_boundary_segmentOf_eq f e).mp (fLabel.trans eLabel.symm)
  have onE : x ∈ M.segmentAtoms e := M.segmentAtoms_congr same ▸ onF
  have preserved := (p132_upper_cut_intact_iff path acyclic regular noTwo top bottom
    upperID lowerID noReverse noBottom upper cut ⟨x, xUpper, onE⟩).mpr retained
  exact after (Finset.mem_filter.mpr ⟨original, e, eLabel, preserved⟩)

/-- The actual whole-state loss has capacity two, derived from source
ports and pair retention rather than supplied as a charging certificate. -/
theorem p132_upper_cut_broken_labels_card_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {source current : M.proposition1217UD}
    (sourceReverse : ∀ a ∈ source.lower, ∀ b ∈ source.upper, ¬ M.Parent a b)
    (upperID : current.upper = source.upper ∩ current.state)
    (lowerID : current.lower = source.lower ∩ current.state)
    (noReverse : ∀ a ∈ current.lower, ∀ b ∈ current.upper, ¬ M.Parent a b)
    (noBottom : M.NoCBottomFixedEndIn current.state current.lower)
    {m : M.Atom} (upper : m ∈ current.upper) {B : Finset M.Atom}
    (cut : M.proposition132UpperCut source current.state m B) :
    (M.proposition132BrokenAtCut source current.state B).card ≤ 2 := by
  have sourceUpper : m ∈ source.upper := by
    rw [upperID] at upper
    exact (Finset.mem_inter.mp upper).1
  exact (Finset.card_le_card (p132_upper_cut_broken_labels_subset path acyclic regular noTwo
    top bottom upperID lowerID noReverse noBottom upper cut)).trans
      (p132_upper_incident_labels_card_le path noTwo bottom sourceReverse sourceUpper)

end Boltzmann.Molecule.RawIncidence
