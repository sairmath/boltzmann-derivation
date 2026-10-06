module

public import Boltzmann.Molecule.Cutting.Prop132OneBoundaryCharge
public import Boltzmann.Molecule.Cutting.Prop132UpperBreakSeparation
public import Boltzmann.Molecule.Cutting.Prop132SegmentDegreeCharge

/-!
# Actual last-endpoint loss of original auxiliary M2 edges

An original edge remains pending while at least one of its crossing
labels is intact. When an actual upper step finishes that edge, one
endpoint is newly broken and the other was broken strictly earlier:
actual upper cuts cannot break both at once. Hence every completed edge
is incident to an actually lost chargeable label of that step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A fixed family of original M2 edge identities still has at least one
intact endpoint in the displayed whole state. -/
noncomputable def proposition132PendingTwoConnections (M : RawIncidence)
    (source : M.proposition1217UD) (edges : Finset M.Atom) (S : Finset M.Atom) : Finset M.Atom :=
  edges.filter fun n =>
    (M.proposition1218StageThreeUpperCrossingSegments source {n} ∩ M.proposition132IntactLabels source S).Nonempty

/-- Pending original edges decrease under actual state restriction. -/
theorem p132_pending_two_mono (source : M.proposition1217UD) (edges : Finset M.Atom)
    {S T : Finset M.Atom} (subset : T ⊆ S) :
    M.proposition132PendingTwoConnections source edges T ⊆ M.proposition132PendingTwoConnections source edges S := by
  intro n member
  obtain ⟨selected, label, endpoint⟩ := Finset.mem_filter.mp member
  obtain ⟨atAtom, intact⟩ := Finset.mem_inter.mp endpoint
  exact Finset.mem_filter.mpr ⟨selected, label,
    Finset.mem_inter.mpr ⟨atAtom, p132_intact_labels_mono source subset intact⟩⟩

/-- An original M2 edge completed at this actual upper step has a newly
broken chargeable endpoint. The other endpoint was already broken, by
the actual no-simultaneous-break result, not an imposed breaking order. -/
theorem p132_completed_two_has_chargeable_endpoint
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
    (cut : M.proposition132UpperCut source current.state m B)
    {edges : Finset M.Atom} (originalEdges : edges ⊆ M.proposition132LowerTwoConnections source)
    {k : M.Atom}
    (finished : k ∈ M.proposition132PendingTwoConnections source edges current.state \
      M.proposition132PendingTwoConnections source edges (current.state \ B)) :
    ∃ label ∈ M.proposition132BrokenAtCut source current.state B ∩
        M.proposition132ChargeableLabels source current.state,
      label ∈ M.proposition1218StageThreeUpperCrossingSegments source {k} := by
  classical
  obtain ⟨before, after⟩ := Finset.mem_sdiff.mp finished
  obtain ⟨edge, label, endpoint⟩ := Finset.mem_filter.mp before
  obtain ⟨incident, intact⟩ := Finset.mem_inter.mp endpoint
  have selected := originalEdges edge
  have gone : ∀ endpoint ∈ M.proposition1218StageThreeUpperCrossingSegments source {k},
      endpoint ∉ M.proposition132IntactLabels source (current.state \ B) := by
    intro endpoint atAtom survives
    exact after (Finset.mem_filter.mpr ⟨edge, endpoint, Finset.mem_inter.mpr ⟨atAtom, survives⟩⟩)
  have lost : label ∈ M.proposition132BrokenAtCut source current.state B :=
    Finset.mem_sdiff.mpr ⟨intact, gone label incident⟩
  obtain ⟨i, j, different, ends⟩ := p132_lowerTwo_exact_two_labels path noTwo top sourceReverse
    ((p132_mem_lowerTwoConnections source k).mp selected)
  have other : ∃ other ∈ M.proposition1218StageThreeUpperCrossingSegments source {k}, other ≠ label := by
    rw [ends] at incident ⊢
    rcases Finset.mem_insert.mp incident with equal | singleton
    · exact ⟨j, by simp, equal ▸ different.symm⟩
    · have equal := Finset.mem_singleton.mp singleton
      exact ⟨i, by simp, equal ▸ different⟩
  obtain ⟨other, otherIncident, distinct⟩ := other
  have earlier : other ∉ M.proposition132IntactLabels source current.state := by
    intro stillIntact
    have otherLost : other ∈ M.proposition132BrokenAtCut source current.state B :=
      Finset.mem_sdiff.mpr ⟨stillIntact, gone other otherIncident⟩
    have count := p132_upper_cut_lower_label_inter_card_le_one path acyclic regular noTwo top bottom
      upperID lowerID noReverse noBottom upper cut (p132_lowerTwoConnections_subset source selected)
    exact distinct (Finset.card_le_one.mp count other (Finset.mem_inter.mpr ⟨otherLost, otherIncident⟩)
      label (Finset.mem_inter.mpr ⟨lost, incident⟩))
  have eligible : label ∈ M.proposition132ChargeableLabels source current.state :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨p132_lower_two_label_mem_crossing selected incident, k, selected, incident, other, otherIncident, earlier⟩)
  exact ⟨label, Finset.mem_inter.mpr ⟨lost, eligible⟩, incident⟩

end Boltzmann.Molecule.RawIncidence
