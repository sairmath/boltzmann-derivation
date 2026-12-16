module

public import Boltzmann.Molecule.Cutting.Prop132ActualPairCharge
public import Boltzmann.Molecule.Cutting.Prop132OneConnectionCount

/-!
# Source-labelled chargeable segments at an actual upper step

A chargeable original label either contains M1 or meets an original M2
whose other label is already broken in the current whole state. These
are literal original incidences and current intactness tests. Actual
phase geometry and pair selection pay every new loss of these labels
with capacity two at a Four or 33A step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The original labels whose source M1 or already-broken M2 neighbour
qualifies them for the actual pair charge at state S. -/
noncomputable def proposition132ChargeableLabels (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom) : Finset M.MaximalOvSegment :=
  M.proposition132OneConnectionLabels U ∪
    (M.proposition132CrossingLabels U).filter (fun label =>
      ∃ k ∈ M.proposition132LowerTwoConnections U,
        label ∈ M.proposition1218StageThreeUpperCrossingSegments U {k} ∧
          ∃ other ∈ M.proposition1218StageThreeUpperCrossingSegments U {k},
            other ∉ M.proposition132IntactLabels U S)

/-- The actual label predicate decodes into the original connection and
segment witnesses of the pair trigger, independent of representatives. -/
theorem p132_chargeable_label_segment_witness
    {U : M.proposition1217UD} {S : Finset M.Atom} {label : M.MaximalOvSegment}
    (member : label ∈ M.proposition132ChargeableLabels U S)
    {e : M.Edge} (equal : M.maximalOvSegmentOf e = label) :
    (∃ k ∈ M.proposition132LowerOneConnections U, k ∈ M.segmentAtoms e) ∨
      (∃ k ∈ M.proposition132LowerTwoConnections U, k ∈ M.segmentAtoms e ∧
        ∃ f : M.Edge, k ∈ M.segmentAtoms f ∧ ¬ M.SegmentIntact S f) := by
  classical
  rcases Finset.mem_union.mp member with one | two
  · obtain ⟨f, hf, fLabel⟩ := Finset.mem_image.mp one
    obtain ⟨_, _, k, selected, onF, _⟩ := Finset.mem_filter.mp hf
    have same := (p1218_boundary_segmentOf_eq f e).mp (fLabel.trans equal.symm)
    exact Or.inl ⟨k, selected, M.segmentAtoms_congr same ▸ onF⟩
  · obtain ⟨_, k, selected, incident, other, otherIncident, broken⟩ := Finset.mem_filter.mp two
    obtain ⟨f, hf, fLabel⟩ := Finset.mem_image.mp incident
    obtain ⟨_, _, a, singleton, onF, _⟩ := Finset.mem_filter.mp hf
    have kf : k ∈ M.segmentAtoms f := (Finset.mem_singleton.mp singleton) ▸ onF
    have same := (p1218_boundary_segmentOf_eq f e).mp (fLabel.trans equal.symm)
    have onE : k ∈ M.segmentAtoms e := M.segmentAtoms_congr same ▸ kf
    obtain ⟨g, hg, gLabel⟩ := Finset.mem_image.mp otherIncident
    obtain ⟨_, gIntact, b, singleton, onG, crossing⟩ := Finset.mem_filter.mp hg
    have kg : k ∈ M.segmentAtoms g := (Finset.mem_singleton.mp singleton) ▸ onG
    have original : other ∈ M.proposition132CrossingLabels U :=
      Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, gIntact, k, Finset.mem_union_right _ selected, kg, crossing⟩, gLabel⟩
    exact Or.inr ⟨k, selected, onE, g, kg,
      fun intact => broken (Finset.mem_filter.mpr ⟨original, g, gLabel, intact⟩)⟩

private theorem ud_ext {U V : M.proposition1217UD}
    (state : U.state = V.state) (upper : U.upper = V.upper) (lower : U.lower = V.lower) : U = V := by
  cases U
  cases V
  cases state
  cases upper
  cases lower
  rfl

/-- Every actual phase step pays for its newly lost chargeable labels
with capacity two, counted on that very step's Four and 33A classes. -/
theorem p132_actual_phase_chargeable_loss_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source base : M.proposition1217UD}
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond base)
    (sourceState : base.state ⊆ source.state)
    (sourceUpper : base.upper = source.upper ∩ base.state)
    (sourceLower : base.lower = source.lower ∩ base.state)
    {n : M.Atom} (anchor : n ∈ base.upper)
    (choice : if (M.proposition132UpperCandidates base).Nonempty
      then M.IsLowestIn (M.proposition132UpperCandidates base) n else M.IsLowestIn base.upper n)
    {T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperFocusTrace source (M.proposition132UpperFocus base n) base.state steps T) :
    ∀ sa ∈ steps,
      (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card ≤
        2 * ((if M.PieceIsFour sa.1 sa.2 then 1 else 0) +
          (if M.PieceIsThirtyThreeA sa.1 sa.2 then 1 else 0)) := by
  classical
  have upperSubset : base.upper ⊆ source.upper := by rw [sourceUpper]; exact Finset.inter_subset_left
  intro sa member
  obtain ⟨V, m, state, subset, upper, lower, mUpper, cut, charge⟩ :=
    p132_actual_phase_pair_charge path acyclic regular noTwo top bottom canonical
      sourceState upperSubset sourceLower anchor choice trace sa member
  obtain ⟨W, _, wState, _, wUpper, wLower, _, _, wReverse, wBottom, _⟩ :=
    p132_actual_phase_crossing_degree path acyclic regular noTwo top bottom canonical
      upperSubset sourceLower anchor choice trace sa member
  have same : W = V := by
    apply ud_ext (wState.trans state.symm)
    · rw [wUpper, upper, wState, state]
    · rw [wLower, sourceLower, Finset.inter_assoc,
        Finset.inter_eq_right.mpr (show W.state ⊆ base.state from wState.symm ▸ (state ▸ subset))]
      rw [lower, wState, state]
  subst W
  have vUpper : V.upper = source.upper ∩ V.state := by
    rw [upper, sourceUpper, Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
  have bound := p132_upper_cut_broken_labels_card_le path acyclic regular noTwo top bottom
    sourceCanonical.1.2.2.2.2 vUpper lower wReverse wBottom mUpper cut
  have incident := p132_upper_cut_broken_labels_subset path acyclic regular noTwo top bottom
    vUpper lower wReverse wBottom mUpper cut
  have trigger (label : M.MaximalOvSegment)
      (lost : label ∈ M.proposition132BrokenAtCut source V.state sa.2)
      (eligible : label ∈ M.proposition132ChargeableLabels source V.state) :
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    obtain ⟨_, e, eLabel, intact⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp lost).1
    obtain ⟨_, f, fLabel, onF⟩ := Finset.mem_filter.mp (incident lost)
    have sameLabel := (p1218_boundary_segmentOf_eq f e).mp (fLabel.trans eLabel.symm)
    have onE : m ∈ M.segmentAtoms e := M.segmentAtoms_congr sameLabel ▸ onF
    exact charge e intact onE (p132_chargeable_label_segment_witness eligible eLabel)
  by_cases good : M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2
  · have count := (Finset.card_le_card (Finset.inter_subset_left :
        M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1 ⊆
          M.proposition132BrokenAtCut source sa.1 sa.2)).trans (state ▸ bound)
    rcases good with four | pair
    · rw [ite_eq_left four]
      omega
    · rw [ite_eq_left pair]
      omega
  · have empty : M.proposition132BrokenAtCut source sa.1 sa.2 ∩
        M.proposition132ChargeableLabels source sa.1 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro label member
      obtain ⟨lost, eligible⟩ := Finset.mem_inter.mp member
      exact good (trigger label (state.symm ▸ lost) (state.symm ▸ eligible))
    rw [empty, Finset.card_empty]
    exact Nat.zero_le _

end Boltzmann.Molecule.RawIncidence
