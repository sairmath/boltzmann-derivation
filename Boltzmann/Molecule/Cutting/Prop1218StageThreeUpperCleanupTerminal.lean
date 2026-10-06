module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeUpperCleanupReplay

/-!
# A terminal upper degree-two cleanup on the actual partition

The existing finite degree-two selector is applied to the fixed original
upper carrier. Its trace is replayed in the original run interface, with
every singleton proved to have the actual `{2}` shape at its
recorded current state. The output partition is the original partition
after precisely those free cuts, rather than a supplied terminal object.

All removed atoms belong to the original upper carrier, so the lower
carrier remains unchanged. The same replay supplies the upper no-top
condition and intactness equivalence for every original segment meeting
that lower carrier. The terminal upper layer has no degree-two atom, and
the same original run has exactly the recorded singleton steps and zero
Four count. No lower no-bottom, canonical, properness or connection-loss
certificate is needed for this producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Construct a terminal sequence of upper singleton cuts, each of degree
two in its own current state. The removed list, free-cut partition and run
are produced together, with every step proved to be a `{2}` piece and all
original lower-touching segment intactness preserved. -/
theorem proposition1218_upperDegreeTwo_cleanup_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (U : M.proposition1217UD)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (noTop : M.NoCTopFixedEndIn U.state U.upper) :
    ∃ (cuts : List M.Atom) (R : M.proposition1217Run),
      let W := U.afterFreeCut cuts.toFinset
      M.Section15MaintrDegreeTwoRun U.upper U.state cuts W.state ∧
      cuts.Nodup ∧
      W.lower = U.lower ∧ W.upper = U.upper \ cuts.toFinset ∧
      M.NoCTopFixedEndIn W.state W.upper ∧
      (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ M.Parent a b) ∧
      (∀ a ∈ W.upper, M.degreeIn W.state a ≠ 2) ∧
      R.start = U.state ∧ R.remaining = W.state ∧
      R.steps = M.proposition1218DegreeTwoSteps U.state cuts ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2) ∧ R.fourCount = 0 ∧
      (∀ (e : M.Edge) (q : M.Atom), q ∈ U.lower → q ∈ M.segmentAtoms e →
        (M.SegmentIntact W.state e ↔ M.SegmentIntact U.state e)) := by
  classical
  obtain ⟨cuts, T, trace, terminal⟩ :=
    M.section15MaintrDegreeTwo_exists_terminal U.upper U.state
  have upperStart : U.upper = U.upper ∩ U.state :=
    (Finset.inter_eq_left.mpr (proposition1217_upper_subset_state U)).symm
  obtain ⟨R, start, remaining, steps, two, finalNoTop, segments⟩ :=
    p1218_upperDegreeTwoRun_to_run_two hpath hacyclic hreg htop hbottom
      trace U rfl upperStart hno noTop
  let W := U.afterFreeCut cuts.toFinset
  have state : W.state = T := trace.remaining_eq.symm
  have lower : W.lower = U.lower := by
    ext a
    constructor
    · exact fun ha => (Finset.mem_inter.mp ha).1
    · intro ha
      refine Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr
        ⟨proposition1217_lower_subset_state U ha, ?_⟩⟩
      intro cut
      have upperMember : a ∈ U.upper := (Finset.mem_inter.mp (trace.cut_subset cut)).1
      exact Finset.disjoint_left.mp U.disjoint_parts upperMember ha
  have upper : W.upper = U.upper \ cuts.toFinset := by
    ext a
    constructor
    · intro ha
      obtain ⟨member, alive⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_sdiff.mpr ⟨member, (Finset.mem_sdiff.mp alive).2⟩
    · intro ha
      obtain ⟨member, notCut⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_inter.mpr ⟨member, Finset.mem_sdiff.mpr
        ⟨proposition1217_upper_subset_state U member, notCut⟩⟩
  have upperAtTerminal : W.upper = U.upper ∩ T := by
    change U.upper ∩ W.state = U.upper ∩ T
    rw [state]
  refine ⟨cuts, R, ?_, trace.nodup, lower, upper, ?_, ?_, ?_, start,
    remaining.trans state.symm, steps, two, p1218_run_fourCount_eq_zero_of_two R two, ?_⟩
  · exact state.symm ▸ trace
  · rw [state, upperAtTerminal]
    exact finalNoTop
  · intro a ha b hb
    exact hno a (lower ▸ ha) b (Finset.mem_sdiff.mp (upper ▸ hb)).1
  · intro a ha
    rw [state]
    exact terminal a (upperAtTerminal ▸ ha)
  · intro e q hq onSegment
    rw [state]
    exact segments e q hq onSegment

end Boltzmann.Molecule.RawIncidence
