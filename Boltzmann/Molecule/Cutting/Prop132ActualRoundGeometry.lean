module

public import Boltzmann.Molecule.Cutting.Prop132FocusTerminalGeometry
public import Boltzmann.Molecule.Cutting.Prop132UpperRound
public import Boltzmann.Molecule.Cutting.Prop132UpperBrokenLabels
public import Boltzmann.Molecule.Cutting.Prop132CleanupRetention

/-!
# Canonical geometry and unchanged labels through the same recorded round

The completed focus and its literal degree-two cleanup restore canonical
geometry at the round's recorded endpoint. Original intact crossing
labels are unchanged throughout the cleanup, including M1 and M2 labels.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem ud_ext {U V : M.proposition1217UD}
    (state : U.state = V.state) (upper : U.upper = V.upper) (lower : U.lower = V.lower) : U = V := by
  cases U
  cases V
  cases state
  cases upper
  cases lower
  rfl

/-- Replay the supplied actual original round to recover its canonical
endpoint and literal original carriers, without replacing its execution. -/
theorem proposition132UpperRoundTrace.canonical
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition132UpperRoundTrace source U steps V)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (sourceLower : U.lower = source.lower ∩ U.state) :
    V.state ⊆ U.state ∧ V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V := by
  classical
  cases trace with
  | @intro n B W V phaseSteps cuts anchor choice first head phase wUpper wLower cleanup vUpper vLower terminal =>
      obtain ⟨wSubset, wInv⟩ := p132_actual_phase_terminal_invariant path acyclic regular noTwo
        top bottom canonical sourceLower anchor choice phase wUpper wLower
      obtain ⟨Z, state, upper, lower, inv⟩ := proposition1218_stageOneInvariant_of_degreeTwoRun
        path acyclic regular top bottom cleanup W rfl wInv
      have equal : Z = V := ud_ext state (upper.trans vUpper.symm) (lower.trans vLower.symm)
      subst Z
      have subset := cleanup.remaining_subset
      refine ⟨subset.trans wSubset, ?_, ?_, ?_⟩
      · rw [vUpper, wUpper, Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
      · rw [vLower, wLower, Finset.inter_assoc, Finset.inter_eq_right.mpr subset]
      · exact ⟨⟨inv.upperForest, inv.lowerForest,
          fun a member => terminal a (proposition1217_upper_subset_state V member),
          fun a member => terminal a (proposition1217_lower_subset_state V member), inv.noReverse⟩,
          inv.noTop, inv.noBottom⟩

/-- The literal degree-two cleanup preserves the intact subfamily of the
fixed original M1/M2 crossing labels. -/
theorem p132_degreeTwoRun_intact_labels_eq
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (source W : M.proposition1217UD)
    (upper : W.upper = source.upper ∩ W.state) (lower : W.lower = source.lower ∩ W.state)
    (inv : M.proposition1218StageOneInvariant hbond W)
    {B T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun B W.state cuts T) :
    M.proposition132IntactLabels source T = M.proposition132IntactLabels source W.state := by
  classical
  have broken := p132_degreeTwoRun_preserves_broken_crossing_family path acyclic regular top bottom
    source W upper lower inv (M.proposition132Connections source) (p132_connections_subset_lower source) trace
  apply Finset.filter_congr
  intro label member
  have same := Finset.ext_iff.mp broken label
  change label ∈ M.proposition132CrossingLabels source at member
  change (label ∈ (M.proposition132CrossingLabels source).filter
      (fun segment => ¬ ∃ e : M.Edge, M.maximalOvSegmentOf e = segment ∧ M.SegmentIntact T e)) ↔
    (label ∈ (M.proposition132CrossingLabels source).filter
      (fun segment => ¬ ∃ e : M.Edge, M.maximalOvSegmentOf e = segment ∧ M.SegmentIntact W.state e)) at same
  simp only [Finset.mem_filter, member, true_and] at same
  constructor
  · intro intact
    by_contra absent
    exact (same.mpr absent) intact
  · intro intact
    by_contra absent
    exact (same.mp absent) intact

end Boltzmann.Molecule.RawIncidence
