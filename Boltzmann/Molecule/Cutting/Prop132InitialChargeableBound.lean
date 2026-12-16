module

public import Boltzmann.Molecule.Cutting.Prop132UpperLoopCharge
public import Boltzmann.Molecule.Cutting.Prop132LabelAccounting

/-!
# Charging every initially eligible label on the same complete upper Run

Eligibility increases as original labels break. Every initially eligible
label still intact at loop entry is therefore charged when its unique
actual loss occurs. Exact Run telescoping and empty final upper discharge
the coverage; the same Run's Four and 33A counts pay the resulting bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original M1 labels are members of the full original crossing family. -/
theorem p132_one_labels_subset_crossing (U : M.proposition1217UD) :
    M.proposition132OneConnectionLabels U ⊆ M.proposition132CrossingLabels U := by
  intro label member
  obtain ⟨e, he, equal⟩ := Finset.mem_image.mp member
  obtain ⟨_, intact, n, one, onSegment, crossing⟩ := Finset.mem_filter.mp he
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, intact, n, Finset.mem_union_left _ one, onSegment, crossing⟩, equal⟩

/-- Already eligible original labels remain eligible after further
whole-state cuts: their previously broken witnesses cannot become intact. -/
theorem p132_chargeable_labels_mono (source : M.proposition1217UD)
    {S T : Finset M.Atom} (subset : T ⊆ S) :
    M.proposition132ChargeableLabels source S ⊆ M.proposition132ChargeableLabels source T := by
  intro label member
  rcases Finset.mem_union.mp member with one | two
  · exact Finset.mem_union_left _ one
  · obtain ⟨original, n, selected, incident, other, otherIncident, broken⟩ := Finset.mem_filter.mp two
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨original, n, selected, incident, other, otherIncident,
        fun intact => broken (p132_intact_labels_mono source subset intact)⟩)

private theorem fixed_loss_sum_le (source : M.proposition1217UD)
    (labels : Finset M.MaximalOvSegment) (steps : List (Finset M.Atom × Finset M.Atom))
    (covered : ∀ sa ∈ steps, labels ⊆ M.proposition132ChargeableLabels source sa.1) :
    (steps.map (fun sa => (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ labels).card)).sum ≤
      (steps.map (fun sa =>
        (M.proposition132BrokenAtCut source sa.1 sa.2 ∩ M.proposition132ChargeableLabels source sa.1).card)).sum := by
  induction steps with
  | nil => simp
  | cons sa rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add
        (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) (covered sa List.mem_cons_self)))
        (ih (fun x member => covered x (List.mem_cons_of_mem _ member)))

/-- Any fixed initially chargeable label family is paid when its actual
remaining labels are exhausted by this same upper loop. -/
theorem p132_upper_loop_initial_chargeable_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    (R : M.proposition1217Run) (start : R.start = U.state) (remaining : R.remaining = V.state)
    (trace : M.proposition132UpperLoopTrace source U R.steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (subset : U.state ⊆ source.state)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state)
    (finalUpper : V.upper = source.upper ∩ V.state) (empty : V.upper = ∅)
    (labels : Finset M.MaximalOvSegment) (eligible : labels ⊆ M.proposition132ChargeableLabels source U.state) :
    (M.proposition132IntactLabels source U.state ∩ labels).card ≤ 2 * (R.fourCount + R.thirtyThreeACount) := by
  classical
  have count := p132_run_label_loss_accounting source R labels
  rw [start, remaining, p132_intact_labels_empty_of_upper_empty finalUpper empty,
    Finset.empty_inter, Finset.card_empty, Nat.add_zero] at count
  have covered : ∀ sa ∈ R.steps, labels ⊆ M.proposition132ChargeableLabels source sa.1 := by
    intro sa member
    have stateSubset := proposition1217_state_subset_of_mem R.chain R.piece_subset R.head member
    rw [start] at stateSubset
    exact eligible.trans (p132_chargeable_labels_mono source stateSubset)
  rw [← count]
  exact (fixed_loss_sum_le source labels R.steps covered).trans
    (p132_upper_loop_chargeable_sum_bound path acyclic regular noTwo top bottom R trace
      sourceCanonical canonical subset upper lower)

/-- In particular, all original M1 labels still intact at loop entry are
charged to the same actual upper Run's Four and 33A outputs. -/
theorem p132_upper_loop_intact_one_labels_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {source U V : M.proposition1217UD}
    (R : M.proposition1217Run) (start : R.start = U.state) (remaining : R.remaining = V.state)
    (trace : M.proposition132UpperLoopTrace source U R.steps V)
    (sourceCanonical : M.proposition1217IsCanonicalUD hbond source)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (subset : U.state ⊆ source.state)
    (upper : U.upper = source.upper ∩ U.state) (lower : U.lower = source.lower ∩ U.state)
    (finalUpper : V.upper = source.upper ∩ V.state) (empty : V.upper = ∅) :
    (M.proposition132IntactLabels source U.state ∩ M.proposition132OneConnectionLabels source).card ≤
      2 * (R.fourCount + R.thirtyThreeACount) :=
  p132_upper_loop_initial_chargeable_bound path acyclic regular noTwo top bottom R start remaining trace
    sourceCanonical canonical subset upper lower finalUpper empty _ Finset.subset_union_left

end Boltzmann.Molecule.RawIncidence
