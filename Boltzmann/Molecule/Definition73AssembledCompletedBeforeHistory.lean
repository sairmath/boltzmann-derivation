module

public import Boltzmann.Molecule.AllLineAtomPrefixHistoryFreeContinuation
public import Boltzmann.Molecule.Definition73AssembledGeneralAssociatedReduction
public import Boltzmann.Molecule.AssociatedReductionCompletedBefore

/-!
# The actual completed-before prefix reads its actual assembled history

Locked source: arXiv:2408.07818v3, Definitions 3.5, 3.7--3.8,
3.15--3.17 including Footnote 6, and Definition 7.3 with Remark
7.4(1), printed pages 27--30 and 64--65. The constructed GENERAL C/O
associated reduction has literal event time equal to the original real
atom time minus its associated clock origin. Its actual completedBefore
set is therefore exactly the strict past of the inverse-clock state.

The reduction's proved parent ordering gives descendant closure. The
actual all-line prefix trajectory, assembled from the actual restricted
inverse-clock state on the SAME original labels, is consequently the
original closed assembled history followed by its incoming terminal free
continuation. No atom selection or target/history alignment is supplied.

The dimension, lowest layer, positive diameter, complete regular C/O
state, whole domain D and explicit time injectivity are exactly those
of the original constructed reduction. Terminal zero and all original
particle lines, including synthetic empty lines, are retained. A terminal
event is incoming and excluded from the selected atom set. There is no
C-only premise, grazing-regularity assertion, shortened layer assignment,
prefix reduction oracle, prescribed flow or physical-indicator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}
variable (hWF : data.WellFormed) (hd : 2 ≤ d)
variable (hlowest : 1 ≤ data.layers.bounds.ellLo)
variable (labels : NormalizedLineLabeling data.incidence)
variable (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
variable (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
variable (hinjective : Function.Injective state.2)

/-- Actual completed-before membership is exactly strict past membership
for the actual inverse-clock real atom times, including terminal zero. -/
theorem mem_definition73AssembledGeneralAssociatedReduction_completedBefore_iff
    (terminal : ℝ≥0) (atom : data.incidence.Atom) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    atom ∈ (hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
        presentations tau hepsilon state hregular hD hinjective).completedBefore terminal ↔
      shifted.2 atom < (terminal : ℝ) := by
  change atom ∈ (hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
      presentations tau hepsilon state hregular hD hinjective).completedBefore terminal ↔
    state.2 atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) < (terminal : ℝ)
  calc
    _ ↔ (hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
        presentations tau hepsilon state hregular hD hinjective).events.eventTime atom <
        terminal := by
      simp only [AssociatedTopologicalReduction.completedBefore, Finset.mem_filter,
        Finset.mem_univ, true_and]
    _ ↔ _ := by
      change ((hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
          presentations tau hepsilon state hregular hD hinjective).events.eventTime atom : ℝ) <
          (terminal : ℝ) ↔ _
      rw [hWF.definition73AssembledGeneralAssociatedReduction_eventTime hd hlowest labels
        presentations tau hepsilon state hregular hD hinjective atom]

/-- The prefix assembled from the ACTUAL general reduction's completed
atoms is its actual closed inverse-clock trajectory history followed by
terminal free continuation. Both selection and closure are derived. -/
theorem definition73AssembledGeneralAssociatedReduction_completedBefore_history
    (terminal : ℝ≥0) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    let reduction := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
      presentations tau hepsilon state hregular hD hinjective
    data.allLineAtomPrefixAssembledTrajectory hWF (reduction.completedBefore terminal)
        (reduction.completedBefore_descendant_closed terminal) labels shifted =
      historyFreeContinuation (restrictTrajectory
        (hWF.linePathWellFormed.definition73AssembledTrajectory labels shifted.1 shifted.2)
        terminal) := by
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
    (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
  let reduction := hWF.definition73AssembledGeneralAssociatedReduction hd hlowest labels
    presentations tau hepsilon state hregular hD hinjective
  exact data.allLineAtomPrefixAssembledTrajectory_eq_historyFreeContinuation hWF
    (reduction.completedBefore terminal) (reduction.completedBefore_descendant_closed terminal)
    labels shifted terminal
    (fun atom ↦ hWF.mem_definition73AssembledGeneralAssociatedReduction_completedBefore_iff
      hd hlowest labels presentations tau hepsilon state hregular hD hinjective terminal atom)

end

end Boltzmann.Molecule.MoleculeData.WellFormed
