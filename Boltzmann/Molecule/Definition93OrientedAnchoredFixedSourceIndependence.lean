module

public import Boltzmann.Molecule.Definition93OrientedActualFixedSourcePair

/-!
# The actual anchored G source ignores the original fixed F bottom

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the literal oriented j=2 cut toward (9.26).

Two original all-fixed tuples agreeing only at the retained G.top1 give
the SAME actual anchored G retained-TOP measure, at every supplied free
raw state. This is derived from the proved native pair/seed law, not from
an assumed source identity or an ambient almost-everywhere equality.

The common pair law reads the same free F.bottom1 and the agreed original
G.top1. The complete actual G seed/update decoder, original C/O kind and
every signed clock are unchanged. The original F.bottom0 may differ in
the two tuples and need not agree with the free state's bottom0. There is
no normalization, finite-mass, contact, positivity or dimension premise.
This is independence of an unused boundary coordinate, not a mixed-fixed
source construction or the full cutting identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedAnchoredFixedSourceIndependence

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OrientedActualFixedSourcePair
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- Agreement at the original retained G top alone determines the actual
anchored fixed-output source, for every free state. Both original fixed
bottom parameters remain unrestricted; source equality is proved by all
measurable lower-integral tests of the complete actual fixed-output state. -/
theorem retainedFixedTop_anchored_eq_of_original_top_agree
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
    (originalFixed originalFixed' : Definition73FixedPhaseConfiguration d data.incidence)
    (agree : originalFixed
        ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩ =
      originalFixed'
        ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedPath :=
      (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
    let fixedTop := fun supplied : Definition73FixedPhaseConfiguration d data.incidence =>
      (fun edge : FixedTopEdge (generalCutOutputData data wellFormed {F} false).incidence =>
        generalCutOutputFixedParameters data wellFormed {F} d false
          (generalCutFixedPhaseFromFree data wellFormed {F} d supplied
            (definition73RestrictStarPhase d
              (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
          ⟨edge.1.1, edge.2⟩)
    retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
        (fixedTop originalFixed) =
      retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
        (fixedTop originalFixed') := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let fixedTop := fun supplied : Definition73FixedPhaseConfiguration d data.incidence =>
    (fun edge : FixedTopEdge (generalCutOutputData data wellFormed {F} false).incidence =>
      generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d supplied
          (definition73RestrictStarPhase d
            (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
        ⟨edge.1.1, edge.2⟩)
  change retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
      (fixedTop originalFixed) =
    retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
      (fixedTop originalFixed')
  apply Measure.ext_of_lintegral
  intro Q hQ
  have left := lintegral_actual_fixed_output_retainedTop_eq_pair_seed data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule epsilon originalFixed freeState hQ
  have right := lintegral_actual_fixed_output_retainedTop_eq_pair_seed data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule epsilon originalFixed' freeState hQ
  dsimp only at left right
  rw [agree] at left
  exact left.trans right.symm

end

end Boltzmann.Molecule.OrientedAnchoredFixedSourceIndependence
