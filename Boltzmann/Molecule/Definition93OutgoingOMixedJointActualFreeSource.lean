module

public import Boltzmann.Molecule.Definition93OutgoingOMixedNativeFixedDisintegration
public import Boltzmann.Molecule.Definition93OutgoingOMixedActualFreeSource

/-!
# The original mixed-fixed joint law through the actual free source

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The ORIGINAL fixed labels remain F.bottom0 and G.top1, with G of kind O
and the literal outgoing bond F.top(slot) = G.bottom0. Native original
ALL-fixed volume is retained. At each original fixed tuple, its existing
scalar-one phase-pair chart supplies the actual free F fixed bottom and
the original middle lift's last phase.

The SAME arbitrary measurable joint boundary/state test is integrated
against the actual free-component retained-bottom source and the original
raw G kernel at that lift. All original phases and both signed clocks are
retained. Section measurability is derived, not assumed. No finite mass,
L1, positivity, alignment or extra source-law premise is introduced. This
is an actual regular joint-test identity, not an every-fiber physical or
unrestricted Delta identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedJointActualFreeSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OrientedOriginalFixedPairVolume
open OrientedTwoAtomCutCarriers OutgoingOMixedOriginalMiddleLift
open OutgoingOMixedNativeFixedDisintegration OutgoingOMixedActualFreeSource
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The original mixed-fixed joint source, tested by the SAME arbitrary
boundary/state function, disintegrates over native original ALL-fixed
volume and the actual free-F source followed by the original raw-G source. -/
theorem lintegral_joint_allFixed_test_eq_actualFree_rawG
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O) (epsilon : ℝ)
    {T : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    let free := (generalCutOutputData data wellFormed {F} true).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let one := actual_output_atomCount data wellFormed F G different exhaustive true
    let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
    (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ freeState, ∫⁻ originalState, T (fixed, originalState)
          ∂(presentations G).definition73RawAtomStateKernel epsilon
            (originalMiddleLift data wellFormed F G different exhaustive presentations
              bond bondForm uniqueBond secondBond noEmpty
              (freePresentations freeAtom) (fixedChart fixed) freeState)
          ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
            (fun _ : FixedBottomEdge free => (fixedChart fixed).1)
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
  have native := lintegral_joint_allFixed_test_eq_native_fixed_two_forward
    data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hO epsilon hT
  refine native.trans ?_
  apply lintegral_congr
  intro fixed
  have hsection : Measurable (fun originalState :
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      T (fixed, originalState)) :=
    hT.comp (measurable_const.prodMk measurable_id)
  have slice := lintegral_actualFree_rawG_eq_two_forward
    data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon (fixedChart fixed) hsection
  exact slice.symm

end

end Boltzmann.Molecule.OutgoingOMixedJointActualFreeSource
