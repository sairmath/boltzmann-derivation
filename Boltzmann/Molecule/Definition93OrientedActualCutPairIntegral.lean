module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomForwardRetainedSource
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction
public import Boltzmann.Molecule.Definition93OrientedTwoAtomCutStateReadback

/-!
# The actual oriented cut pair in the original retained-top integral

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the literal j=2 source step toward (9.26).

Compose the independently proved original retained-TOP source formula
with the measurable actual joint cut reader. The complete pointwise
two-contact decoder identifies its two outputs with their genuine
singleton bottom seeds and literal outgoing-pair/time updates. The SAME
arbitrary measurable joint test may couple every coordinate of F and G.
It need not factor into separate component tests.

The outer measure is native volume on BOTH original F bottom phases.
The F law is its actual forward C/O law; the G reverse law is conditioned
on the SAME F.bottom1 phase and the original supplied fixed G.top1.
Both signed clocks, original labels, kernel masses and zero cases remain.
No additional contact, kernel/source equality, support or integrability
premise is introduced. The explicit oriented geometry, no-empty premise,
positive dimension/radius and every fixed-TOP tuple are exactly retained.

This does not condition on F.bottom0, identify the mixed fixed-end source
at every original fixed-bottom value, replace G by an independent law,
or establish the whole printed (9.26), physical indicator or Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualCutPairIntegral

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OrientedOriginalTopComplement
open OrientedTwoAtomForwardRetainedSource OrientedTwoAtomCutStateReadback
open OrientedTwoAtomCutCarriers ActualFullOneAtomSource CollisionJointReversal
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- The same arbitrary joint observable of the two ACTUAL cut states is
integrated in native bottom-F / forward-F / dependent backward-G order.
Both output states use their own actual bottom charts and singleton updates;
the source is the independently constructed original retained-TOP kernel. -/
theorem lintegral_retainedFixedTop_actualCutPair_forward
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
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
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : FixedTopPhase d data.incidence)
    {Q : (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} true).incidence) ×
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} false).incidence) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let hp := wellFormed.linePathWellFormed
    let wholePresentations := generalCutOriginalBranchPresentationFamily hp
      wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
      ⟨F, by simp⟩
    let fixedAtom := (generalCutOutputAtomEquiv data wellFormed {F} false).symm
      ⟨G, by simp [Ne.symm different]⟩
    let freeShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom (freePresentations freeAtom)
    let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
      fixedAtom (fixedPresentations fixedAtom)
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ state, Q (generalCutJointOutputState data wellFormed {F}
      (generalCutOriginalState hp wellFormed.parentAcyclic {F} state))
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
      ∫⁻ bottomF : PhasePoint d × PhasePoint d,
        ∫⁻ forwardF : ℝ × (PhasePoint d × PhasePoint d),
          ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
            Q ((freePresentations freeAtom).updateAllEdgePhaseTimeState
                (definition73BottomSeed
                  ((bottomPairChart d
                    (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
                    (freePresentations freeAtom) freeShape).symm bottomF))
                (forwardF.2, forwardF.1),
              (fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
                (definition73BottomSeed
                  ((bottomPairChart d
                    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
                    (fixedPresentations fixedAtom) fixedShape).symm backG.2))
                ((bottomF.2, fixed fixedG), backG.1))
            ∂backward (data.incidence.atomKind G) (bottomF.2, fixed fixedG)
          ∂definition73RegularContactKernel d (data.incidence.atomKind F) (epsilon, bottomF)
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  have jointMeasurable := (measurable_generalCutJointOutputState (d := d)
    data wellFormed {F}).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic {F} d)
  have source := lintegral_retainedFixedTopKernel_forward_pair data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule hd he fixed (hQ.comp jointMeasurable)
  refine source.trans ?_
  apply lintegral_congr
  intro bottomF
  apply lintegral_congr
  intro forwardF
  apply lintegral_congr
  intro backG
  exact congrArg Q (generalCutJointOutputState_two_contact_decoder data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule fixed forwardF.2 bottomF backG.2 forwardF.1 backG.1)

end

end Boltzmann.Molecule.OrientedActualCutPairIntegral
