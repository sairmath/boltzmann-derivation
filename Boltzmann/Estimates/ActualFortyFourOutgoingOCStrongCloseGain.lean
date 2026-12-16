module

public import Boltzmann.Estimates.ActualFortyFourIncomingMixedStrongCloseGain
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# The original outgoing O/C slot-one strong-close gain

Locked arXiv:2408.07818v3, Proposition 9.3(3), equation (9.24),
printed pages 78--79 and the first paragraph of its proof on page 83.

The literal bond is F.top1 = G.bottom0, with F an O atom and G a C atom.
The chosen original ends are F.bottom0 and G.top1. Exchanging the atom
arguments and simultaneously exchanging both serial branches produces
the proved incoming C/O geometry. This changes only the auxiliary
presentations: exact scheduled-joint choice independence restores the
SAME original Q, source, edge labels, signed clocks and normalization.

The ordinary pair region is not symmetric. Its first phase after this
exchange is the ORIGINAL G.top1, so its position box is assumed around
that edge's own center. The two original endpoint differences are retained
literally. No common-center assertion or symmetric-region equality is used.

The exact seven-edge hypothesis discharges no-empty inside the incoming
theorem; no source L1, marked regularity, fixed shape, far alternative or
time-gap assumption is added. This is the actual JOINT estimate for this
slot-one orientation, not a generic {33A} dispatch, physical Delta or the
completed Proposition 9.3.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourOutgoingOCStrongCloseGain

open Classical MeasureTheory
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

private def swapPresentation {M : RawIncidence} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom) :
    M.Definition73AtomBranchPresentation atom where
  bottomFirst := presentation.bottomSecond
  bottomSecond := presentation.bottomFirst
  topFirst := presentation.topSecond
  topSecond := presentation.topFirst
  bottomFirst_mem := presentation.bottomSecond_mem
  bottomSecond_mem := presentation.bottomFirst_mem
  topFirst_mem := presentation.topSecond_mem
  topSecond_mem := presentation.topFirst_mem
  bottomFirst_ne_second := Ne.symm presentation.bottomFirst_ne_second
  topFirst_ne_second := Ne.symm presentation.topFirst_ne_second
  first_serial := presentation.second_serial
  second_serial := presentation.first_serial
  bottom_exhaustive port member := (presentation.bottom_exhaustive port member).symm
  top_exhaustive port member := (presentation.top_exhaustive port member).symm

/-- The literal outgoing O/C slot-one whole-{44} source has the strong-close
epsilon gain. The box belongs to original G.top1, and both differences
compare the unchanged original selected ends F.bottom0 and G.top1. -/
theorem integrable_and_abs_original_jointIntegral_le_upsilon
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hC : data.incidence.atomKind G = .C)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (center : Position d) (Cstar upsilon B : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L ^ Cstar)
    (pairSupport : ∀ state, Q state ≠ 0 →
      ‖(state.1 ((presentations G).topEdgeAtSlot 1)).1 - center‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
          (state.1 ((presentations G).topEdgeAtSlot 1)).1‖ ≤ epsilon ^ (1 - upsilon) ∧
      ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ≤ epsilon ^ (1 - upsilon)) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    Integrable Q source ∧
      |factor * ∫ state, Q state ∂source| ≤
        (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
        L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon := by
  let swapped : data.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => swapPresentation (presentations atom)
  have reversedExhaustive : ∀ atom : data.incidence.Atom, atom = G ∨ atom = F :=
    fun atom => (exhaustive atom).symm
  have incomingFirst : (swapped G).bottomEdgeAtSlot 1 = bond := by
    change (presentations G).bottomEdgeAtSlot 0 = bond
    exact secondBond
  have incomingSecond : (swapped F).topEdgeAtSlot 0 = bond := by
    change (presentations F).topEdgeAtSlot 1 = bond
    exact firstBond
  have incomingSupport : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((swapped G).topEdgeAtSlot 0)).2‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((swapped G).topEdgeAtSlot 1)).2‖ ≤ L ^ Cstar := by
    intro state nonzero
    have original := support state nonzero
    exact ⟨original.1, original.2 _, original.2 _⟩
  have incomingPairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((swapped G).topEdgeAtSlot 0),
        state.1 ((swapped F).bottomEdgeAtSlot 1)) ∈
          pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon)) := by
    intro state nonzero
    change ‖(state.1 ((presentations G).topEdgeAtSlot 1)).1 - center‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
          (state.1 ((presentations G).topEdgeAtSlot 1)).1‖ ≤ epsilon ^ (1 - upsilon) ∧
      ‖(state.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ≤ epsilon ^ (1 - upsilon)
    exact ⟨(pairSupport state nonzero).1, (support state nonzero).2 _,
      (pairSupport state nonzero).2⟩
  have incoming :=
    ActualFortyFourIncomingMixedStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
      hd data wellFormed shape G F different.symm reversedExhaustive seven swapped
      1 bond bondForm uniqueBond incomingFirst incomingSecond schedule hC hO
      he heOne hL tau center Cstar upsilon B hupsilon Q hQ bound
      incomingSupport incomingPairSupport
  have sameSource :
      schedule.definition73ScheduledRegularJointMeasure (d := d) swapped epsilon =
        schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
    schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      wellFormed.linePathWellFormed swapped presentations epsilon
  simpa only [sameSource] using incoming

end

end Boltzmann.Molecule.ActualFortyFourOutgoingOCStrongCloseGain
