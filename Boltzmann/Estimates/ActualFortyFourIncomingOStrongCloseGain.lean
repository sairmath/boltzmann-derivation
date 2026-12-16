module

public import Boltzmann.Estimates.ActualFortyFourOutgoingMixedStrongCloseGain
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# The actual incoming-O whole-{44} strong-close gain


Locked arXiv:2408.07818v3, Definition 7.3 and Remarks 7.4/7.7,
printed64--67, and Proposition9.3(3), printed78--79/83.
The literal pair is F.top0/G.bottom1 with F=O, arbitrary G, and bond
F.bottom1=G.top(secondSlot), retaining either original child slot.
Exchanging the theorem's atom arguments and swapping
BOTH serial slots at every atom gives the outgoing-mixed orientation.
Actual scheduled-joint choice independence preserves the SAME incidence,
Q, original clocks, time domain and normalization; no conditional-source
identity at every fixed tuple is asserted.

The native pairRegion is asymmetric: it boxes only its first endpoint.
The printed per-edge position box for ORIGINAL G.bottom1, with its own
center, supplies precisely the reversed anchor. No box for F.top0 or
equality of the original endpoint centers is needed. The all-edge speed
support supplies the reversed velocity box, and norm_sub_rev transports
only the two proximity inequalities. No false set symmetry is used.

The existing whole-{44} outgoing gain internally proves admissible marks,
marked well-formedness, the seven-edge no-empty fact and SAME-source L1.
Its exact real-power coefficient and single inverse normalization remain
unchanged. This is the incoming-O regular-joint orientation, not physical
Delta, arbitrary singular traces or all of Proposition9.3/Section6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourIncomingOStrongCloseGain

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

/-- Incoming F=O and arbitrary G inherit the outgoing whole-{44} gain
for the SAME original source and test, using the printed box of G.bottom1
as the reversed anchor and preserving the complete real coefficient. -/
theorem integrable_and_abs_original_jointIntegral_le_upsilon
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (secondSlot : Fin 2)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot secondSlot = bond)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (center : Position d) (Cstar upsilon B : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (endpointBox : ∀ state, Q state ≠ 0 →
      ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).1 - center‖ ≤ L ^ Cstar)
    (close : ∀ state, Q state ≠ 0 →
      ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).1 -
          (state.1 ((presentations F).topEdgeAtSlot 0)).1‖ ≤ epsilon ^ (1 - upsilon) ∧
      ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).2 -
          (state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ epsilon ^ (1 - upsilon)) :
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
  have outgoingFirst : (swapped G).topEdgeAtSlot (1 - secondSlot) = bond := by
    fin_cases secondSlot <;> exact secondBond
  have outgoingSecond : (swapped F).bottomEdgeAtSlot 0 = bond := by
    change (presentations F).bottomEdgeAtSlot 1 = bond
    exact firstBond
  have outgoingPair : ∀ state, Q state ≠ 0 →
      (state.1 ((swapped G).bottomEdgeAtSlot 0),
        state.1 ((swapped F).topEdgeAtSlot 1)) ∈
          pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon)) := by
    intro state nonzero
    change ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).1 - center‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖ ≤ epsilon ^ (1 - upsilon) ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ≤ epsilon ^ (1 - upsilon)
    refine ⟨endpointBox state nonzero,
      (support state nonzero).1 ((presentations G).bottomEdgeAtSlot 1), ?_, ?_⟩
    · rw [norm_sub_rev (state.1 ((presentations F).topEdgeAtSlot 0)).1
        (state.1 ((presentations G).bottomEdgeAtSlot 1)).1]
      exact (close state nonzero).1
    · rw [norm_sub_rev (state.1 ((presentations F).topEdgeAtSlot 0)).2
        (state.1 ((presentations G).bottomEdgeAtSlot 1)).2]
      exact (close state nonzero).2
  have outgoing :=
    ActualFortyFourOutgoingMixedStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
      hd data wellFormed shape G F different.symm reversedExhaustive seven swapped
      (1 - secondSlot) bond bondForm uniqueBond outgoingFirst outgoingSecond schedule hO
      he heOne hL tau center Cstar upsilon B hupsilon Q hQ bound support outgoingPair
  have sameSource :
      schedule.definition73ScheduledRegularJointMeasure (d := d) swapped epsilon =
        schedule.definition73ScheduledRegularJointMeasure presentations epsilon :=
    schedule.definition73ScheduledRegularJointMeasure_eq_of_choices schedule
      wellFormed.linePathWellFormed swapped presentations epsilon
  dsimp only at outgoing ⊢
  rw [sameSource] at outgoing
  exact outgoing

end

end Boltzmann.Molecule.ActualFortyFourIncomingOStrongCloseGain
