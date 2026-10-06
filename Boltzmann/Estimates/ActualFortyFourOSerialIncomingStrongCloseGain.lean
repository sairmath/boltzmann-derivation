module

public import Boltzmann.Estimates.ActualFortyFourOSerialTwoTopStrongCloseGain
public import Boltzmann.Molecule.Definition73ScheduledJointSupport

/-!
# The serial incoming O/O whole-{44} strong-close gain

Locked arXiv:2408.07818v3, Definition 7.3(2b) and (7.4) (printed p. 64),
Proposition 9.3(3) (printed pp. 78--79/83).

The selected original ends are F.top0 and G.bottom1, the unique bond is the
SERIAL F.bottom0 = G.top0 and both atoms are O-atoms. At F the fixed end is
serial with the bond, so this marked molecule is not regular; Definition
9.4(3d) does not exclude it.

The overlap (7.4) at the O-atom G forces `z(G.top1) = z(G.bottom1)`. The
actual scheduled regular joint source satisfies every atom's literal
regular-contact equations almost everywhere
(`ae_definition73ScheduledRegularJointMeasure_contact`); at an O-atom the
serial output is the identity, so the two phases of the serial line
`G.bottom1 - G.top1` agree almost everywhere. The SAME signed test is
therefore almost everywhere equal to its restriction to that diagonal, on
which the strong-close pair `(F.top0, G.bottom1)` is the two-top pair
`(F.top0, G.top1)`. The serial two-top O gain
(`ActualFortyFourOSerialStrongCloseGain`) of that restriction is the gain of
the original test: same source, same clocks, same normalization, same
coefficient.

No regularity, conditional-source identity, supplied L1 or far/time-gap case
is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourOSerialIncomingStrongCloseGain

open Classical MeasureTheory
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

/-- At an O-atom the two phases of each serial line agree almost everywhere
under the actual scheduled regular joint source. -/
theorem ae_oAtom_serial_slot_phase_eq {d : ℕ} {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : M.Atom) (kind : M.atomKind atom = .O) (slot : Fin 2) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      state.1 ((presentations atom).bottomEdgeAtSlot slot) =
        state.1 ((presentations atom).topEdgeAtSlot slot) := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    (d := d) hpath presentations epsilon] with state regular
  have copies : (presentations atom).outgoingPhasePair state.1 =
      (presentations atom).incomingPhasePair state.1 := by
    simpa only [kind, definition73SerialOutput] using (regular atom).2.2
  fin_cases slot
  · exact (congrArg Prod.fst copies).symm
  · exact (congrArg Prod.snd copies).symm

/-- **The serial incoming O/O orientation.** For the selected pair
`(F.top0, G.bottom1)` with the serial bond `F.bottom0 = G.top0` and two
O-atoms, the actual original whole-{44} source gains the printed
`epsilon^upsilon`, with the SAME coefficient as the two-top orientations. -/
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
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O) (hGO : data.incidence.atomKind G = .O)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (center : Position d) (Cstar upsilon B : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ L ^ Cstar)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).topEdgeAtSlot 0),
        state.1 ((presentations G).bottomEdgeAtSlot 1)) ∈
          pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon))) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    Integrable Q source ∧
      |factor * ∫ state, Q state ∂source| ≤
        (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
        L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon := by
  intro source factor
  let diagonal : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {state | state.1 ((presentations G).bottomEdgeAtSlot 1) =
      state.1 ((presentations G).topEdgeAtSlot 1)}
  have diagonalMeasurable : MeasurableSet diagonal :=
    measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
      ((measurable_pi_apply _).comp measurable_fst)
  let restricted : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ :=
    diagonal.indicator Q
  have restrictedMeasurable : Measurable restricted := hQ.indicator diagonalMeasurable
  have restrictedBound (state) : |restricted state| ≤ B := by
    by_cases member : state ∈ diagonal
    · simpa only [restricted, Set.indicator_of_mem member] using bound state
    · simp only [restricted, Set.indicator_of_notMem member, abs_zero]
      exact (abs_nonneg _).trans (bound state)
  have restrictedSupport (state) (nonzero : restricted state ≠ 0) :
      state ∈ diagonal ∧ Q state ≠ 0 := by
    by_cases member : state ∈ diagonal
    · refine ⟨member, ?_⟩
      simpa only [restricted, Set.indicator_of_mem member] using nonzero
    · exact False.elim (nonzero (Set.indicator_of_notMem member Q))
  have twoTopSupport (state) (nonzero : restricted state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ L ^ Cstar ∧
        ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ L ^ Cstar :=
    support state (restrictedSupport state nonzero).2
  have twoTopPair (state) (nonzero : restricted state ≠ 0) :
      (state.1 ((presentations F).topEdgeAtSlot 0),
        state.1 ((presentations G).topEdgeAtSlot 1)) ∈
          pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon)) := by
    obtain ⟨same, qNonzero⟩ := restrictedSupport state nonzero
    have pair := pairSupport state qNonzero
    change state.1 ((presentations G).bottomEdgeAtSlot 1) =
      state.1 ((presentations G).topEdgeAtSlot 1) at same
    rw [same] at pair
    exact pair
  have twoTop :=
    ActualFortyFourOSerialStrongCloseGain.integrable_and_abs_original_jointIntegral_le_upsilon
      hd data wellFormed shape F G different exhaustive seven presentations bond bondForm
      uniqueBond firstBond secondBond schedule hO he heOne hL tau center Cstar upsilon B
      hupsilon restricted restrictedMeasurable restrictedBound twoTopSupport twoTopPair
  have almostEqual : restricted =ᵐ[source] Q := by
    filter_upwards [ae_oAtom_serial_slot_phase_eq (d := d) schedule
      wellFormed.linePathWellFormed presentations epsilon G hGO 1] with state same
    have member : state ∈ diagonal := same
    simp only [restricted, Set.indicator_of_mem member]
  have integralEqual : (∫ state, Q state ∂source) = ∫ state, restricted state ∂source :=
    (integral_congr_ae almostEqual).symm
  refine ⟨twoTop.1.congr almostEqual, ?_⟩
  rw [integralEqual]
  exact twoTop.2

end

end Boltzmann.Molecule.ActualFortyFourOSerialIncomingStrongCloseGain
