module

public import Boltzmann.Estimates.OriginalComponentFreeUpsilonAllSerialCasesSignedOutput
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Boltzmann.Molecule.OriginalTwoContactGapBoundary
public import Boltzmann.Molecule.Definition73OriginalTwoAtomTimeDomainBoundary
public import Boltzmann.Molecule.NonfullSignedNullFrontierProfileLimit
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty

/-!
# Original whole-{33B} closed-gap selection: own sharp norm and profile output


Locked Proposition9.3(2), (9.23)--(9.25), complete printed78--82, and
Definition7.3/Remark7.4, printed64--65. The SAME canonical complete all-C
whole-{33B} component retains the EXPLICIT seven-edge premise. The actual
all-case theorem chooses its positive scale before the component and
every printed 0 < upsilon < 1/(6*d); original atoms, bond, presentations,
slots and fixed carrier precede schedule, exponent, Cstar and the test.

The literal CLOSED event imposes the clock gap and ALL distinct original
incident-edge velocity gaps at epsilon^upsilon. Its indicator selects
D.indicator baseQ; no gap support is assumed of the unselected sharp test.
Only its original velocity support remains. The bound uses that SAME
UNSELECTED sharp test's OWN ambient norm, not the selected norm and not a
singular restriction of an ambient-AE bound. Unitization uses its proved
every-point bound and treats norm zero explicitly. The three FULL real
logarithmic exponents remain, including arbitrary negative Cstar.

The selected branch has source/native-product L1, exact native weak
pairings and the same ordinary common-real-profile limit. A private
arbitrary-radius topological lemma places its frontier in literal gap
levels; genuine original two-contact nullity and original strict-time
frontier nullity remove every boundary premise. Native nonfull transport
preserves all original fixed labels and signed clocks. No finite total
source, supplied density/L1/nullity/profile law or every-fixed physical
trace is assumed. The complementary branch is NOT discarded or given
this gain. No algorithmic cell selection or whole Proposition9.3 claim
is made; unselected components, including isolated empty edges, remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentClosedGapSharpNormProfileOutput

open Classical MeasureTheory Filter HardSphere Set NonfullFixedCoordinateTransfer
open scoped ENNReal Topology

noncomputable section

private theorem closed_gap_geometry {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (r : ℝ) :
    let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
      {state | r ≤ |state.2 F - state.2 G| ∧
        ∀ (atom : M.Atom) (edge edge' : M.Edge), edge ≠ edge' →
          (∃ side, M.EdgeAtAtomOnSide atom side edge) →
          (∃ side, M.EdgeAtAtomOnSide atom side edge') →
          r ≤ ‖(state.1 edge).2 - (state.1 edge').2‖}
    IsClosed event ∧ frontier event ⊆
      {state | |state.2 F - state.2 G| = r ∨
        ∃ (atom : M.Atom) (edge edge' : M.Edge),
          edge ≠ edge' ∧ edge ∈ M.edgesAtAtom atom ∧ edge' ∈ M.edgesAtAtom atom ∧
          ‖(state.1 edge).2 - (state.1 edge').2‖ = r} := by
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | r ≤ |state.2 F - state.2 G| ∧
      ∀ (atom : M.Atom) (edge edge' : M.Edge), edge ≠ edge' →
        (∃ side, M.EdgeAtAtomOnSide atom side edge) →
        (∃ side, M.EdgeAtAtomOnSide atom side edge') →
        r ≤ ‖(state.1 edge).2 - (state.1 edge').2‖}
  let strict : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | r < |state.2 F - state.2 G| ∧
      ∀ (atom : M.Atom) (edge edge' : M.Edge), edge ≠ edge' →
        (∃ side, M.EdgeAtAtomOnSide atom side edge) →
        (∃ side, M.EdgeAtAtomOnSide atom side edge') →
        r < ‖(state.1 edge).2 - (state.1 edge').2‖}
  have closed : IsClosed event := by
    dsimp only [event]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_const (by fun_prop)).inter ?_
    refine isClosed_iInter fun atom =>
      isClosed_iInter fun edge =>
      isClosed_iInter fun edge' =>
      isClosed_iInter fun _ =>
      isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (by fun_prop)
  have opened : IsOpen strict := by
    dsimp only [strict]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt continuous_const (by fun_prop)).inter ?_
    refine isOpen_iInter_of_finite fun atom =>
      isOpen_iInter_of_finite fun edge =>
      isOpen_iInter_of_finite fun edge' =>
      isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt continuous_const (by fun_prop)
  have strictSubset : strict ⊆ event := by
    intro state member
    exact ⟨member.1.le, fun atom edge edge' different incident incident' =>
      (member.2 atom edge edge' different incident incident').le⟩
  refine ⟨closed, ?_⟩
  intro state boundary
  have member : state ∈ event := by
    have atClosure := boundary.1
    rwa [closed.closure_eq] at atClosure
  by_contra away
  have strictMember : state ∈ strict := by
    refine ⟨lt_of_le_of_ne member.1 ?_, ?_⟩
    · exact Ne.symm (fun equality => away (Or.inl equality))
    · intro atom edge edge' different incident incident'
      apply lt_of_le_of_ne (member.2 atom edge edge' different incident incident')
      apply Ne.symm
      intro equality
      obtain ⟨side, atEdge⟩ := incident
      obtain ⟨side', atEdge'⟩ := incident'
      exact away (Or.inr ⟨atom, edge, edge', different,
        M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge,
        M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge', equality⟩)
  have atInterior : state ∈ interior strict := by
    rwa [opened.interior_eq]
  exact boundary.2 (interior_mono strictSubset atInterior)

/-- Literal printed closed-gap selection at every admissible upsilon
has the actual native output and common-profile pairing, controlled by
the unselected original sharp test's own ambient norm. -/
theorem exists_positive_scale_component_closed_gap_sharp_norm_profile_output
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
        (component : sourceData.incidence.MoleculeComponent)
        (_shape : (componentRestrictionData
          sourceData wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
        (_allC : (componentRestrictionData sourceData wellFormed {component}).IsCMolecule)
        (_seven : (componentRestrictionData
          sourceData wellFormed {component}).incidence.edgeCount = 7),
      let target := componentRestrictionData sourceData wellFormed {component}
      ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∃ firstSlot secondSlot fixedBottomSlot : Fin 2,
          F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
          target.incidence.ParentVia bond F G ∧
          (∀ edge : target.incidence.Edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
          (presentations F).bottomEdgeAtSlot firstSlot = bond ∧
          (presentations G).topEdgeAtSlot secondSlot = bond ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot fixedBottomSlot) ∧
          ∀ (schedule : target.incidence.Definition73AtomLinearization)
            (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ))) (Cstar : ℝ)
            (baseQ : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_continuousQ : Continuous baseQ) (_compactQ : HasCompactSupport baseQ)
            (_support : ∀ state,
              ({state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ)
                  state ≠ 0 →
              ∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar),
          let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ
          let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
            {state | epsilon ^ upsilon ≤ |state.2 F - state.2 G| ∧
              ∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ upsilon ≤ ‖(state.1 edge).2 - (state.1 edge').2‖}
          let selected := event.indicator sharpQ
          let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
          let nativeVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          let rawAmbient :=
            (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
              (volume : Measure (Definition73RealAtomTimes target.incidence))
          let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            definition73RestrictFixedPhase d target.incidence state.1
          let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
          let gain := epsilon ^ upsilon * |Real.log epsilon| ^
            (max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
              (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1)))
          MemLp sharpQ ∞ rawAmbient ∧
          ∃ representative : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
            Measurable representative ∧
            eLpNorm representative ∞ nativeVolume ≤
              ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient ∧
            (∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => selected state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
                (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
                  factor * ∫ state, selected state * phi (reader state) ∂source) ∧
            (∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Continuous phi → HasCompactSupport phi →
              ∀ profiles : target.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ,
                (∀ atom point, 0 ≤ profiles atom point) →
                (∀ atom, HasCompactSupport (profiles atom)) →
                (∀ atom, ∫ point, profiles atom point = 1) →
              Tendsto (fun scale : ℝ => factor *
                ∫ input : Definition73RealAssociatedVariables d target.incidence ×
                    Definition73FixedPhaseConfiguration d target.incidence,
                  (selected (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                      input.1.2) * phi input.2) *
                    (definition73AllEdgeProfileFluxProduct presentations epsilon
                      (definition73ScaledLocalResidualProfiles profiles scale)
                      (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                        input.1.2)).toReal
                  ∂((definition73RealAssociatedLebesgueVolume d target.incidence).prod nativeVolume))
                atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))) := by
  obtain ⟨epsilon0, positive, atMostOne, output⟩ :=
    OriginalComponentFreeUpsilonAllSerialCasesSignedOutput.exists_positive_scale_component_signed_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven
  let target := componentRestrictionData sourceData wellFormed {component}
  obtain ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
      different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier,
      unitOutput⟩ := output epsilon he small sourceData wellFormed component shape allC seven
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have two : target.incidence.atomCount = 2 :=
    OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have noEmpty := TwoAtomSevenEdgeNoEmpty.no_empty_of_two_atoms_seven_edges
    target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
    targetWellFormed.atomsHaveTwoBottomPorts two seven bond parent.1 uniqueBond
  refine ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
    different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule upsilon hupsilon Cstar baseQ continuousQ compactQ support
  let Original := Definition73AllEdgeRealAssociatedVariables d target.incidence
  let Boundary := Definition73FixedPhaseConfiguration d target.incidence
  let rawEvent : Set Original := {state |
    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}
  let sharpQ : Original → ℝ := rawEvent.indicator baseQ
  let event : Set Original := {state |
    epsilon ^ upsilon ≤ |state.2 F - state.2 G| ∧
      ∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
        edge ≠ edge' →
        (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(state.1 edge).2 - (state.1 edge').2‖}
  let selected : Original → ℝ := event.indicator sharpQ
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
    (volume : Measure (Definition73RealAtomTimes target.incidence))
  let reader := fun state : Original => definition73RestrictFixedPhase d target.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
  let gain := epsilon ^ upsilon * |Real.log epsilon| ^
    (max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
      (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1)))
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d target.incidence target.layers tau baseQ continuousQ compactQ
  change MemLp sharpQ ∞ rawAmbient ∧
    (∀ state, |sharpQ state| ≤ lpNorm sharpQ ∞ rawAmbient) at ambientFacts
  let B := lpNorm sharpQ ∞ rawAmbient
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  have eventMeasurable : MeasurableSet rawEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have sharpMeasurable : Measurable sharpQ :=
    continuousQ.measurable.indicator eventMeasurable
  have eventClosed : IsClosed event := (closed_gap_geometry F G (epsilon ^ upsilon)).1
  have selectedMeasurable : Measurable selected :=
    sharpMeasurable.indicator eventClosed.measurableSet
  have selectedBound (state : Original) : |selected state| ≤ B := by
    by_cases member : state ∈ event
    · simpa only [selected, Set.indicator_of_mem member] using ambientFacts.2 state
    · simpa only [selected, Set.indicator_of_notMem member, abs_zero] using nonnegativeB
  let unitSharp : Original → ℝ := fun state => selected state / B
  have unitMeasurable : Measurable unitSharp := selectedMeasurable.div_const B
  have unitBound (state : Original) : |unitSharp state| ≤ 1 := by
    change |selected state / B| ≤ 1
    by_cases zero : B = 0
    · simp only [zero, div_zero, abs_zero, zero_le_one]
    · have positiveB : 0 < B := lt_of_le_of_ne nonnegativeB (Ne.symm zero)
      rw [abs_div, abs_of_pos positiveB]
      exact (div_le_one positiveB).mpr (selectedBound state)
  have testScaling (state : Original) : selected state = B * unitSharp state := by
    change selected state = B * (selected state / B)
    by_cases zero : B = 0
    · have valueBound : |selected state| ≤ B := selectedBound state
      rw [zero] at valueBound
      have valueZero : selected state = 0 :=
        abs_eq_zero.mp (le_antisymm valueBound (abs_nonneg _))
      simp only [zero, zero_mul, valueZero]
    · exact (div_mul_cancel₀ (selected state) zero).symm.trans (mul_comm _ _)
  have unitSupport (state : Original) (nonzero : unitSharp state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
      (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      epsilon ^ upsilon ≤ |state.2 F - state.2 G| ∧
      (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
        edge ≠ edge' →
        (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ upsilon ≤ ‖(state.1 edge).2 - (state.1 edge').2‖) := by
    have selectedNonzero : selected state ≠ 0 := by
      intro zero
      exact nonzero (by simp only [unitSharp, zero, zero_div])
    have gapMember : state ∈ event := by
      by_contra outside
      exact selectedNonzero (Set.indicator_of_notMem outside sharpQ)
    have sharpNonzero : sharpQ state ≠ 0 := by
      simpa only [selected, Set.indicator_of_mem gapMember] using selectedNonzero
    have member : state ∈ rawEvent := by
      by_contra outside
      exact sharpNonzero (Set.indicator_of_notMem outside baseQ)
    exact ⟨member, support state sharpNonzero, gapMember.1, gapMember.2⟩
  let unitPlus := (source.withDensity (fun state => ENNReal.ofReal (unitSharp state))).map reader
  let unitMinus := (source.withDensity (fun state => ENNReal.ofReal (-unitSharp state))).map reader
  let unitRepresentative := fun fixed : Boundary => factor *
    ((unitPlus.rnDeriv nativeVolume fixed).toReal - (unitMinus.rnDeriv nativeVolume fixed).toReal)
  have unitFacts := unitOutput schedule upsilon hupsilon Cstar unitSharp unitMeasurable unitBound unitSupport
  change Measurable unitRepresentative ∧
    eLpNorm unitRepresentative ∞ nativeVolume ≤ ENNReal.ofReal gain ∧
    (∀ phi : Boundary → ℝ, Measurable phi → Integrable phi nativeVolume →
      Integrable (fun state => unitSharp state * phi (reader state)) source ∧
        Integrable (fun fixed => phi fixed * unitRepresentative fixed) nativeVolume ∧
        (∫ fixed, phi fixed * unitRepresentative fixed ∂nativeVolume) =
          factor * ∫ state, unitSharp state * phi (reader state) ∂source) at unitFacts
  let representative := fun fixed : Boundary => B * unitRepresentative fixed
  have representativeMeasurable : Measurable representative :=
    measurable_const.mul unitFacts.1
  have essential : eLpNorm representative ∞ nativeVolume ≤
      ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
    have normScaling : eLpNorm representative ∞ nativeVolume =
        ENNReal.ofReal B * eLpNorm unitRepresentative ∞ nativeVolume := by
      change eLpNorm (B • unitRepresentative) ∞ nativeVolume = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal nonnegativeB]
    calc
      _ = ENNReal.ofReal B * eLpNorm unitRepresentative ∞ nativeVolume := normScaling
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal gain := mul_le_mul_right unitFacts.2.1 _
      _ = _ := by
        change ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) * ENNReal.ofReal gain = _
        rw [ofReal_lpNorm ambientFacts.1, mul_comm]
  have pairing (phi : Boundary → ℝ) (hphi : Measurable phi) (phiL1 : Integrable phi nativeVolume) :
      Integrable (fun state => selected state * phi (reader state)) source ∧
        Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
        (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
          factor * ∫ state, selected state * phi (reader state) ∂source := by
    have facts := unitFacts.2.2 phi hphi phiL1
    have sourceEq : (fun state => selected state * phi (reader state)) =
        (fun state => B * (unitSharp state * phi (reader state))) := by
      funext state
      rw [testScaling state]
      ring
    have boundaryEq : (fun fixed => phi fixed * representative fixed) =
        (fun fixed => B * (phi fixed * unitRepresentative fixed)) := by
      funext fixed
      dsimp only [representative]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [sourceEq]
      exact facts.1.const_mul B
    · rw [boundaryEq]
      exact facts.2.1.const_mul B
    · rw [sourceEq, boundaryEq, integral_const_mul, integral_const_mul, facts.2.2]
      ring
  refine ⟨ambientFacts.1, representative, representativeMeasurable, essential, pairing, ?_⟩
  intro phi continuousPhi compactPhi profiles nonnegative compactProfiles unitMass
  have phiL1 : Integrable phi nativeVolume :=
    continuousPhi.integrable_of_hasCompactSupport compactPhi
  have targetPairing := (pairing phi continuousPhi.measurable phiL1).2.2
  let X := Definition73RealAssociatedVariables d target.incidence × Boundary
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := target.incidence)
  let homeomorph := nonfullFixedCoordinateHomeomorph (d := d) (M := target.incidence)
  let combined := rawEvent ∩ event
  let jointEvent : Set X := chart.symm ⁻¹' combined
  have gapNull : source (frontier event) = 0 :=
    measure_mono_null (closed_gap_geometry F G (epsilon ^ upsilon)).2
      (OriginalTwoContactGapBoundary.joint_gap_boundary_eq_zero target targetWellFormed
        F G different exhaustive presentations bond parent uniqueBond noEmpty schedule
        (allC F) (allC G) (by omega : 0 < d) he (Real.rpow_pos_of_pos he upsilon))
  have timeNull : source (frontier rawEvent) = 0 :=
    measure_mono_null
      (continuous_snd.frontier_preimage_subset
        (definition73RealAssociatedTimeDomain target.layers tau))
      (OriginalTwoAtomTimeDomainBoundary.original_time_frontier_preimage_eq_zero
        target targetWellFormed F G different exhaustive presentations firstSlot secondSlot
        bond parent.1 uniqueBond firstBond secondBond noEmpty schedule tau (by omega : 0 < d) he)
  have combinedSubset : frontier combined ⊆ frontier rawEvent ∪ frontier event := by
    intro state member
    rcases frontier_inter_subset rawEvent event member with first | second
    · exact Or.inl first.1
    · exact Or.inr second.2
  have combinedNull : source (frontier combined) = 0 :=
    measure_mono_null combinedSubset (measure_union_null_iff.mpr ⟨timeNull, gapNull⟩)
  have combinedMeasurable : MeasurableSet combined :=
    eventMeasurable.inter eventClosed.measurableSet
  have jointEventMeasurable : MeasurableSet jointEvent :=
    combinedMeasurable.preimage chart.symm.measurable
  have jointBoundary :
      nonfullFixedRegularJointMeasure (d := d) schedule presentations epsilon
        (frontier jointEvent) = 0 := by
    change source.map chart (frontier (chart.symm ⁻¹' combined)) = 0
    rw [Measure.map_apply chart.measurable isClosed_frontier.measurableSet]
    change source (homeomorph ⁻¹' frontier (homeomorph.symm ⁻¹' combined)) = 0
    rw [homeomorph.preimage_frontier]
    have inverseSet : homeomorph ⁻¹' (homeomorph.symm ⁻¹' combined) = combined := by
      ext state
      simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
    rw [inverseSet]
    exact combinedNull
  have selectedEq : selected = combined.indicator baseQ := by
    funext state
    by_cases inTime : state ∈ rawEvent <;> by_cases inGap : state ∈ event <;>
      simp [selected, sharpQ, combined, inTime, inGap]
  let jointTest : X → ℝ := fun input => baseQ (chart.symm input) * phi input.2
  have jointContinuous : Continuous jointTest :=
    (continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm).mul
      (continuousPhi.comp continuous_snd)
  have pullbackCompact : HasCompactSupport (fun input => baseQ (chart.symm input)) :=
    compactQ.comp_homeomorph homeomorph.symm
  have jointCompact : HasCompactSupport jointTest := pullbackCompact.mul_right
  have sameTest (input : X) :
      jointEvent.indicator jointTest input = selected (chart.symm input) * phi input.2 := by
    rw [selectedEq]
    by_cases member : input ∈ jointEvent
    · have rawMember : chart.symm input ∈ combined := member
      simp only [Set.indicator_of_mem member, Set.indicator_of_mem rawMember, jointTest]
    · have rawOutside : chart.symm input ∉ combined := member
      simp only [Set.indicator_of_notMem member, Set.indicator_of_notMem rawOutside, zero_mul]
  have targetIntegral :
      (∫ input, jointEvent.indicator jointTest input
        ∂nonfullFixedRegularJointMeasure schedule presentations epsilon) =
        ∫ state, selected state * phi (reader state) ∂source := by
    rw [nonfullFixedRegularJointMeasure, integral_map_equiv]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun state => by
      dsimp only
      rw [sameTest, chart.symm_apply_apply]
      rfl
  have convergence := NonfullSignedNullFrontierProfileLimit.tendsto_compact_indicator_of_null_frontier
    schedule targetWellFormed.linePathWellFormed presentations (by omega : 0 < d) he
    jointEvent jointEventMeasurable jointBoundary jointTest jointContinuous jointCompact
    profiles nonnegative compactProfiles unitMass
  rw [targetIntegral] at convergence
  have scaled := convergence.const_mul factor
  rw [← targetPairing] at scaled
  apply scaled.congr'
  apply Filter.Eventually.of_forall
  intro scale
  dsimp only
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun input => by
    dsimp only
    rw [sameTest]
    rfl

end

end Boltzmann.Molecule.OriginalComponentClosedGapSharpNormProfileOutput
