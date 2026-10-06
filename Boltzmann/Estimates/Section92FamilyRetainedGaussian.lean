module

public import Boltzmann.Estimates.Section92ErrorProposition98
public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Molecule.ActualUnweightedFluxDomination

/-!
# The two-family P9.8 bound inside the same mixed retained word

The same B from the actual natural-cap family factory controls its selected
literal cross sections pointwise on original regular contact. This is
consumed inside the supported unweighted word, preserving the full Q,
each kept C/O kernel, dependent fixed anchor, original epsilon factor and
one positive Gaussian. No weighted-source AE assertion is transferred to
an unweighted law, and no extra flux is inserted in the original integral.

The existing geometric Selection has a mixed free-spine skeleton. This
local application does not claim arbitrary legal-operation coverage or the
remaining joint clock and Y estimate (9.75), and its threshold is fixed-tau.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92FamilyRetainedGaussian

open Classical MeasureTheory Boltzmann.Molecule Section10
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedSelectedTerminalMap ActualTerminalNamedAngularSource
open ActualNormalThreeAngularChart ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

private theorem selected_flux_le_full_speed
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (selected : Finset M.Atom) :
    (∏ atom ∈ selected, definition73IncomingFlux epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)) ≤
      ENNReal.ofReal (∏ atom : M.Atom,
        (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) := by
  let speed : M.Atom → ℝ := fun atom =>
    1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
      (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖
  have one_le_speed (atom : M.Atom) : 1 ≤ speed atom := by
    dsimp only [speed]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have localBound (atom : M.Atom) :
      definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1) ≤
        ENNReal.ofReal (speed atom) := by
    let input : ℝ × (PhasePoint d × PhasePoint d) :=
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
    have radius : ‖input.2.1.1 - input.2.2.1 +
        input.1 • (input.2.1.2 - input.2.2.2)‖ = epsilon := (regular atom).2.1
    have unit := norm_definition73ContactNormal hepsilon input radius
    have innerBound :
        |⟪input.2.1.2 - input.2.2.2, definition73ContactNormal epsilon input⟫_ℝ| ≤
          ‖input.2.1.2 - input.2.2.2‖ := by
      simpa only [unit, mul_one] using
        abs_real_inner_le_norm (input.2.1.2 - input.2.2.2)
          (definition73ContactNormal epsilon input)
    have negativeBound :
        -min (⟪input.2.1.2 - input.2.2.2,
          definition73ContactNormal epsilon input⟫_ℝ) 0 ≤
          ‖input.2.1.2 - input.2.2.2‖ := by
      rw [← max_neg_neg, neg_zero]
      exact max_le ((neg_le_abs _).trans innerBound) (norm_nonneg _)
    change ENNReal.ofReal (-min (⟪input.2.1.2 - input.2.2.2,
      definition73ContactNormal epsilon input⟫_ℝ) 0) ≤
        ENNReal.ofReal (1 + ‖input.2.1.2 - input.2.2.2‖)
    exact ENNReal.ofReal_le_ofReal
      (negativeBound.trans (le_add_of_nonneg_left zero_le_one))
  calc
    (∏ atom ∈ selected, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) ≤
        ∏ atom ∈ selected, ENNReal.ofReal (speed atom) :=
      Finset.prod_le_prod' (fun atom _ => localBound atom)
    _ = ENNReal.ofReal (∏ atom ∈ selected, speed atom) :=
      (ENNReal.ofReal_prod_of_nonneg
        (fun atom _ => zero_le_one.trans (one_le_speed atom))).symm
    _ ≤ ENNReal.ofReal (∏ atom : M.Atom, speed atom) :=
      ENNReal.ofReal_le_ofReal
        (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ selected)
          (fun atom _ => zero_le_one.trans (one_le_speed atom))
          (fun atom _ _ => one_le_speed atom))

/-- The SAME two-family P9.8 B and clock estimates, with the selected
Gaussian inequality pointwise on original regular-contact states and the
original logarithmic all-edge cutoff. No source or AE premise is used. -/
theorem naturalFamily_fixedWidth_regular_selected_flux_gaussian
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          (source.ExactIsFRepresentative (parameters.fParameters ell) ∨
            source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence,
                (∀ atom : source.molecule.data.incidence.Atom,
                  state ∈ (presentations atom).definition73RegularContactStateSet
                    parameters.epsilon) →
                  (∀ edge : source.molecule.data.incidence.Edge,
                    ‖(state.1 edge).2‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                  ∀ selected : Finset source.molecule.data.incidence.Atom,
                    (∏ atom ∈ selected, definition73IncomingFlux parameters.epsilon
                      (state.2 atom, (presentations atom).incomingPhasePair state.1)) *
                      ENNReal.ofReal (Real.exp (-2 * gamma *
                        ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ≤
                    ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma *
                      ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) ∧
              ∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  source.molecule.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  have original := Section92ErrorProposition98.naturalFamily_fixedWidth_common_prefactor
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro parameters dimensionEq layersEq gammaEq small ell source member presentations gamma
    gammaLower gammaUpper
  have positive := parameters.epsilon_positive
  obtain ⟨B, bOne, velocityBound, clockBound⟩ :=
    prefactors parameters dimensionEq layersEq gammaEq small ell source member
      presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, ?_, clockBound⟩
  intro state regular cutoff selected
  have bound :
      (∏ atom : source.molecule.data.incidence.Atom,
        (1 + ‖(state.1 ((presentations atom).bottomEdgeAtSlot 0)).2 -
          (state.1 ((presentations atom).bottomEdgeAtSlot 1)).2‖)) ≤
        B * Real.exp (gamma *
          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) := by
    apply velocityBound (fun edge => (state.1 edge).2) cutoff
    · intro atom
      exact ActualRegularLocalEnergy.local_energy_eq_of_regularContact
        (presentations atom) parameters.epsilon state (regular atom)
    · intro atom kind slot
      have copies : (presentations atom).outgoingPhasePair state.1 =
          (presentations atom).incomingPhasePair state.1 := by
        simpa only [kind, definition73SerialOutput] using (regular atom).2.2
      fin_cases slot
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copies).symm
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copies).symm
  let energy : ℝ :=
    ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  have selectedBound :
      (∏ atom ∈ selected, definition73IncomingFlux parameters.epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) ≤
      ENNReal.ofReal (B * Real.exp (gamma * energy)) :=
    (selected_flux_le_full_speed presentations parameters.epsilon positive
      state regular selected).trans (ENNReal.ofReal_le_ofReal bound)
  have scalar : (B * Real.exp (gamma * energy)) * Real.exp (-2 * gamma * energy) =
      B * Real.exp (-gamma * energy) := by
    rw [mul_assoc, ← Real.exp_add]
    have exponent : gamma * energy + (-2 * gamma * energy) = -gamma * energy := by ring
    rw [exponent]
  calc
    (∏ atom ∈ selected, definition73IncomingFlux parameters.epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)) *
        ENNReal.ofReal (Real.exp (-2 * gamma * energy)) ≤
        ENNReal.ofReal (B * Real.exp (gamma * energy)) *
          ENNReal.ofReal (Real.exp (-2 * gamma * energy)) :=
      mul_le_mul_left selectedBound _
    _ = ENNReal.ofReal ((B * Real.exp (gamma * energy)) *
        Real.exp (-2 * gamma * energy)) :=
      (ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans bOne) (Real.exp_nonneg _))).symm
    _ = ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * energy)) := by
      rw [scalar, ENNReal.ofReal_mul (zero_le_one.trans bOne)]

/-- One actual common prefactor controls the original normalized Gaussian
source and every omitted-clock domain. The Gaussian estimate is consumed
pointwise on the retained original contact indicator, for the SAME native
word, not under an assumed unweighted almost-everywhere source law. -/
theorem naturalFamily_fixedWidth_mixed_retained_gaussian
    (d layers Gamma : ℕ) (dimension : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let A := c * (1 + 8 * (Gamma : ℝ))
    let C := Real.exp (64 * A ^ 3) * c
    let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
    let Cstar := max (max 0 Cv + 2) (K + 1)
    let epsilon0 := Real.exp (-max ((Gamma : ℝ) + 2)
      (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
        (tau.1 : ℝ)⁻¹)))
    1 ≤ C ∧ 0 ≤ Cstar ∧ 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters), parameters.scaleDimension = d →
        parameters.L = layers → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule),
          (source.ExactIsFRepresentative (parameters.fParameters ell) ∨
            source.ExactIsFErrorRepresentativeBounded (parameters.fParameters ell)) →
          ∀ (presentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
            (gamma : ℝ), |Real.log parameters.epsilon|⁻¹ ≤ gamma → gamma ≤ 1 →
            ∃ B : ℝ, 1 ≤ B ∧
              (∀ omitted : Finset source.molecule.data.incidence.Atom,
                ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
                  source.molecule.data.layers tau omitted) ≤
                  ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * C * (tau.1 : ℝ)) ^
                    source.molecule.data.incidence.atomCount * |Real.log parameters.epsilon| ^
                      (Cstar * ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
              ∀ (tree : CutTree source.molecule.data source.molecule.wellFormed) (selection : Selection tree)
                (full : source.molecule.data.IsFull)
                (schedule : source.molecule.data.incidence.Definition73AtomLinearization),
                ∃ (choices : Choices selection) (orientations : Orientations selection),
                  IncomingWitness selection choices orientations ∧
                  ∀ Q : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞,
                    Measurable Q →
                    (∀ state, Q state ≠ 0 → ∀ edge : source.molecule.data.incidence.Edge,
                      ‖(state.1 edge).2‖ ≤ |Real.log parameters.epsilon| ^ Cv) →
                    ENNReal.ofReal (definition73AssociatedEpsilonFactor
                        d source.molecule.data.incidence parameters.epsilon) *
                      (∫⁻ state, Q state * ENNReal.ofReal (Real.exp (-2 * gamma *
                          ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))
                        ∂schedule.definition73ScheduledRegularJointMeasure
                          presentations parameters.epsilon) ≤
                      ∫⁻ named, normalizedUnweightedTracePairing selection choices full
                          d parameters.epsilon ((terminalCoordinates selection d).symm named)
                          (fun obs =>
                            ({state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
                              ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet
                                parameters.epsilon}.indicator
                              (fun state => ENNReal.ofReal B * Q state *
                                ENNReal.ofReal (Real.exp (-gamma *
                                  ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                                    ‖(state.1 edge).2‖ ^ 2)))) obs.2)
                        ∂Measure.pi
                          (fun _ : ↥(selectedTerminalComponents selection) => angularMeasure d) := by
  have original := naturalFamily_fixedWidth_regular_selected_flux_gaussian
    d layers Gamma dimension tau Cv
  dsimp only at original ⊢
  obtain ⟨constantOne, exponentNonnegative, epsilonPositive, prefactors⟩ := original
  refine ⟨constantOne, exponentNonnegative, epsilonPositive, ?_⟩
  intro parameters dimensionEq layersEq gammaEq small ell source member presentations gamma
    gammaLower gammaUpper
  have positive := parameters.epsilon_positive
  obtain ⟨B, bOne, pointwise, clockBound⟩ :=
    prefactors parameters dimensionEq layersEq gammaEq small ell source member
      presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, clockBound, ?_⟩
  intro tree selection full schedule
  obtain ⟨choices, orientations, incoming, sourceBound⟩ :=
    exists_original_le_terminal_unweighted_physicalFlux selection full schedule presentations
  refine ⟨choices, orientations, incoming, ?_⟩
  intro Q hQ cutoff
  let Raw := Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence
  let energy : Raw → ℝ := fun state =>
    ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2
  let weighted : Raw → ℝ≥0∞ := fun state =>
    Q state * ENNReal.ofReal (Real.exp (-2 * gamma * energy state))
  let upper : Raw → ℝ≥0∞ := fun state =>
    ENNReal.ofReal B * Q state * ENNReal.ofReal (Real.exp (-gamma * energy state))
  let regular : Set Raw := {state | ∀ atom,
    state ∈ (presentations atom).definition73RegularContactStateSet parameters.epsilon}
  let physical : Raw → ℝ≥0∞ := fun state =>
    ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux parameters.epsilon
      (state.2 atom, (presentations atom).incomingPhasePair state.1)
  have hEnergy : Measurable energy := by
    change Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
        ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)
    apply Finset.measurable_sum
    intro edge _
    fun_prop
  have hWeighted : Measurable weighted := hQ.mul
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul hEnergy)))
  have pointwiseMajorant (state : Raw) :
      physical state * (regular.indicator weighted) state ≤
        (regular.indicator upper) state := by
    by_cases member : state ∈ regular
    · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
      by_cases vanishes : Q state = 0
      · simp only [weighted, upper, vanishes, zero_mul, mul_zero, le_refl]
      · have bound : physical state *
            ENNReal.ofReal (Real.exp (-2 * gamma * energy state)) ≤
              ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * energy state)) :=
          pointwise state member (cutoff state vanishes) (selectedOriginalAtoms selection)
        calc
          physical state * weighted state =
              (physical state * ENNReal.ofReal (Real.exp (-2 * gamma * energy state))) *
                Q state := by dsimp only [weighted]; ac_rfl
          _ ≤ (ENNReal.ofReal B * ENNReal.ofReal (Real.exp (-gamma * energy state))) *
              Q state := mul_le_mul' bound le_rfl
          _ = upper state := by dsimp only [upper]; ac_rfl
    · simp only [Set.indicator_of_notMem member, mul_zero, le_refl]
  have bound := sourceBound d (by omega) parameters.epsilon positive weighted hWeighted
  apply bound.trans
  apply lintegral_mono
  intro named
  exact normalizedUnweightedTracePairing_mono selection d parameters.epsilon full choices
    ((terminalCoordinates selection d).symm named)
    (fun obs => physical obs.2 * (regular.indicator weighted) obs.2)
    (fun obs => (regular.indicator upper) obs.2)
    (fun obs => pointwiseMajorant obs.2)

end

end Boltzmann.Estimates.Section92FamilyRetainedGaussian
