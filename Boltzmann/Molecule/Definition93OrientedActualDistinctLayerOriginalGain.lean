module

public import Boltzmann.Molecule.Definition812GeneralCutActualFixedSignedIntegralMeasurable
public import Boltzmann.Molecule.Definition93OrientedActualFixedSignedProfile
public import Boltzmann.Molecule.Definition93OrientedActualDistinctLayerOriginalSupport
public import Boltzmann.Molecule.Definition93ActualDistinctLayerIncomingSourceGain
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Different original layers give the actual original-test nested-source gain

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the different-layer case (i) and the final paragraph
of its proof. The literal support alternative (9.22) is NOT required.

The input to the existing distinct-layer incoming theorem is the actual
anchored G integral of the SAME recovered original real Q. Existing actual
G-fiber integrability and its coefficient-one bound give a measurable
bounded profile. Its nonzero absolute integral supplies both actual
F-bottom speed bounds and ONE original domain/contact witness by C998.
No time/contact support of that profile is supplied as a premise.

The actual F singleton and bottom/fixed shapes, canonical-to-scheduled
atom equality, and original epsilon normalization are all derived.
The native short-time coefficient is retained together with the exact
high-speed, half-axis and small-axis coefficients. Different layer labels
are those of the ORIGINAL molecule; no local relabeling or time-window
assumption is introduced.

Both C/O kinds, all original signed clocks and every original fixed tuple
remain. The conclusion is actual outer L1 and a literal original-normalized
nested-source bound, not every-original-fiber disintegration, a physical
weak-contact indicator equality or a claim covering all Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualDistinctLayerOriginalGain

open Classical MeasureTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery GeneralCutActualFixedSignedIntegralMeasurable
open OrientedActualFixedSignedProfile OrientedActualDistinctLayerOriginalSupport
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds OrientedTwoAtomBondFixed
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- Original all-edge velocity and time support, with different ORIGINAL
layers, gives genuine outer L1 and the exact four-term source gain.
No (9.22), profile-support, source-identification or L1 premise is added. -/
theorem integrable_and_abs_normalizedIntegral_le_original_distinct_layers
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
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (tau : PositiveLayerWidth)
    (differentLayers : data.layers.atomLayer F ≠ data.layers.atomLayer G)
    (upsilon : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    let Free := (generalCutOutputData data wellFormed {F} true).incidence
    let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    let lastFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
    let z₁ := originalFixed firstFixed
    let z₇ := originalFixed lastFixed
    let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d Free freeState.1))
      let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
          fixedPresentations epsilon fixedTop
    let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let kappa : ℝ := 2 * max 1 T
    let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B
    let Khigh : ℝ≥0∞ := c *
      (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C +
        C * ENNReal.ofReal (tau.1 : ℝ)) * sigma
    let Khalf : ℝ≥0∞ := c *
      ENNReal.ofReal ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)) *
      ENNReal.ofReal (tau.1 : ℝ) * sigma
    let Ksmall : ℝ := B * (3 + T) * (tau.1 : ℝ) * sigma.toReal *
      (volume (Metric.closedBall (0 : Velocity d) (3 + T))).toReal
    let Kshort : ℝ := B * (2 * R) * sigma.toReal * V.toReal
    Integrable H (retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)) ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ freeState, H freeState
            ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)| ≤
        epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Ksmall) := by
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let freePath :=
    (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let oneFree := actual_output_atomCount data wellFormed F G different exhaustive true
  let atom := freeSchedule.atomAt (Fin.cast oneFree.symm (0 : Fin 1))
  let canonicalAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
    ⟨F, by simp⟩
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let lastFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  let z₁ := originalFixed firstFixed
  let z₇ := originalFixed lastFixed
  let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    ∫ fixedState,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  have jointMeasurable := measurable_integral_actual_fixed_output_original_test
    data wellFormed {F} presentations fixedSchedule epsilon hQ
  have sectionMeasurable : Measurable
      (fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
        (originalFixed, freeState)) := measurable_const.prodMk measurable_id
  have restrictedMeasurable := jointMeasurable.comp sectionMeasurable
  have hH : Measurable H := restrictedMeasurable
  have profile (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :=
    integrable_and_abs_integral_actual_fixed_output_original_test_le
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape schedule epsilon originalFixed freeState Q hQ B bound
  have profileBound (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      |H freeState| ≤ B := (profile freeState).2.1
  have canonical_eq : canonicalAtom = atom := by
    apply (generalCutOutputAtomEquiv data wellFormed {F} true).injective
    apply Subtype.ext
    have canonicalRead :
        (generalCutOutputAtomEquiv data wellFormed {F} true canonicalAtom).val = F := by
      simp only [canonicalAtom, Equiv.apply_symm_apply]
    have scheduledRead :
        (generalCutOutputAtomEquiv data wellFormed {F} true atom).val = F :=
      Finset.mem_singleton.mp (of_decide_eq_true
        (generalCutOutputAtomEquiv data wellFormed {F} true atom).property)
    exact canonicalRead.trans scheduledRead.symm
  have bottomShape (edge : Free.Edge) :
      Free.IsBottomEnd edge ↔
        edge = (freePresentations atom).bottomEdgeAtSlot 0 ∨
        edge = (freePresentations atom).bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true atom
      (freePresentations atom) edge
  have freeFixedShape (edge : Free.Edge) :
      edge ∈ Free.fixedEndEdges ↔ edge = (freePresentations atom).bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different presentations 1
      fixed_shape atom edge
  have supportH (freeState : Definition73AllEdgeRealAssociatedVariables d Free)
      (nonzero : H freeState ≠ 0) :
      let zFirst := freeState.1 ((freePresentations atom).bottomEdgeAtSlot 0)
      let zSecond := freeState.1 ((freePresentations atom).bottomEdgeAtSlot 1)
      ‖zFirst.2‖ ≤ R ∧ ‖zSecond.2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes data.incidence,
          times ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          times F = freeState.2 atom ∧
          ‖zSecond.1 - z₇.1 + times G • (zSecond.2 - z₇.2)‖ ≤ epsilon := by
    have normNonzero := (profile freeState).2.2 nonzero
    have derived := actual_free_support_of_original_velocity_time_support
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState
      tau R hQ.abs.ennreal_ofReal (fun originalState absNonzero => by
        apply support originalState
        intro zero
        exact absNonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero])) normNonzero
    change
      ‖(freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes data.incidence,
          times ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          times F = freeState.2 canonicalAtom ∧
          ‖(freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 1)).1 - z₇.1 +
            times G • ((freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 1)).2 -
              z₇.2)‖ ≤ epsilon at derived
    rw [canonical_eq] at derived
    exact derived
  have gain :=
    ActualDistinctLayerIncomingSourceGain.integrable_and_abs_normalizedIntegral_le_distinct_layers_incoming
      (M := Free) (N := data.incidence) hd2 freeSchedule freePath freePresentations
      oneFree bottomShape freeFixedShape data.layers tau F G differentLayers he heOne upsilon hupsilon
      (fun _ => z₁) z₇ H hH B R hB hR profileBound supportH
  have fixedTopShape (edge : Fixed.Edge) :
      edge ∈ Fixed.fixedEndEdges ↔ Fixed.IsTopEnd edge :=
    fixed_output_fixed_iff_top data wellFormed F G different exhaustive presentations
      0 1 bond bondForm uniqueBond firstBond secondBond fixed_shape edge
  have fixedFactor : definition73AssociatedEpsilonFactor d Fixed epsilon = 1 :=
    ActualTwoFixedTopNormalization.associatedEpsilonFactor_eq_one
      fixedPath fixedPresentations fixedTopShape epsilon
  have freeFactor : definition73AssociatedEpsilonFactor d Free epsilon =
      definition73AssociatedEpsilonFactor d data.incidence epsilon := by
    have factorProduct := generalCutOutput_associatedEpsilonFactor_mul
      data wellFormed {F} d he.ne'
    change definition73AssociatedEpsilonFactor d Free epsilon *
      definition73AssociatedEpsilonFactor d Fixed epsilon =
        definition73AssociatedEpsilonFactor d data.incidence epsilon at factorProduct
    rw [fixedFactor, mul_one] at factorProduct
    exact factorProduct
  refine ⟨gain.1, ?_⟩
  have estimate := gain.2
  rw [freeFactor] at estimate
  exact estimate

end

end Boltzmann.Molecule.OrientedActualDistinctLayerOriginalGain
