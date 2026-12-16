module

public import Boltzmann.Molecule.Definition93OrientedActualFixedEndpointSpeed
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration

/-!
# Original fixed endpoint speeds from a nonzero actual nested functional

Locked arXiv:2408.07818v3, P9.3(1), printed78--79.

A nonzero signed outer integral yields an actual F raw state with nonzero
actual G profile AND the native retained-bottom readback. The SAME original
Q velocity support then bounds both original supplied fixed velocities.
The first endpoint is identified only at this native-source AE witness;
no ambient-AE restriction or pointwise fixed-first assumption is used.

No boundedness, L1, time-domain, clock-alternative, radius or dimension
positivity premise is needed for this necessary support implication.
Outside these endpoint bounds the Q-weighted functional is zero, not
necessarily the retained kernel. No physical mixed-fiber identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualNestedEndpointSpeed

open Classical MeasureTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery OrientedActualFixedEndpointSpeed
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- Both original fixed endpoint speeds are consequences of original Q
support whenever the actual nested signed functional is nonzero. -/
theorem fixed_endpoint_speeds_of_actual_nested_integral_ne_zero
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
    (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (R : ℝ)
    (support : ∀ originalState, Q originalState ≠ 0 →
      ∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) :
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
    (∫ freeState, H freeState
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)) ≠ 0 →
      ‖z₁.2‖ ≤ R ∧ ‖z₇.2‖ ≤ R := by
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
  let source := retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)
  change (∫ freeState, H freeState ∂source) ≠ 0 → ‖z₁.2‖ ≤ R ∧ ‖z₇.2‖ ≤ R
  intro nonzero
  have often := frequently_ae_ne_zero_of_integral_ne_zero nonzero
  have readback := retainedFixedBottomKernel_ae_readback
    freeSchedule freePath freePresentations epsilon (fun _ => z₁)
  obtain ⟨freeState, profileNonzero, firstReadback⟩ := (often.and_eventually readback).exists
  let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
    (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
      (definition73RestrictStarPhase d Free freeState.1))
  let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
  let fixedSource := retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  let test := fun fixedState : Definition73AllEdgeRealAssociatedVariables d Fixed =>
    Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
  have normNonzero : (∫⁻ fixedState, ENNReal.ofReal |test fixedState| ∂fixedSource) ≠ 0 := by
    intro zero
    have bound : |H freeState| ≤
        (∫⁻ fixedState, ENNReal.ofReal |test fixedState| ∂fixedSource).toReal := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_lintegral_norm (μ := fixedSource) test)
    rw [zero, ENNReal.toReal_zero] at bound
    exact profileNonzero (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))
  have endpoints := endpoint_speeds_of_actual_fixed_integral_ne_zero
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState
    R hQ.abs.ennreal_ofReal (fun originalState absNonzero => by
      apply support originalState
      intro zero
      exact absNonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero])) normNonzero
  change ‖(freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 0)).2‖ ≤ R ∧
    ‖z₇.2‖ ≤ R at endpoints
  have bottomMember : Free.IsBottomEnd ((freePresentations canonicalAtom).bottomEdgeAtSlot 0) :=
    (actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true canonicalAtom
      (freePresentations canonicalAtom) _).mpr (Or.inl rfl)
  have fixedMember : (freePresentations canonicalAtom).bottomEdgeAtSlot 0 ∈ Free.fixedEndEdges :=
    (free_output_fixed_iff_bottom_zero data wellFormed F G different presentations 1
      fixed_shape canonicalAtom _).mpr rfl
  let firstEdge : FixedBottomEdge Free :=
    ⟨⟨(freePresentations canonicalAtom).bottomEdgeAtSlot 0, bottomMember⟩, fixedMember⟩
  have firstValue : freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 0) = z₁ :=
    congrFun firstReadback firstEdge
  rw [firstValue] at endpoints
  exact endpoints

end

end Boltzmann.Molecule.OrientedActualNestedEndpointSpeed
