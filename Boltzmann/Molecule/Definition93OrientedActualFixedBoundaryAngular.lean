module

public import Boltzmann.Molecule.Definition812GeneralCutActualFixedIntegralMeasurable
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomAngular
public import Boltzmann.Molecule.Definition91ActualTwoFixedTopNormalization
public import Boltzmann.Molecule.Definition93OrientedTwoAtomBondFixed
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# The normalized actual fixed-boundary density in angular coordinates

Locked arXiv:2408.07818v3, Definition 7.3,
Proposition 8.14 and Proposition 9.3(1), printed pages 64--65, 73 and 78--79.

For EVERY original ALL-fixed tuple, the actual F retained-BOTTOM source
followed by the actual dependent G retained-TOP source has the literal
one-fixed-bottom angular formula after multiplication by the ORIGINAL
associated epsilon factor. The same measurable original raw-state test
is recovered from both actual cut outputs, without product factorization.

The existing fixed-output classification proves G's associated factor is
one. The existing general-cut factor product then identifies the original
factor with F's factor; the existing angular theorem cancels its surface
factor. Joint measurability of the actual G integral is derived, not assumed.
The actual free seed, ordered output phases, signed clock, unnormalized
sphere measure and single negative incoming flux remain explicit.

G is NOT replaced by a collision indicator. This is an identity for the
actual nested density, not an assertion that every original mixed-fixed
fiber equals that density, nor an identification with unrestricted Delta.
The literal oriented two-atom geometry and absence of empty spectators
are explicit; no new source, AE, L1, finite-mass or finite-test premise is
introduced. Both original C/O kinds remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFixedBoundaryAngular

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery OrientedActualNestedBoundaryMeasurable
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds OrientedTwoAtomBondFixed
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- The actual boundary density, with the ORIGINAL normalization, is the
literal F angular integral of the unchanged dependent actual G integral.
This holds at every original fixed tuple, without identifying the original
mixed-fixed conditional source or replacing G by a physical indicator. -/
theorem lintegral_actual_fixed_boundary_normalized_angular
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
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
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
    let oneFree := actual_output_atomCount data wellFormed F G different exhaustive true
    let atom := freeSchedule.atomAt (Fin.cast oneFree.symm (0 : Fin 1))
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    let z₁ := originalFixed firstFixed
    let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d Free freeState.1))
      let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫⁻ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
          fixedPresentations epsilon fixedTop
    let seed := fun second : PhasePoint d =>
      definition73BottomSeed ((bottomSplit d Free).symm
        ((fun _ => z₁), fun _ : ComplementBottomEdge Free => second))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ freeState, H freeState
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          H ((freePresentations atom).updateAllEdgePhaseTimeState
            (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
            (definition73SerialOutput (Free.atomKind atom) epsilon
              (time, (z₁,
                (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))), time))
        ∂volume ∂HardSphere.collisionSphereMeasure d := by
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
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let z₁ := originalFixed firstFixed
  let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    ∫⁻ fixedState,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  have jointMeasurable := measurable_lintegral_actual_fixed_output_original_test
    data wellFormed {F} presentations fixedSchedule epsilon hQ
  have sectionMeasurable : Measurable
      (fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
        (originalFixed, freeState)) := measurable_const.prodMk measurable_id
  have restrictedMeasurable := jointMeasurable.comp sectionMeasurable
  have hH : Measurable H := restrictedMeasurable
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
  have angular :=
    ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
      (M := Free) hd freeSchedule freePath freePresentations oneFree bottomShape freeFixedShape he
      (fun _ => z₁) (Q := H) hH
  have normalized := congrArg
    (fun factor : ℝ => ENNReal.ofReal factor *
      (∫⁻ freeState, H freeState
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)))
    freeFactor.symm
  exact normalized.trans angular

end

end Boltzmann.Molecule.OrientedActualFixedBoundaryAngular
