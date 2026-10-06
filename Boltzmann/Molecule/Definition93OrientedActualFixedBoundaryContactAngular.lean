module

public import Boltzmann.Molecule.Definition93OrientedActualFixedSourceContactEvaluation
public import Boltzmann.Molecule.Definition93OrientedActualFixedBoundaryAngular

/-!
# The actual normalized angular density with strict G contact evaluated

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the literal oriented j=2 regular-source formula
toward (9.26).

The original epsilon factor and the actual F retained-bottom/G retained-top
density are unchanged. In its existing angular formula, the G integral is
replaced pointwise by zero when its kind-dependent input has no strict
contact, and otherwise by the SAME original Q evaluated after complete
raw-state recovery. The actual F seed, signed F clock, native sphere
measure and single negative incoming flux are retained literally.

The dependent choice below only names a supplied strict-contact time in
the nonzero branch. Its value is proved equal to the existing actual G
integral, without any measurability, source, alignment or AE premise. For C,
the input velocities and the drawn output velocities are both reversed,
and G's actual signed clock is minus the chosen time. O uses the unchanged
ordered pair and clock. No time window or coordinate is discarded.

This is a formula for the constructed restricted regular source, NOT the
paper's weak/grazing collision indicator, unrestricted Delta, or an
every-original-mixed-fixed-fiber identity. The original no-empty and
oriented two-atom geometry remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFixedBoundaryContactAngular

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open CollisionJointReversal ActualFullOneAtomSource GeneralCutRawStateRecovery
open OrientedActualFixedBoundaryAngular OrientedActualFixedSourceContactEvaluation
open OrientedTwoAtomCutCarriers
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

/-- The actual normalized density has a strict-contact zero/evaluation
angular formula for the SAME recovered original test. The chosen G contact
time is reversed only in the C branch, together with BOTH drawn velocities;
the original F/G sources, fixed tuple and all signed clocks are preserved. -/
theorem lintegral_actual_fixed_boundary_normalized_contact_angular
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
    let freeAtom := freeSchedule.atomAt (Fin.cast oneFree.symm (0 : Fin 1))
    let freeReaderAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
      ⟨F, by simp⟩
    let oneFixed := actual_output_atomCount data wellFormed F G different exhaustive false
    let fixedAtom := fixedSchedule.atomAt (Fin.cast oneFixed.symm (0 : Fin 1))
    let fixedPath :=
      (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
    let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
      fixedAtom (fixedPresentations fixedAtom)
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    let originalRetained : Definition73FixedEdge data.incidence :=
      ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
    let z₁ := originalFixed firstFixed
    let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d Free freeState.1))
      let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫⁻ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
    let sharedPair := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      (freeState.1 ((freePresentations freeReaderAtom).bottomEdgeAtSlot 1),
        originalFixed originalRetained)
    let contactPair := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      match data.incidence.atomKind G with
      | .C => reversePair (sharedPair freeState)
      | .O => sharedPair freeState
    let readG := fun (freeState : Definition73AllEdgeRealAssociatedVariables d Free)
        (output : ℝ × (PhasePoint d × PhasePoint d)) =>
      (fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
        (definition73BottomSeed
          ((bottomPairChart d fixedPath (fixedPresentations fixedAtom) fixedShape).symm
            output.2)) (sharedPair freeState, output.1)
    let evaluation := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      if contact : ∃ time ∈ definition73IncomingTimes
          ((contactPair freeState).1.1 - (contactPair freeState).2.1)
          ((contactPair freeState).1.2 - (contactPair freeState).2.2),
          ‖(contactPair freeState).1.1 - (contactPair freeState).2.1 +
            time • ((contactPair freeState).1.2 - (contactPair freeState).2.2)‖ = epsilon then
        let time := contact.choose
        let output : ℝ × (PhasePoint d × PhasePoint d) :=
          match data.incidence.atomKind G with
          | .C => (-time, reversePair
              (definition73SerialOutput .C epsilon (time, reversePair (sharedPair freeState))))
          | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair freeState))
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, readG freeState output))
      else 0
    let seed := fun second : PhasePoint d =>
      definition73BottomSeed ((bottomSplit d Free).symm
        ((fun _ => z₁), fun _ : ComplementBottomEdge Free => second))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ freeState, H freeState
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)) =
      ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d, ∫⁻ v₂ : Velocity d,
        ENNReal.ofReal (-min (⟪z₁.2 - v₂, (omega : Velocity d)⟫_ℝ) 0) *
          evaluation ((freePresentations freeAtom).updateAllEdgePhaseTimeState
            (seed (z₁.1 + time • (z₁.2 - v₂) - epsilon • (omega : Velocity d), v₂))
            (definition73SerialOutput (Free.atomKind freeAtom) epsilon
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
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let freeReaderAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
    ⟨F, by simp⟩
  let oneFixed := actual_output_atomCount data wellFormed F G different exhaustive false
  let fixedAtom := fixedSchedule.atomAt (Fin.cast oneFixed.symm (0 : Fin 1))
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
    fixedAtom (fixedPresentations fixedAtom)
  let originalRetained : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    ∫⁻ fixedState,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  let sharedPair := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    (freeState.1 ((freePresentations freeReaderAtom).bottomEdgeAtSlot 1),
      originalFixed originalRetained)
  let contactPair := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    match data.incidence.atomKind G with
    | .C => reversePair (sharedPair freeState)
    | .O => sharedPair freeState
  let readG := fun (freeState : Definition73AllEdgeRealAssociatedVariables d Free)
      (output : ℝ × (PhasePoint d × PhasePoint d)) =>
    (fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
      (definition73BottomSeed
        ((bottomPairChart d fixedPath (fixedPresentations fixedAtom) fixedShape).symm
          output.2)) (sharedPair freeState, output.1)
  let evaluation := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    if contact : ∃ time ∈ definition73IncomingTimes
        ((contactPair freeState).1.1 - (contactPair freeState).2.1)
        ((contactPair freeState).1.2 - (contactPair freeState).2.2),
        ‖(contactPair freeState).1.1 - (contactPair freeState).2.1 +
          time • ((contactPair freeState).1.2 - (contactPair freeState).2.2)‖ = epsilon then
      let time := contact.choose
      let output : ℝ × (PhasePoint d × PhasePoint d) :=
        match data.incidence.atomKind G with
        | .C => (-time, reversePair
            (definition73SerialOutput .C epsilon (time, reversePair (sharedPair freeState))))
        | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair freeState))
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, readG freeState output))
    else 0
  have evaluation_eq (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      H freeState = evaluation freeState := by
    dsimp only [evaluation]
    split_ifs with contact
    · exact lintegral_actual_fixed_output_original_test_of_strictContact
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState hQ
        (time := contact.choose) contact.choose_spec.1 contact.choose_spec.2
    · exact lintegral_actual_fixed_output_original_test_eq_zero_of_no_contact
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState hQ
        contact
  have angular := lintegral_actual_fixed_boundary_normalized_angular data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hd he originalFixed hQ
  refine angular.trans ?_
  apply lintegral_congr
  intro time
  apply lintegral_congr
  intro omega
  apply lintegral_congr
  intro v₂
  exact congrArg
    (fun value : ℝ≥0∞ => ENNReal.ofReal
      (-min (⟪(originalFixed
        ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩).2 - v₂,
        (omega : Velocity d)⟫_ℝ) 0) * value)
    (evaluation_eq _)

end

end Boltzmann.Molecule.OrientedActualFixedBoundaryContactAngular
