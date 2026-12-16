module

public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSource
public import Boltzmann.Estimates.Prop1217ActualNonweakTallyWeakProfile
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability

/-!
# Actual bounded-error nonweak tallies on the original weak-profile cells

The original physical datum is evaluated at a real original state. Its
actual O-prefix and literal lower-to-upper free band determine a measurable
weak-profile classifier on that SAME original state domain. Every encoded
part is retained, including empty parts. The actual four-port arity gives
32^bandAtoms cases, bounded by 32^originalAtoms through the real retained
atom embeddings.

The qualified set consists precisely of original regular-contact states
whose SAME prefix datum does not satisfy the genuine weak-branch inequality.
For every part meeting this set, select one such point and call 144 ONCE.
That real producer supplies the complete tally, its original history, its
reference B goodness and its SAME-T raw33A/Four numerical alternative.
158 transfers the real reference B exclusions to every point of the whole
original part. No point-to-tally existence factory or cell ND is assumed.

Only the unqualified profile parts are asserted measurable. This file does
not assert that the qualified intersections are measurable, or supply a
signed-Q law, an integral bound, a second tally, or the cut-target ND of 156.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents
open scoped BigOperators

noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
local instance (α : Sort*) : DecidableEq α := Classical.decEq α

/-- The classifier acts on the full original pre-O state carrier. Its
native band reader is the actual prefix followed by the actual free cut. -/
noncomputable def q1217InitialGainBoundedErrorNonweakProfileSplitting
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d) :
    Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
  let D := q1218_actual_prefix_splittingData trace originalD
  let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
  let native := q1217ActualWeakSplitting bandD
  { numCases := native.numCases
    subCase := fun state => native.subCase
      (q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)) }

private theorem nonweak_profile_prefix_physical_datum
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    {d : ℕ} (D : source.incidence.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    q1218_actual_prefix_splittingData trace (q1217PhysicalStateData D state) =
      q1217PhysicalStateData (q1218_actual_prefix_splittingData trace D)
        (trace.stateTransport state) := rfl

private theorem nonweak_profile_band_physical_datum
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (D : M.data.incidence.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :
    p1218_actual_output_splittingData N.data N.wellFormed A true
      (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData D state)) =
      q1217PhysicalStateData
        (p1218_actual_output_splittingData N.data N.wellFormed A true
          (q1218_actual_prefix_splittingData trace D))
        (q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)) := by
  rw [nonweak_profile_prefix_physical_datum]
  exact q1217_actual_output_physical_state_data N.data N.wellFormed A true
    (q1218_actual_prefix_splittingData trace D) (trace.stateTransport state)

private theorem nonweak_profile_band_atom_count_le
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) :
    (generalCutOutputData N.data N.wellFormed A true).incidence.atomCount ≤
      M.data.incidence.atomCount := by
  let band := generalCutOutputData N.data N.wellFormed A true
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let embedding : band.incidence.Atom → M.data.incidence.Atom :=
    fun atom => trace.retainedAtomEmbedding (atoms atom).val
  have injective : Function.Injective embedding := by
    intro first second same
    apply atoms.injective
    apply Subtype.ext
    exact trace.retainedAtomEmbedding.injective same
  have bound := Fintype.card_le_of_injective embedding injective
  simpa only [Identity.card] using bound

private theorem nonweak_profile_band_regular_contact
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (D : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (regular : ∀ atom, state ∈
      (presentations atom).definition73RegularContactStateSet D.eps) :
    ∀ atom, q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state) ∈
      ((generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
        atom).definition73RegularContactStateSet D.eps := by
  let prefixD := q1218_actual_prefix_splittingData trace D
  let inputD := q1217PhysicalStateData prefixD (trace.stateTransport state)
  let outputD := p1218_actual_output_splittingData N.data N.wellFormed A true inputD
  have prefixContact := q1218_actual_prefix_regularContact trace presentations D.eps state
    regular N.wellFormed.definition73AtomBranchPresentationFamily
  have inputContact : ∀ atom, ((fun edge => (inputD.x edge, inputD.v edge)), inputD.t) ∈
      (N.wellFormed.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
        inputD.eps := by
    simpa only [inputD, prefixD, q1217PhysicalStateData, q1218_actual_prefix_splittingData]
      using prefixContact
  have contact := q1217_actual_output_regularContact N.data N.wellFormed A true inputD
    N.wellFormed.definition73AtomBranchPresentationFamily inputContact
    (generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
  have literal : ((fun edge => (outputD.x edge, outputD.v edge)), outputD.t) =
      q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state) := rfl
  have epsilonEq : outputD.eps = D.eps := rfl
  change ∀ atom, ((fun edge => (outputD.x edge, outputD.v edge)), outputD.t) ∈
    ((generalCutOutputData_wellFormed N.data N.wellFormed A true).definition73AtomBranchPresentationFamily
      atom).definition73RegularContactStateSet outputD.eps
    at contact
  simpa only [literal, epsilonEq] using contact

private theorem nonweak_profile_band_B_reference_certificate
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (D : M.data.incidence.SplittingData d)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) :
    let band := generalCutOutputData N.data N.wellFormed A true;
    let sourceD := p1218_actual_output_splittingData N.data N.wellFormed A true
      (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData D state));
    let targetD := q1217PhysicalStateData
      (p1218_actual_output_splittingData N.data N.wellFormed A true
        (q1218_actual_prefix_splittingData trace D))
      (q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state));
    (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ T.steps →
      band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a : band.incidence.Atom, a ∈ sa.2 →
          ¬ band.incidence.definition1216WeaklyDegenerateAtom
            (q1217_actual_tally_splittingData sourceD T) a) ∧
        (∀ a : band.incidence.Atom, a ∈ sa.2 → ∀ b : band.incidence.Atom, b ∈ sa.2 →
          ¬ band.incidence.definition1216WeaklyDegeneratePair
            (q1217_actual_tally_splittingData sourceD T) a b)) →
    ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ T.steps →
      band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a : band.incidence.Atom, a ∈ sa.2 →
          ¬ band.incidence.definition1216WeaklyDegenerateAtom targetD a) ∧
        (∀ a : band.incidence.Atom, a ∈ sa.2 → ∀ b : band.incidence.Atom, b ∈ sa.2 →
          ¬ band.incidence.definition1216WeaklyDegeneratePair targetD a b) := by
  intro band sourceD targetD certificate sa inT shape
  have same : sourceD = targetD := nonweak_profile_band_physical_datum M N trace A D state
  have excluded := certificate sa inT shape
  change (∀ a : band.incidence.Atom, a ∈ sa.2 →
      ¬ band.incidence.definition1216WeaklyDegenerateAtom sourceD a) ∧
    (∀ a : band.incidence.Atom, a ∈ sa.2 → ∀ b : band.incidence.Atom, b ∈ sa.2 →
      ¬ band.incidence.definition1216WeaklyDegeneratePair sourceD a b) at excluded
  rw [same] at excluded
  exact excluded

private theorem nonweak_profile_classifier_data
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (originalContact : ∀ state, state ∈ qualified → ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet originalD.eps) :
    let band := generalCutOutputData N.data N.wellFormed A true;
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true;
    let _bandD := p1218_actual_output_splittingData N.data N.wellFormed A true
      (q1218_actual_prefix_splittingData trace originalD);
    let bandReader := fun state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence =>
      q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state);
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD;
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              originalD.eps) := by
  intro band bandWf bandD bandReader splitting
  obtain ⟨nativeMeasurable, nativeCost, nativeParts⟩ :=
    q1217_actual_weak_splitting_measurable_and_numCases band.incidence
      bandWf.atomsHaveTwoTopPorts bandWf.atomsHaveTwoBottomPorts bandD
  have readerMeasurable : Measurable bandReader :=
    (q1217_actual_output_state_measurable N.data N.wellFormed A true d).comp
      trace.measurable_stateTransport
  have splittingMeasurable : Measurable splitting.subCase :=
    nativeMeasurable.comp readerMeasurable
  have splittingCost : splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount := nativeCost
  have totalCost : splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount := by
    rw [splittingCost]
    exact Nat.pow_le_pow_right (by norm_num)
      (nonweak_profile_band_atom_count_le M N trace A)
  have originalParts (code : Fin splitting.numCases) :
      MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
        splitting.Part code state} :=
    (nativeParts code).preimage readerMeasurable
  have coverage (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
      (member : state ∈ qualified) : ∃! code : Fin splitting.numCases,
      state ∈ qualified ∧ splitting.Part code state := by
    refine ⟨splitting.subCase state, ⟨member, rfl⟩, ?_⟩
    intro code part
    exact part.2.symm
  have bandContact (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
      (member : state ∈ qualified) : ∀ atom : band.incidence.Atom,
      bandReader state ∈
        (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
          originalD.eps :=
    nonweak_profile_band_regular_contact M N trace A originalD presentations state (originalContact state member)
  exact ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact⟩

/-- Every profile part that meets the real qualified original physical
set has one reference and one genuine 144 complete tally. Its static
raw33A/Four certificate and literal operation are unchanged on the part;
158 proves all its B weak exclusions on the entire original part.
Regular contact is produced on the band for qualified points, not assumed
as a separate reference or native success premise. -/
theorem q1217_initialGain_bounded_error_nonweak_profile_tallies
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let D := q1218_actual_prefix_splittingData trace originalD
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
    let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet originalD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData originalD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              originalD.eps) ∧
      ∀ code : Fin splitting.numCases,
        qualified ∩ {state | splitting.Part code state} = ∅ ∨
        ∃ reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
          reference ∈ qualified ∧ splitting.Part code reference ∧
          ∃ (prefixRun : band.incidence.proposition1217Run)
              (tail complete : band.incidence.proposition1217Tally),
            prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
            complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
            complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
            (prefixRun.fourCount : ℝ) ≤ 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ prefixRun.steps →
              band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
              band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
            complete.fortyFourCount = 0 ∧
            let referenceD := q1217PhysicalStateData originalD reference
            let referencePrefixD := q1218_actual_prefix_splittingData trace referenceD
            let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true
              referencePrefixD
            let referenceActual := q1217_actual_tally_splittingData referenceBandD complete
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                band.incidence.IsGoodPiece sa.1 sa.2 referenceActual) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
                  complete.fourCount ∨
              (complete.fourCount : ℝ) ≤
                (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
                  upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) ∧
            referenceActual.eps = originalD.eps ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.t atom =
                reference.2 (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ atom : band.incidence.Atom,
              referenceActual.layer atom =
                originalD.layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
            (∀ edge : band.incidence.Edge, (referenceActual.x edge, referenceActual.v edge) =
              p1218_actual_output_phase_reader N.data N.wellFormed A true d
                (fun edge => (referencePrefixD.x edge, referencePrefixD.v edge)) edge) ∧
            (∀ port : band.incidence.Port,
              (referenceActual.x (band.incidence.portEdge port),
                referenceActual.v (band.incidence.portEdge port)) =
                reference.1 (M.data.incidence.portEdge
                  (q1218_actual_prefix_portEmbedding trace (ports port).val))) ∧
            referenceActual.initialLink = referenceBandD.initialLink ∧
            (∀ B C : Finset band.incidence.Atom, referenceActual.precedesCut B C ↔
              band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
            (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
              sa ∈ complete.steps → ∀ port : band.incidence.Port,
                referenceActual.freeEndOrBondIn sa.2 port ↔
                  band.incidence.portAtom port ∈ sa.2 ∧
                  (band.incidence.piecePortForm sa.1 sa.2 port = .bond ∨
                    band.incidence.piecePortForm sa.1 sa.2 port = .nonemptyEnd .free)) ∧
            (∀ (W : Type) (restriction : Set W),
              let tree := OperationTree.ofCuts band.incidence W (complete.steps.map Prod.snd) 0
              let branch := OperationTree.branchOfCuts band.incidence W (complete.steps.map Prod.snd) 0
              let state : OperationTree.State band.incidence W :=
                ⟨CutMolecule.optional (CutComponent.remainderOf band.incidence Finset.univ), restriction⟩
              tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
                branch.run state = ⟨q1217TallyComponents complete, restriction⟩) ∧
            (let physical := q1217_actual_tally_splittingData bandD complete;
              physical.eps = bandD.eps ∧ physical.x = bandD.x ∧ physical.v = bandD.v ∧
                physical.t = bandD.t ∧ physical.initialLink = bandD.initialLink ∧
                  physical.layer = bandD.layer) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ¬ band.incidence.definition1216WeaklyDegenerateAtom
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) a) ∧
                  (∀ a : band.incidence.Atom, a ∈ sa.2 →
                    ∀ b : band.incidence.Atom, b ∈ sa.2 →
                      ¬ band.incidence.definition1216WeaklyDegeneratePair
                        (q1217_actual_tally_splittingData
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b)) := by
  intro D Y originalV G A band bandWf atoms ports bandD bandReader splitting qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact⟩ :=
    nonweak_profile_classifier_data M N trace A originalD presentations qualified
      (fun _state inSet => inSet.1)
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact, ?_⟩
  intro code
  by_cases present : (qualified ∩ {state | splitting.Part code state}).Nonempty
  · obtain ⟨reference, qualifiedReference, referencePart⟩ := present
    have referenceContact : ∀ atom : M.data.incidence.Atom,
        ((fun edge => ((q1217PhysicalStateData originalD reference).x edge,
          (q1217PhysicalStateData originalD reference).v edge)),
          (q1217PhysicalStateData originalD reference).t) ∈
        (presentations atom).definition73RegularContactStateSet
          (q1217PhysicalStateData originalD reference).eps := by
      simpa only [q1217PhysicalStateData] using qualifiedReference.1
    obtain ⟨prefixRun, tail, complete, prefixStart, tailStart, completeStart, steps, four,
      prefixFour, prefixShapes, no44, referenceGoodB, _referenceUnionGain, certificate,
      epsilon, clocks, layers, phases, portPhases, links, history, portHistory,
      operation, referenceNondegenerate⟩ :=
      q1217_initialGain_bounded_error_some_nonweak_physical_source M N gain member one trace
        budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo
        full reduction seven numericConstants thinConstants lowerLayer selected d
        (q1217PhysicalStateData originalD reference) presentations referenceContact
        cTwo cThree cFour threePower fourPower fivePower large qualifiedReference.2
    have referenceCertificate :=
      nonweak_profile_band_B_reference_certificate M N trace A originalD reference complete
        referenceNondegenerate
    obtain ⟨physicalReaders, wholeNativePart⟩ :=
      q1217_actual_nonweak_tally_B_certificate_on_part band.incidence bandWf.linePathWellFormed
        bandD complete code (bandReader reference) referencePart referenceCertificate
    refine Or.inr ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
      prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
      referenceGoodB, certificate, epsilon, clocks, layers, phases, ?_, links, history,
      portHistory, operation, physicalReaders, ?_⟩
    · intro port
      simpa only [q1217PhysicalStateData] using portPhases port
    · intro state statePart sa inT shape
      exact wholeNativePart (bandReader state) statePart sa inT shape
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp present)

end
end Boltzmann.HardSphere
