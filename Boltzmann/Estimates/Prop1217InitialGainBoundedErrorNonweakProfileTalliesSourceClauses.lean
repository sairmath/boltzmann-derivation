module

public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSource
public import Boltzmann.Estimates.Prop1217ActualNonweakTallyWeakProfile
public import Boltzmann.Estimates.Prop1217ActualOutputStateMeasurability
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTallies
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses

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
attribute [local instance] Classical.propDecidable Classical.decEq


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

/-- The whole-part B exclusions pay the literal all-33 inventory at
this point, with the same fixed tally and its actual physical history. -/
private theorem nonweak_profile_all_thirtyThree_credit
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (allB : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom D a) ∧
      (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair D a b)) :
    T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ≤
      T.steps.countP (fun sa => decide
        (M.IsGoodPiece sa.1 sa.2 D ∨ M.PieceIsThirtyThreeA sa.1 sa.2)) := by
  apply List.countP_mono_left
  intro sa entry pair
  have shape : M.PieceIsThirtyThree sa.1 sa.2 := of_decide_eq_true pair
  by_cases typeA : M.PieceIsThirtyThreeA sa.1 sa.2
  · exact decide_eq_true (Or.inr typeA)
  · have excluded := allB sa entry ⟨shape, typeA⟩
    have atomsEmpty : M.definition1216WeaklyDegenerateAtoms D sa.2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a member
      obtain ⟨inside, weak⟩ := definition1216_mem_weaklyDegenerateAtoms.mp member
      exact excluded.1 a inside weak
    have pairsEmpty : M.definition1216WeaklyDegeneratePairs D sa.2 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro pr member
      obtain ⟨⟨inside, _⟩, a, first, b, second, weak⟩ :=
        definition1216_mem_weaklyDegeneratePairs.mp member
      exact excluded.2 a (inside first) b (inside second) weak
    have noWeak : M.definition1216WeakDegeneracyCount D sa.2 = 0 := by
      unfold definition1216WeakDegeneracyCount
      simp only [atomsEmpty, pairsEmpty, Finset.card_empty, Nat.zero_add]
    exact decide_eq_true (Or.inl
      (p1218_lower_thirtyThreeB_isGoodPiece path acyclic regular noTwo top D noWeak
        (Finset.Subset.refl sa.2) ⟨shape, typeA⟩))

/-- Close the pointwise credit on an already supplied native tally and
its data family; no prefix or tally is chosen by this proof. -/
private theorem nonweak_profile_all_thirtyThree_gain_on_part
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    {d : ℕ} {W : Type} (D : W → M.SplittingData d) (T : M.proposition1217Tally)
    (part : W → Prop) {bound : ℝ}
    (staticGain : bound ≤ proposition1217Gain d
      (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2))) T.fourCount)
    (allB : ∀ state : W, part state → ∀ sa ∈ T.steps,
      M.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom (D state) a) ∧
        (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair (D state) a b)) :
    ∀ state : W, part state → bound ≤ proposition1217Gain d
      (T.steps.countP (fun sa => decide
        (M.IsGoodPiece sa.1 sa.2 (D state) ∨ M.PieceIsThirtyThreeA sa.1 sa.2)))
      T.fourCount := by
  intro state statePart
  have credit := nonweak_profile_all_thirtyThree_credit M path acyclic regular noTwo top
    (D state) T (allB state statePart)
  have weighted := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr credit)
    (show 0 ≤ upsilon d / 2 from div_nonneg (upsilon_pos d).le (by norm_num))
  unfold proposition1217Gain at staticGain ⊢
  linarith

/-- Pull back the native part certificate and its gain together, after
the datum, tally and reference have already been supplied. -/
private theorem nonweak_profile_native_part_pullback
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    {d : ℕ} {W : Type} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (code : Fin (q1217ActualWeakSplitting D).numCases)
    (reference : Definition73AllEdgeRealAssociatedVariables d M)
    (referencePart : (q1217ActualWeakSplitting D).Part code reference)
    (referenceCertificate : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom
        (q1217PhysicalStateData D reference) a) ∧
      (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair
        (q1217PhysicalStateData D reference) a b))
    (reader : W → Definition73AllEdgeRealAssociatedVariables d M) {bound : ℝ}
    (staticGain : bound ≤ proposition1217Gain d
      (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2))) T.fourCount) :
    (let physical := q1217_actual_tally_splittingData D T;
      physical.eps = D.eps ∧ physical.x = D.x ∧ physical.v = D.v ∧ physical.t = D.t ∧
        physical.initialLink = D.initialLink ∧ physical.layer = D.layer) ∧
    (∀ state : W, (q1217ActualWeakSplitting D).Part code (reader state) →
      ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) a) ∧
        (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) a b)) ∧
    (∀ state : W, (q1217ActualWeakSplitting D).Part code (reader state) →
      bound ≤ proposition1217Gain d
        (T.steps.countP (fun sa => decide
          (M.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) ∨
              M.PieceIsThirtyThreeA sa.1 sa.2))) T.fourCount) := by
  obtain ⟨physicalReaders, nativePart⟩ := q1217_actual_nonweak_tally_B_certificate_on_part
    M path D T code reference referencePart referenceCertificate
  have pulled : ∀ state : W, (q1217ActualWeakSplitting D).Part code (reader state) →
      ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) a) ∧
        (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) a b) := by
    intro state statePart
    exact nativePart (reader state) statePart
  have gain := nonweak_profile_all_thirtyThree_gain_on_part M path acyclic regular noTwo top
    (fun state : W => q1217_actual_tally_splittingData
      (q1217PhysicalStateData D (reader state)) T) T
    (fun state => (q1217ActualWeakSplitting D).Part code (reader state)) staticGain pulled
  exact ⟨physicalReaders, pulled, gain⟩

/-- The literal supplied physical packet, with its original carrier and readers.
This transparent type definition selects and executes nothing. -/
private def nonweak_profile_supplied_physical_packet
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (bound prefixFourBound certificateFourBound : ℝ) : Prop :=
  let band := generalCutOutputData N.data N.wellFormed A true
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
  let referencePrefixD := q1218_actual_prefix_splittingData trace
    (q1217PhysicalStateData originalD reference)
  let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true referencePrefixD
  ∃ (prefixRun : band.incidence.proposition1217Run)
      (tail complete : band.incidence.proposition1217Tally),
    prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
    complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
    complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
    (prefixRun.fourCount : ℝ) ≤ prefixFourBound ∧
    (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ prefixRun.steps →
      band.incidence.PieceIsTwo sa.1 sa.2 ∨ band.incidence.PieceIsThree sa.1 sa.2 ∨
      band.incidence.PieceIsFour sa.1 sa.2 ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
    complete.fortyFourCount = 0 ∧
    let actual := q1217_actual_tally_splittingData referenceBandD complete
    (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ complete.steps →
      band.incidence.PieceIsThirtyThreeB sa.1 sa.2 → band.incidence.IsGoodPiece sa.1 sa.2 actual) ∧
    bound ≤
      proposition1217Gain d
        (complete.steps.countP (fun sa => decide
          (band.incidence.IsGoodPiece sa.1 sa.2 actual ∨ band.incidence.PieceIsThirtyThreeA sa.1 sa.2)))
        complete.fourCount ∧
    bound ≤
      proposition1217Gain d
        (complete.steps.countP (fun sa => decide
          (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount ∧
    (bound ≤
        proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount complete.fourCount ∨
      (complete.fourCount : ℝ) ≤
        certificateFourBound) ∧
    actual.eps = (q1217PhysicalStateData originalD reference).eps ∧
    (∀ atom : band.incidence.Atom,
      actual.t atom = (q1217PhysicalStateData originalD reference).t (trace.retainedAtomEmbedding (atoms atom).val)) ∧
    (∀ atom : band.incidence.Atom,
      actual.layer atom = (q1217PhysicalStateData originalD reference).layer (trace.retainedAtomEmbedding (atoms atom).val)) ∧
    (∀ edge : band.incidence.Edge, (actual.x edge, actual.v edge) =
      p1218_actual_output_phase_reader N.data N.wellFormed A true d
        (fun edge => (referencePrefixD.x edge, referencePrefixD.v edge)) edge) ∧
    (∀ port : band.incidence.Port,
      (actual.x (band.incidence.portEdge port), actual.v (band.incidence.portEdge port)) =
      ((q1217PhysicalStateData originalD reference).x (M.data.incidence.portEdge
        (q1218_actual_prefix_portEmbedding trace (ports port).val)),
        (q1217PhysicalStateData originalD reference).v (M.data.incidence.portEdge
          (q1218_actual_prefix_portEmbedding trace (ports port).val)))) ∧
    actual.initialLink = referenceBandD.initialLink ∧
    (∀ B C : Finset band.incidence.Atom, actual.precedesCut B C ↔
      band.incidence.CutPrecedes (q1217StepsCutTree band.incidence complete.steps) B C) ∧
    (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom, sa ∈ complete.steps →
      ∀ port : band.incidence.Port, actual.freeEndOrBondIn sa.2 port ↔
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
    (∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
      sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a : band.incidence.Atom, a ∈ sa.2 →
          ¬ band.incidence.definition1216WeaklyDegenerateAtom actual a) ∧
        (∀ a : band.incidence.Atom, a ∈ sa.2 →
          ∀ b : band.incidence.Atom, b ∈ sa.2 →
            ¬ band.incidence.definition1216WeaklyDegeneratePair actual a b))

/-- The literal complete result type on the same original profile part.
Separating this type from its proof gives each its own default command boundary. -/
private def nonweak_profile_complete_packet_type
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).numCases)
    (bound prefixFourBound certificateFourBound : ℝ) : Prop :=
  let band := generalCutOutputData N.data N.wellFormed A true
  let _bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let ports := generalCutOutputPortEquiv N.data N.wellFormed A true
  let bandD := p1218_actual_output_splittingData N.data N.wellFormed A true
    (q1218_actual_prefix_splittingData trace originalD)
  let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
      Definition73AllEdgeRealAssociatedVariables d band.incidence :=
    fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
  let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
  ∃ (prefixRun : band.incidence.proposition1217Run)
      (tail complete : band.incidence.proposition1217Tally),
    prefixRun.start = Finset.univ ∧ tail.start = prefixRun.remaining ∧
    complete.start = Finset.univ ∧ complete.steps = prefixRun.steps ++ tail.steps ∧
    complete.fourCount = prefixRun.fourCount + tail.fourCount ∧
    (prefixRun.fourCount : ℝ) ≤ prefixFourBound ∧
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
    (bound ≤
      proposition1217Gain d
        (complete.steps.countP (fun sa => decide
          (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
            band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
    (bound ≤
      proposition1217Gain d
        (complete.steps.countP (fun sa => decide
          (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount) ∧
    (bound ≤
        proposition1217Gain d complete.toproposition1217Run.thirtyThreeACount
          complete.fourCount ∨
      (complete.fourCount : ℝ) ≤
        certificateFourBound) ∧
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
                  (q1217PhysicalStateData bandD (bandReader state)) complete) a b)) ∧
    (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
      splitting.Part code state →
      bound ≤
        proposition1217Gain d
          (complete.steps.countP (fun sa => decide
            (band.incidence.IsGoodPiece sa.1 sa.2
              (q1217_actual_tally_splittingData
                (q1217PhysicalStateData bandD (bandReader state)) complete) ∨
              band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount)

/-- Convert the already supplied reference B/static certificate into
exact readers and credit on the entire same part. No metadata packet or
physical source is selected or executed in this proof. -/
private theorem nonweak_profile_part_packet_from_reference
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    {d : ℕ} {W : Type} (D referenceD : M.SplittingData d) (T : M.proposition1217Tally)
    (code : Fin (q1217ActualWeakSplitting D).numCases)
    (reference : Definition73AllEdgeRealAssociatedVariables d M)
    (referencePart : (q1217ActualWeakSplitting D).Part code reference)
    (dataRead : referenceD = q1217PhysicalStateData D reference)
    (referenceNondegenerate : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom
        (q1217_actual_tally_splittingData referenceD T) a) ∧
      (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair
        (q1217_actual_tally_splittingData referenceD T) a b))
    (reader : W → Definition73AllEdgeRealAssociatedVariables d M) {bound : ℝ}
    (referenceStaticGain : bound ≤ proposition1217Gain d
      (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2))) T.fourCount) :
    (let physical := q1217_actual_tally_splittingData D T;
      physical.eps = D.eps ∧ physical.x = D.x ∧ physical.v = D.v ∧ physical.t = D.t ∧
        physical.initialLink = D.initialLink ∧ physical.layer = D.layer) ∧
    (∀ state : W, (q1217ActualWeakSplitting D).Part code (reader state) →
      ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) a) ∧
        (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) a b)) ∧
    (∀ state : W, (q1217ActualWeakSplitting D).Part code (reader state) →
      bound ≤ proposition1217Gain d
        (T.steps.countP (fun sa => decide
          (M.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) ∨
            M.PieceIsThirtyThreeA sa.1 sa.2))) T.fourCount) := by
  have referenceCertificate : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom
        (q1217PhysicalStateData D reference) a) ∧
      (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair
        (q1217PhysicalStateData D reference) a b) := by
    intro sa inT shape
    have excluded := referenceNondegenerate sa inT shape
    change (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom referenceD a) ∧
      (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair referenceD a b) at excluded
    rw [dataRead] at excluded
    exact excluded
  exact nonweak_profile_native_part_pullback M path acyclic regular noTwo top
    D T code reference referencePart referenceCertificate reader referenceStaticGain

private theorem nonweak_profile_complete_facts_extension
    {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16
      P17 P17' P18 P19 P20 P21 Native Physical WholeNative WholeGain : Prop}
    (facts : P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧
      P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17 ∧ P18 ∧ P19 ∧ P20 ∧ P21 ∧ Native)
    (readPort : P17 → P17')
    (onPart : P11 → Native → Physical ∧ WholeNative ∧ WholeGain) :
    P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 ∧ P6 ∧ P7 ∧ P8 ∧ P9 ∧ P10 ∧ P11 ∧
      P12 ∧ P13 ∧ P14 ∧ P15 ∧ P16 ∧ P17' ∧ P18 ∧ P19 ∧ P20 ∧ P21 ∧
      Physical ∧ WholeNative ∧ WholeGain := by
  rcases facts with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
    p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, native⟩
  rcases onPart p11 native with ⟨physical, wholeNative, wholeGain⟩
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
    p12, p13, p14, p15, p16, readPort p17, p18, p19, p20, p21,
    physical, wholeNative, wholeGain⟩


private theorem nonweak_profile_part_native_readback
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).numCases)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (part : (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).Part
      code state) :
    (q1217ActualWeakSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true
        (q1218_actual_prefix_splittingData trace originalD))).Part code
      (q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)) := by
  simpa only [q1217InitialGainBoundedErrorNonweakProfileSplitting, Splitting.Part] using part

private theorem nonweak_profile_part_packet_from_reference_typed
    (M : RawIncidence) (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    {d : ℕ} {W : Type} (D referenceD : M.SplittingData d) (T : M.proposition1217Tally)
    (code : Fin (q1217ActualWeakSplitting D).numCases)
    (reference : Definition73AllEdgeRealAssociatedVariables d M)
    (referencePart : (q1217ActualWeakSplitting D).Part code reference)
    (dataRead : referenceD = q1217PhysicalStateData D reference)
    (referenceNondegenerate : ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
      (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom
        (q1217_actual_tally_splittingData referenceD T) a) ∧
      (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair
        (q1217_actual_tally_splittingData referenceD T) a b))
    (reader : W → Definition73AllEdgeRealAssociatedVariables d M)
    (part : W → Prop)
    (partRead : ∀ state : W, part state →
      (q1217ActualWeakSplitting D).Part code (reader state)) {bound : ℝ}
    (referenceStaticGain : bound ≤ proposition1217Gain d
      (T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2))) T.fourCount) :
    (let physical := q1217_actual_tally_splittingData D T;
      physical.eps = D.eps ∧ physical.x = D.x ∧ physical.v = D.v ∧ physical.t = D.t ∧
        physical.initialLink = D.initialLink ∧ physical.layer = D.layer) ∧
    (∀ state : W, part state →
      ∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 →
        (∀ a ∈ sa.2, ¬ M.definition1216WeaklyDegenerateAtom
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) a) ∧
        (∀ a ∈ sa.2, ∀ b ∈ sa.2, ¬ M.definition1216WeaklyDegeneratePair
          (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) a b)) ∧
    (∀ state : W, part state →
      bound ≤ proposition1217Gain d
        (T.steps.countP (fun sa => decide
          (M.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217PhysicalStateData D (reader state)) T) ∨
            M.PieceIsThirtyThreeA sa.1 sa.2))) T.fourCount) := by
  have nativeFacts := nonweak_profile_part_packet_from_reference (W := W)
    M path acyclic regular noTwo top D referenceD T code reference referencePart
    dataRead referenceNondegenerate reader referenceStaticGain
  refine ⟨nativeFacts.1, ?_, ?_⟩
  · intro state statePart
    exact nativeFacts.2.1 state (partRead state statePart)
  · intro state statePart
    exact nativeFacts.2.2 state (partRead state statePart)

/-- Assemble the complete profile packet from its supplied physical program.
The reference, all cuts, the native tally and the scalar bounds are already
fixed; this proof neither selects nor executes a physical source. -/
private theorem nonweak_profile_complete_tally_packet
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data)
    (A : Finset N.data.incidence.Atom)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (originalD : M.data.incidence.SplittingData d)
    (reference : Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).numCases)
    (referencePart : (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD).Part
      code reference)
    {bound prefixFourBound certificateFourBound : ℝ}
    (packet : nonweak_profile_supplied_physical_packet M N trace A originalD reference
      bound prefixFourBound certificateFourBound) :
    nonweak_profile_complete_packet_type M N trace A originalD reference code
      bound prefixFourBound certificateFourBound := by
  unfold nonweak_profile_supplied_physical_packet at packet
  rcases packet with ⟨prefixRun, tail, complete, facts⟩
  unfold nonweak_profile_complete_packet_type
  intro band bandWf atoms ports bandD bandReader splitting
  have bandRegular : band.incidence.IsRegular :=
    GeneralCutOutputRegular.generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have bandNoTwo : band.incidence.NoTwoOvSegments :=
    p1218_actual_output_noTwoOvSegments N.data N.wellFormed noTwo A true
  let referenceBandD := p1218_actual_output_splittingData N.data N.wellFormed A true
    (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData originalD reference))
  have dataRead : referenceBandD = q1217PhysicalStateData bandD (bandReader reference) :=
    nonweak_profile_band_physical_datum M N trace A originalD reference
  refine ⟨prefixRun, tail, complete, ?_⟩
  apply nonweak_profile_complete_facts_extension facts
  · intro portPhases port
    simpa only [q1217PhysicalStateData] using portPhases port
  · intro referenceStaticGain referenceNondegenerate
    have nativeReferencePart :
        (q1217ActualWeakSplitting bandD).Part code (bandReader reference) :=
      nonweak_profile_part_native_readback M N trace A originalD code reference referencePart
    exact nonweak_profile_part_packet_from_reference_typed
      (W := Definition73AllEdgeRealAssociatedVariables d M.data.incidence)
      band.incidence bandWf.linePathWellFormed bandWf.parentAcyclic bandRegular bandNoTwo
      bandWf.atomsHaveTwoTopPorts bandD referenceBandD complete code (bandReader reference)
      nativeReferencePart dataRead referenceNondegenerate bandReader
      (fun state => splitting.Part code state)
      (fun state statePart =>
        nonweak_profile_part_native_readback M N trace A originalD code state statePart)
      referenceStaticGain

/-- Every profile part that meets the real qualified original physical
set has one reference and one genuine 144 complete tally. Its static
raw33A/Four certificate and literal operation are unchanged on the part;
158 proves all its B weak exclusions on the entire original part.
Regular contact is produced on the band for qualified points, not assumed
as a separate reference or native success premise. -/
theorem q1217_initialGain_nonweak_profile_static_thirtyThree_tallies_of_source_clauses_with_budget_layers
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (one : AtomLayer M.data.layers.bounds)
    (budgetLayers : Finset (AtomLayer M.data.layers.bounds))
    (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ budgetLayers,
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
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
                    band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount) ∧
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
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b)) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d
                  (complete.steps.countP (fun sa => decide
                    (band.incidence.IsGoodPiece sa.1 sa.2
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) ∨
                      band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) := by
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
    have physicalPacket :=
      q1217_initialGain_some_nonweak_static_thirtyThree_physical_source_of_source_clauses_with_budget_layers M N
        sourceLowest sourceClauseB sourceForests one budgetLayers trace
        budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo
        full reduction seven numericConstants thinConstants lowerLayer selected d
        (q1217PhysicalStateData originalD reference) presentations referenceContact
        cTwo cThree cFour threePower fourPower fivePower large qualifiedReference.2
    have wholePacket := nonweak_profile_complete_tally_packet M N trace A regular noTwo
      originalD reference code referencePart
      (bound := (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ))
      (prefixFourBound := 20 * K.cFive⁻¹ * (lower.rhoThird : ℝ))
      (certificateFourBound := (3 * cTwo⁻¹ + 3 * cThree⁻¹ + 40 * K.cFive⁻¹ +
        upsilon d ^ (2 : ℕ) / 1000000) * (lower.rhoThird : ℝ)) physicalPacket
    exact Or.inr ⟨reference, qualifiedReference, referencePart, wholePacket⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp present)

/-- Exact historical cutoff-budget head: apply the same once-produced core
with its original budget layer set; no prefix or tally is selected again. -/
theorem q1217_initialGain_nonweak_profile_static_thirtyThree_tallies_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
                    band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
            ((cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.PieceIsThirtyThree sa.1 sa.2))) complete.fourCount) ∧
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
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b)) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              (cFour⁻¹ - (d : ℝ) * (20 * K.cFive⁻¹)) * (lower.rhoThird : ℝ) ≤
                proposition1217Gain d
                  (complete.steps.countP (fun sa => decide
                    (band.incidence.IsGoodPiece sa.1 sa.2
                      (q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete) ∨
                      band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) := by
  exact q1217_initialGain_nonweak_profile_static_thirtyThree_tallies_of_source_clauses_with_budget_layers M N sourceLowest sourceClauseB sourceForests one
    (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) trace budget R empty cap ordered forests zero positive
    sel lower sameCutoff regular noTwo full reduction seven numericConstants thinConstants
    lowerLayer selected d originalD presentations cTwo cThree cFour
    threePower fourPower fivePower large

/-- Exact old natural head projects the same static tally once. -/
theorem q1217_initialGain_nonweak_profile_tallies_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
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
              proposition1217Gain d
                (complete.steps.countP (fun sa => decide
                  (band.incidence.IsGoodPiece sa.1 sa.2 referenceActual ∨
                    band.incidence.PieceIsThirtyThreeA sa.1 sa.2))) complete.fourCount) ∧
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
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact, tallies⟩ :=
    q1217_initialGain_nonweak_profile_static_thirtyThree_tallies_of_source_clauses M N
      sourceLowest sourceClauseB sourceForests one trace budget R empty cap ordered forests zero positive
      sel lower sameCutoff regular noTwo full reduction seven numericConstants thinConstants
      lowerLayer selected d originalD presentations cTwo cThree cFour threePower fourPower fivePower large
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact, ?_⟩
  intro code
  rcases tallies code with emptyCell | produced
  · exact Or.inl emptyCell
  · obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
      prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
      referenceGoodB, referenceUnionGain, _referenceStaticGain, certificate,
      epsilon, clocks, layers, phases, portPhases, links, history, portHistory,
      operation, physicalReaders, wholePart, _pointUnionGain⟩ := produced
    exact Or.inr ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
      prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
      referenceGoodB, referenceUnionGain, certificate, epsilon, clocks, layers, phases,
      portPhases, links, history, portHistory, operation, physicalReaders, wholePart⟩



end
end Boltzmann.HardSphere
