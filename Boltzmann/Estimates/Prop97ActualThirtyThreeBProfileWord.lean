module

public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeak
public import Boltzmann.Estimates.Prop97ActualNonweakProfileBandCompletedPhase
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamily
public import Boltzmann.Estimates.Prop1217ActualFreeWeakCount
public import Boltzmann.Estimates.Prop1217ActualRegularPhysicalEnvelope
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification
public import Boltzmann.Molecule.Cutting.Proposition1210
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
The same produced nonweak profile is refined and restaged on its original
carrier. Exact two-atom occurrences and literal physical count transport
supply lower nonweak certificates on its actual final word restriction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The literal free carrier of this same original closed band. -/
abbrev q97ActualNonweakProfileNative (N : LabeledMolecule)
    (A : Finset N.data.incidence.Atom) : MoleculeData :=
  generalCutOutputData N.data N.wellFormed A true

/-- The exact envelope/profile support used by the actual refiner. -/
def q97ActualNonweakProfileSupport (N : LabeledMolecule)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (tau : PositiveLayerWidth)
    (code : Fin (q1217ActualWeakSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true D)).numCases) :
    Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence) :=
  q1217RegularPhysicalEnvelope (q97ActualNonweakProfileNative N A)
    (generalCutOutputData_wellFormed N.data N.wellFormed A true) d D.eps tau ∩
      {state | (q1217ActualWeakSplitting
        (p1218_actual_output_splittingData N.data N.wellFormed A true D)).Part code state}

/-- The actual supplied tally is executed before the same selected refiner. -/
def q97ActualNonweakProfileProgram (N : LabeledMolecule)
    (A : Finset N.data.incidence.Atom) {d : ℕ}
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally)
    (tree : OperationTree (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence)) :
    OperationTree (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence) :=
  q1217RefinementTreeCompose
    (OperationTree.ofCuts (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence)
      (T.steps.map Prod.snd) 0) (fun _ => tree)

/-- Preserve every actual public refiner field, including corrected charges,
old corrected-good indices and exact large-piece occurrences. -/
def q97ActualNonweakProfileRefinerOutputs (N : LabeledMolecule)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (R : Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (gain : InitialGainSet (q97ActualNonweakProfileNative N A))
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally)
    (tree : OperationTree (q97ActualNonweakProfileNative N A).incidence
      (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence)) : Prop :=
  let F := q97ActualNonweakProfileNative N A
  let source := N.data
  let wf := N.wellFormed
  let nativeD := p1218_actual_output_splittingData source wf A true D
  let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, R, F.links, F.layers⟩
  ∀ branch : tree.Branch,
          branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
          (branch.run ⟨q1217TallyComponents T, R⟩).molecule.Sound ∧
          (branch.run ⟨q1217TallyComponents T, R⟩).restriction ⊆ R ∧
          MeasurableSet (branch.run ⟨q1217TallyComponents T, R⟩).restriction ∧
          (∀ Y ∈ (branch.run ⟨q1217TallyComponents T, R⟩).molecule, Y.IsElementary) ∧
          GoodnessContext.fourCount (branch.run ⟨q1217TallyComponents T, R⟩).molecule = T.fourCount ∧
          (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
            (q1217ActualRefinementChargedPositions gain ctx
              (branch.run ⟨q1217TallyComponents T, R⟩)).card ∧
          (let output := branch.run ⟨q1217TallyComponents T, R⟩
           let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
           let bad := q1217FinalBadIndices F gain outputCtx output.molecule
           let originalCell := (q1217ActualOutputState source wf A true d) ⁻¹' output.restriction
           ((∃ layer : AtomLayer source.layers.bounds,
            ∃ family : Finset (source.incidence.Atom × source.incidence.Atom),
              bad.card ≤ L * family.card ∧
              (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
                source.layers.atomLayer pr.1 = layer ∧ source.layers.atomLayer pr.2 = layer ∧
                source.incidence.PrimitivePair source.layers pr.1 pr.2 ∧
                source.incidence.ActualUniformStrongPairPorts D originalCell pr.1 pr.2 ∧
                ∀ z ∈ originalCell, source.incidence.definition124IsStronglyDegenerate source.layers
                  (q1217PhysicalStateData D z) pr.1 pr.2) ∧
              (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' →
                Disjoint (pairAtoms pr) (pairAtoms pr'))) ∧
           ∃ index : ℕ → ℕ, StrictMono index ∧ ∀ j Y,
             (q1217TallyComponents T)[j]? = some Y →
             InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
               ∃ Z, output.molecule[index j]? = some Z ∧
                 InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) ∧
           (∀ Y ∈ output.molecule, 2 ≤ Y.atoms.card → Y ∈ q1217TallyComponents T))

/-- Actual execution witnesses retained from the SAME once-refiner and
once-completed-phase calls. This record is produced, never an input success
condition; its actual branches expose their literal cut lists. -/
structure q97ActualNonweakProfileExecutionPacket (N : LabeledMolecule) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (tau : PositiveLayerWidth)
    (code : Fin (q1217ActualWeakSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true D)).numCases)
    (gain : InitialGainSet (q97ActualNonweakProfileNative N A))
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally)
    (phase : CutStaged d (.leaf N.data N.wellFormed)) (L : ℕ) where
  whole : T.start = Finset.univ
  refiner : OperationTree (q97ActualNonweakProfileNative N A).incidence
    (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence)
  refinerCases : refiner.subCases ≤ 8 ^ Fintype.card (q97ActualNonweakProfileNative N A).incidence.Atom
  refinerCertified : SplitCertified refiner
  refinerOutputs : q97ActualNonweakProfileRefinerOutputs N A D L
    (q97ActualNonweakProfileSupport N A D tau code) gain T refiner
  programCertified : SplitCertified (q97ActualNonweakProfileProgram N A T refiner)
  programLegal : ∀ native : (q97ActualNonweakProfileProgram N A T refiner).Branch,
    native.Legal
      ⟨CutMolecule.optional (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence Finset.univ),
        q97ActualNonweakProfileSupport N A D tau code⟩
  programRead : ∀ native : (q97ActualNonweakProfileProgram N A T refiner).Branch,
    ∃ refined : refiner.Branch,
      native.run
        ⟨CutMolecule.optional (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence Finset.univ),
          q97ActualNonweakProfileSupport N A D tau code⟩ =
        refined.run ⟨q1217TallyComponents T, q97ActualNonweakProfileSupport N A D tau code⟩
  fixedT : N.data.incidence.proposition1217Tally
  fixedStart : fixedT.start = Aᶜ
  fixedNoB : fixedT.thirtyThreeBCount = 0
  fixedNo44 : fixedT.fortyFourCount = 0
  fixedFour : fixedT.fourCount ≤ N.data.incidence.bondComponentNumber (thinR.atomsThinIoi upper) +
    (Finset.univ.filter (fun c : N.data.incidence.BondComponent Finset.univ =>
      (∀ a ∈ N.data.incidence.toyBondComponentAtoms Finset.univ c,
        N.data.incidence.degreeIn Finset.univ a = 4) ∧
      N.data.incidence.toyBondComponentAtoms Finset.univ c ⊆ Aᶜ)).card
  fixedShapes : ∀ sa ∈ fixedT.steps, N.data.incidence.PieceIsTwo sa.1 sa.2 ∨
    N.data.incidence.PieceIsThree sa.1 sa.2 ∨ N.data.incidence.PieceIsFour sa.1 sa.2 ∨
    N.data.incidence.PieceIsThirtyThreeA sa.1 sa.2
  phaseCases : (CutStaged.normalize phase).subCases =
    (q97ActualNonweakProfileProgram N A T refiner).subCases
  phaseCertified : SplitCertified (CutStaged.normalize phase)
  phaseRead : ∀ branch : (CutStaged.normalize phase).Branch,
    branch.Legal (initialState (d := d) N.data) ∧
    ∃ native : (q97ActualNonweakProfileProgram N A T refiner).Branch,
      native.Legal
        ⟨CutMolecule.optional (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence Finset.univ),
          q97ActualNonweakProfileSupport N A D tau code⟩ ∧
      Branch.cells branch =
        (q1217ActualOutputState N.data N.wellFormed A true d ∘
          definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full) ⁻¹' Branch.cells native ∧
      ∃ history : List (Finset (q97ActualNonweakProfileNative N A).incidence.Atom ×
        Finset (q97ActualNonweakProfileNative N A).incidence.Atom),
        (∀ sa ∈ history, sa.2 ⊆ sa.1 ∧ sa.2 ≠ ∅) ∧
        (native.run
          ⟨CutMolecule.optional (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence Finset.univ),
            q97ActualNonweakProfileSupport N A D tau code⟩).molecule =
          history.map (fun sa =>
            (CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence sa.1).piece sa.2) ∧
        (branch.run (initialState (d := d) N.data)).molecule =
          history.map (fun sa =>
            (CutComponent.remainderOf N.data.incidence
              (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N.data N.wellFormed A true)))).piece
              (sa.2.map (outputAtomEmbedding N.data N.wellFormed A true))) ++
            q1217TallyComponents fixedT

/-- The SAME execution together with the complete owner family of each
actual refined/profile branch. No second refiner or profile is selected. -/
structure q97ActualNonweakProfileExecutionPacketWithOwners
    (N : LabeledMolecule) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (tau : PositiveLayerWidth)
    (code : Fin (q1217ActualWeakSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true D)).numCases)
    (gain : InitialGainSet (q97ActualNonweakProfileNative N A))
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally)
    (phase : CutStaged d (.leaf N.data N.wellFormed)) (L : ℕ) where
  execution : q97ActualNonweakProfileExecutionPacket N full thinR upper A D tau code gain T phase L
  refinerOwners : ∀ branch : execution.refiner.Branch,
    q97ActualProfileOwnerFamily N.data N.wellFormed A D D.eps gain
      (branch.run ⟨q1217TallyComponents T, q97ActualNonweakProfileSupport N A D tau code⟩)

private theorem sameOriginal_envelope_measurable (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) (width : PositiveLayerWidth) :
    MeasurableSet (q1217RegularPhysicalEnvelope data wf d epsilon width) := by
  have contacts : MeasurableSet {state : Definition94Variables d data.incidence |
      ∀ atom, state ∈
        (wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (wf.definition73AtomBranchPresentationFamily atom).measurableSet_definition73RegularContactStateSet epsilon
  exact contacts.inter
    ((measurableSet_definition73RealAssociatedTimeDomain data.layers width).preimage measurable_snd)

private theorem sameOriginal_envelope_segment_constant (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) (width : PositiveLayerWidth) :
    data.incidence.SegmentConstant (q1217RegularPhysicalEnvelope data wf d epsilon width) := by
  intro state member first second same
  exact wf.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    wf.definition73AtomBranchPresentationFamily epsilon state member.1 same

private theorem sameOriginal_envelope_time_monotone (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) (width : PositiveLayerWidth) :
    TimeMonotone data.incidence (q1217RegularPhysicalEnvelope data wf d epsilon width) := by
  intro state member parent child relation
  exact (member.2.2 parent child relation).le


private def nativePiece {F : MoleculeData}
    (sa : Finset F.incidence.Atom × Finset F.incidence.Atom) :=
  (CutComponent.remainderOf F.incidence sa.1).piece sa.2

private def parentPiece (N : MoleculeData) (wf : N.WellFormed)
    (A : Finset N.incidence.Atom)
    (sa : Finset (generalCutOutputData N wf A true).incidence.Atom ×
      Finset (generalCutOutputData N wf A true).incidence.Atom) :=
  (CutComponent.remainderOf N.incidence
    (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N wf A true)))).piece
    (sa.2.map (outputAtomEmbedding N wf A true))

private theorem parent_thirtyThreeB_reflect
    (N : MoleculeData) (wf : N.WellFormed) (regular : N.incidence.IsRegular)
    (A : Finset N.incidence.Atom)
    (V B : Finset (generalCutOutputData N wf A true).incidence.Atom) (inside : B ⊆ V)
    (elementary : (nativePiece (F := generalCutOutputData N wf A true) (V, B)).IsElementary)
    (no44 : ¬ (nativePiece (F := generalCutOutputData N wf A true) (V, B)).IsFortyFour)
    (shape : (parentPiece N wf A (V, B)).IsThirtyThreeB) :
    (nativePiece (F := generalCutOutputData N wf A true) (V, B)).IsThirtyThreeB := by
  let F := generalCutOutputData N wf A true
  let atoms := generalCutOutputAtomEquiv N wf A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let D := A \ V.image decode
  let S := Finset.univ \ D
  let wfF := generalCutOutputData_wellFormed N wf A true
  have regularF := generalCutOutputData_isRegular N wf A regular true
  have injective : Function.Injective decode :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : F.incidence.Atom) : decode a ∈ A :=
    of_decide_eq_true (atoms a).property
  have state : (Finset.univ.filter fun a : F.incidence.Atom => decode a ∉ D) = V := by
    ext a
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have parentRead : parentPiece N wf A (V, B) =
      (CutComponent.remainderOf N.incidence S).piece (B.image decode) := by
    simp only [parentPiece, Finset.map_eq_image]; rfl
  have rawShape : N.incidence.PieceIsThirtyThreeB S (B.image decode) := by
    rw [parentRead] at shape
    exact (CutComponent.piece_remainderOf_isThirtyThreeB_iff N.incidence
      wf.linePathWellFormed wf.parentAcyclic regular S _).mp shape
  have rawElementary : F.incidence.PieceIsElementary V B :=
    by
      rcases elementary with two | three | four | pair | bad
      · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp two)
      · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp three))
      · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp four)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ((CutComponent.piece_remainderOf_isThirtyThree_iff F.incidence
            wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp pair))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ((CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
            wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mp bad))))
  have rawNo44 : ¬ F.incidence.PieceIsFortyFour V B := fun bad => no44
    ((CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
      wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mpr bad)
  have reflected := p1218_actual_free_thirtyThreeB_reflect N wf regular A D
    Finset.sdiff_subset B (by rwa [state])
    (by rwa [state]) (by rwa [state]) rawShape
  apply (CutComponent.piece_remainderOf_isThirtyThreeB_iff F.incidence
    wfF.linePathWellFormed wfF.parentAcyclic regularF V B).mpr
  rwa [state] at reflected

private theorem actual_region_weak_count_readback
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen N.incidence.Parent a c →
      Relation.TransGen N.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : N.incidence.SplittingData d)
    (point : Definition94Variables d N.incidence)
    (B : Finset (generalCutOutputData N wf A true).incidence.Atom) :
    (generalCutOutputData N wf A true).incidence.definition1216WeakDegeneracyCount
      (q1217PhysicalStateData (p1218_actual_output_splittingData N wf A true D)
        (q1217ActualOutputState N wf A true d point)) B =
      N.incidence.definition1216WeakDegeneracyCount (q1217PhysicalStateData D point)
        (B.map (outputAtomEmbedding N wf A true)) := by
  let atoms := generalCutOutputAtomEquiv N wf A true
  let decode := fun a : (generalCutOutputData N wf A true).incidence.Atom => (atoms a).val
  have injective : Function.Injective decode :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  have inside : B.image decode ⊆ A := by
    intro atom member
    obtain ⟨native, _inB, rfl⟩ := Finset.mem_image.mp member
    exact of_decide_eq_true (atoms native).property
  have region : (Finset.univ.filter fun a => decode a ∈ B.image decode) = B := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      injective.eq_iff, exists_eq_right]
  have count := q1217_actual_free_convex_weak_count_eq N wf A (B.image decode)
    inside convex (q1217PhysicalStateData D point)
  dsimp only at count
  rw [region, q1217_actual_output_physical_state_data] at count
  have decodeSame : decode = fun atom => outputAtomEmbedding N wf A true atom := by
    funext atom
    exact (outputAtomEmbedding_apply N wf A true atom).symm
  rw [decodeSame] at count
  simpa only [Finset.map_eq_image] using count

private theorem full_remainder_no_thirtyThreeB
    (N : MoleculeData) (wf : N.WellFormed) (full : N.IsFull) :
    ¬ (CutComponent.remainderOf N.incidence Finset.univ).IsThirtyThreeB := by
  intro shape
  have regular := N.incidence.isRegular_of_isFull full
  have raw : N.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
    have equal : (CutComponent.remainderOf N.incidence Finset.univ).piece Finset.univ =
        CutComponent.remainderOf N.incidence Finset.univ := by
      rfl
    rw [← equal] at shape
    exact (CutComponent.piece_remainderOf_isThirtyThreeB_iff N.incidence
      wf.linePathWellFormed wf.parentAcyclic regular Finset.univ Finset.univ).mp shape
  obtain ⟨m, _n, _different, _atoms, _bond, degree, _otherDegree⟩ := raw.1
  rw [N.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular (Finset.mem_univ m),
    N.incidence.p1210_degreeIn_univ_eq_four full wf.atomsHaveTwoTopPorts
      wf.atomsHaveTwoBottomPorts] at degree
  omega

private theorem compose_certified {M : RawIncidence} {V : Type} [MeasurableSpace V] :
    ∀ (tree : OperationTree M V) (next : tree.Branch → OperationTree M V),
      SplitCertified tree → (∀ branch, SplitCertified (next branch)) →
      SplitCertified (q1217RefinementTreeCompose tree next)
  | .leaf, _, _, certified => certified .leaf
  | .cut _ _ tree, next, certified, tails =>
      compose_certified tree (fun branch => next (.cut branch)) certified
        (fun branch => tails (.cut branch))
  | .split _ _ trees, next, certified, tails =>
      ⟨certified.1, certified.2.1, fun j =>
        compose_certified (trees j) (fun branch => next (.split j branch))
          (certified.2.2 j) (fun branch => tails (.split j branch))⟩

private theorem produced_profile_phase_lower_no_weak_with_execution
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
    (trace : ODeletionPrefix M.data N.data) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    (thinR : N.data.layers.Refinement) (empty : thinR.deleted = ∅)
    (ordered : ∀ a b, N.data.incidence.Parent a b →
      (thinR.thinLayer b).Le (thinR.thinLayer a))
    (lower upper : ThinLayer N.data.layers.bounds) (loHi : lower.Le upper)
    {d : ℕ} (originalD : M.data.incidence.SplittingData d) (tau : PositiveLayerWidth) :
    let D := q1218_actual_prefix_splittingData trace originalD
    let A := thinR.atomsThinIcc lower upper
    let F := generalCutOutputData N.data N.wellFormed A true
    let _wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let freeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    let reader := fun state : Definition94Variables d M.data.incidence =>
      q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    ∀ (code : Fin splitting.numCases) (T : F.incidence.proposition1217Tally)
      (_whole : T.start = Finset.univ) (_no44 : T.fortyFourCount = 0)
      (_weak : ∀ state : Definition94Variables d M.data.incidence,
        splitting.Part code state → ∀ sa ∈ T.steps,
        F.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        F.incidence.definition1216WeakDegeneracyCount
          (q1217_actual_tally_splittingData (q1217PhysicalStateData freeD (reader state)) T)
          sa.2 = 0),
    ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
      (CutStaged.normalize phase).subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      Nonempty (q97ActualNonweakProfileExecutionPacketWithOwners N full thinR upper A D tau code
        (q1217ActualOutputGain N.data N.wellFormed A
          (q1218ActualInitialGain trace gain) true) T phase parameters.L) ∧
      ∀ branch : (CutStaged.normalize phase).Branch,
        branch.Legal (initialState (d := d) N.data) ∧
        ∀ state : Definition94Variables d M.data.incidence,
          splitting.Part code state →
          ∀ X ∈ (branch.run (initialState (d := d) N.data)).molecule,
            X.IsThirtyThreeB →
            ∃ L : Finset N.data.incidence.Atom, X.atoms ⊆ L ∧
              N.data.incidence.definition1216WeakDegeneracyCount
                (q1217PhysicalStateData D (trace.stateTransport state)) L = 0 := by
  intro D A F wfF freeD splitting reader code T whole no44 weak
  have regular := N.data.incidence.isRegular_of_isFull full
  have forest : ∀ layer, N.data.ExactLayerClusterGraphIsForest N.wellFormed layer :=
    trace.exactLayerClusterGraphIsForest_allLayers_target
      sourceForests
  have lowest : N.data.layers.bounds.ellLo = 1 :=
    (congrArg LayerBounds.ellLo trace.bounds_eq).symm.trans sourceLowest
  have highest : N.data.layers.bounds.ellHi ≤ parameters.L := by
    rw [← congrArg LayerBounds.ellHi trace.bounds_eq]
    exact sourceLayerCap
  have convex := N.data.incidence.q1215_actual_thin_band_parent_convex thinR empty ordered lower upper
  let R : Set (Definition94Variables d F.incidence) :=
    q1217RegularPhysicalEnvelope F wfF d originalD.eps tau ∩
      {state | (q1217ActualWeakSplitting freeD).Part code state}
  let freeGain := q1217ActualOutputGain N.data N.wellFormed A
    (q1218ActualInitialGain trace gain) true
  have parts := q1217_actual_weak_splitting_measurable_and_numCases F.incidence
    wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts freeD
  have measurable : MeasurableSet R :=
    (sameOriginal_envelope_measurable F wfF d originalD.eps tau).inter (parts.2.2 code)
  have constant : F.incidence.SegmentConstant R := by
    intro state inside e f same
    exact sameOriginal_envelope_segment_constant F wfF d originalD.eps tau state inside.1 e f same
  have monotone : TimeMonotone F.incidence R := by
    intro state inside parent child relation
    exact sameOriginal_envelope_time_monotone F wfF d originalD.eps tau state inside.1 parent child relation
  obtain ⟨tree, cost, certified, ownerOutputs⟩ :=
    q1217_actual_free_uniform_dense_owned_pair_family_with_profile_owners N.data N.wellFormed
      regular full noTwo forest A convex D parameters.L lowest highest
      R measurable freeGain constant monotone T whole
  have outputs : q97ActualNonweakProfileRefinerOutputs N A D parameters.L R freeGain T tree := by
    intro branch
    obtain ⟨legal, sound, subset, measurableOutput, elementary, four, charge, packet⟩ :=
      ownerOutputs branch
    exact ⟨legal, sound, subset, measurableOutput, elementary, four, charge, packet.1⟩
  have ownerFamily : ∀ branch : tree.Branch,
      q97ActualProfileOwnerFamily N.data N.wellFormed A D D.eps freeGain
        (branch.run ⟨q1217TallyComponents T, R⟩) := by
    intro branch
    obtain ⟨_legal, _sound, _subset, _measurableOutput, _elementary, _four, _charge, packet⟩ :=
      ownerOutputs branch
    exact packet.2
  let tally := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
    (T.steps.map Prod.snd) 0
  let program := q1217RefinementTreeCompose tally (fun _ => tree)
  let initialFree : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), R⟩
  obtain ⟨cutting, tallyCost, tallyLegal, tallyRun⟩ :=
    q1217_actual_tally_operation (Definition94Variables d F.incidence) T R
  rw [whole] at tallyLegal tallyRun
  have designated (branch : tally.Branch) :
      branch = OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
        (T.steps.map Prod.snd) 0 :=
    (eq_cuttingBranch tally cutting branch).trans
      (eq_cuttingBranch tally cutting
        (OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
          (T.steps.map Prod.snd) 0)).symm
  have programCertified : SplitCertified program :=
    compose_certified tally (fun _ => tree)
      (splitCertified_of_isCuttingSequence tally cutting) (fun _ => certified)
  have programLegal : ∀ branch : program.Branch, branch.Legal initialFree := by
    intro branch
    obtain ⟨before, after, _same, legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => tree) branch initialFree
    rw [designated before] at legal
    exact legal.mpr ⟨tallyLegal, by rw [tallyRun]; exact (outputs after).1⟩
  have programReadAll : ∀ branch : program.Branch,
      ∃ refined : tree.Branch, branch.run initialFree =
        refined.run ⟨q1217TallyComponents T, R⟩ := by
    intro branch
    obtain ⟨before, after, same, _legal⟩ :=
      q1217_refinement_tree_compose_decode tally (fun _ => tree) branch initialFree
    rw [designated before, tallyRun] at same
    exact ⟨after, same⟩
  have programRead : ∀ branch : program.Branch,
      ∃ refined : tree.Branch, (branch.run initialFree).molecule =
        (refined.run ⟨q1217TallyComponents T, R⟩).molecule := by
    intro branch
    obtain ⟨refined, same⟩ := programReadAll branch
    exact ⟨refined, congrArg OperationTree.State.molecule same⟩
  obtain ⟨fixedT, fixedStart, fixedNoB, fixedNo44, fixedBudget, fixedShapes,
      phase, phaseCost, phaseCertified, phaseRead⟩ :=
    actual_nonweak_profile_band_completed_phase N.data N.wellFormed regular full noTwo
      thinR empty ordered lower upper loHi d R program programCertified programLegal
  refine ⟨phase, ?_, ?_, ?_⟩
  · rw [phaseCost]
    have bound := q1217_refinement_tree_compose_subCases tally (fun _ => tree)
      tree.subCases (fun _ => le_rfl)
    rw [tallyCost, one_mul] at bound
    exact bound.trans cost
  · let execution : q97ActualNonweakProfileExecutionPacket N full thinR upper A D tau code
        freeGain T phase parameters.L :=
      { whole := whole
        refiner := tree
        refinerCases := cost
        refinerCertified := certified
        refinerOutputs := outputs
        programCertified := programCertified
        programLegal := programLegal
        programRead := programReadAll
        fixedT := fixedT
        fixedStart := fixedStart
        fixedNoB := fixedNoB
        fixedNo44 := fixedNo44
        fixedFour := fixedBudget
        fixedShapes := fixedShapes
        phaseCases := phaseCost
        phaseCertified := phaseCertified
        phaseRead := phaseRead }
    exact ⟨⟨execution, ownerFamily⟩⟩
  · intro branch
    obtain ⟨legal, native, _nativeLegal, _cells, history, valid, nativeSame, parentSame⟩ := phaseRead branch
    refine ⟨legal, ?_⟩
    intro state statePart X atX shape
    rw [parentSame] at atX
    rcases List.mem_append.mp atX with inFree | inFixed
    · obtain ⟨sa, inHistory, rfl⟩ := List.mem_map.mp inFree
      have inNative : nativePiece (F := F) sa ∈ (native.run initialFree).molecule := by
        rw [nativeSame]
        exact List.mem_map.mpr ⟨sa, inHistory, rfl⟩
      obtain ⟨refined, outputSame⟩ := programRead native
      rw [outputSame] at inNative
      obtain ⟨_legal, _sound, _subset, _measurable, elementary, _four, _charge,
          _oldPacket, origins⟩ := outputs refined
      have nativeNo44 : ¬ (nativePiece (F := F) sa).IsFortyFour := by
        intro bad
        have size : 2 ≤ (nativePiece (F := F) sa).atoms.card := by
          obtain ⟨m, n, different, atoms, _bond, _degrees⟩ := bad
          rw [atoms, Finset.card_pair different]
        have original := origins _ inNative size
        obtain ⟨old, inT, equal⟩ := List.mem_map.mp original
        have raw : F.incidence.PieceIsFortyFour old.1 old.2 := by
          apply (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
            wfF.linePathWellFormed wfF.parentAcyclic
            (generalCutOutputData_isRegular N.data N.wellFormed A regular true) old.1 old.2).mp
          rw [equal]
          exact bad
        exact (List.countP_eq_zero.mp no44 old inT) (decide_eq_true raw)
      have nativeShape := parent_thirtyThreeB_reflect N.data N.wellFormed regular A
        sa.1 sa.2 (valid sa inHistory).1 (elementary _ inNative) nativeNo44 shape
      obtain ⟨m, n, different, atoms, _bond, _degrees⟩ := nativeShape.1
      have size : 2 ≤ (nativePiece (F := F) sa).atoms.card := by
        rw [atoms, Finset.card_pair different]
      have original := origins _ inNative size
      obtain ⟨old, inT, equal⟩ := List.mem_map.mp original
      have raw : F.incidence.PieceIsThirtyThreeB old.1 old.2 := by
        apply (CutComponent.piece_remainderOf_isThirtyThreeB_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic
          (generalCutOutputData_isRegular N.data N.wellFormed A regular true) old.1 old.2).mp
        rw [equal]
        exact nativeShape
      have nativeCount := weak state statePart old inT raw
      have sameAtoms : old.2 = sa.2 := congrArg CutComponent.atoms equal
      rw [sameAtoms] at nativeCount
      have stripped := (q1217_actual_tally_weak_readers
        (q1217PhysicalStateData freeD (reader state)) T sa.2).2.2
      have zero : F.incidence.definition1216WeakDegeneracyCount
          (q1217PhysicalStateData freeD (reader state)) sa.2 = 0 :=
        stripped.symm.trans nativeCount
      have originalZero := (actual_region_weak_count_readback N.data N.wellFormed A
        convex D (trace.stateTransport state) sa.2).symm.trans zero
      exact ⟨sa.2.map (outputAtomEmbedding N.data N.wellFormed A true),
        Finset.Subset.refl _, originalZero⟩
    · obtain ⟨sa, inT, equal⟩ := List.mem_map.mp inFixed
      have raw : N.data.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
        rw [← equal] at shape
        exact (CutComponent.piece_remainderOf_isThirtyThreeB_iff N.data.incidence
          N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular sa.1 sa.2).mp shape
      exact False.elim ((List.countP_eq_zero.mp fixedNoB sa inT) (decide_eq_true raw))

private def profileCellSplit {M : RawIncidence} (d : ℕ)
    (cell : Set (Definition73RealAssociatedVariables d M)) :
    OperationTree M (Definition73RealAssociatedVariables d M) :=
  .split 2 (fun side => if side = 0 then cell else cellᶜ) (fun _ => .leaf)

private theorem profileCellSplit_certified {M : RawIncidence} (d : ℕ)
    (cell : Set (Definition73RealAssociatedVariables d M)) (measurable : MeasurableSet cell) :
    SplitCertified (profileCellSplit d cell) := by
  refine ⟨?_, ?_, fun _ => True.intro⟩
  · intro state
    by_cases inside : state ∈ cell
    · refine ⟨0, by simpa only [ite_true] using inside, ?_⟩
      intro side member
      by_contra different
      have absent : state ∉ cell := by simpa only [ite_eq_right different, Set.mem_compl_iff] using member
      exact absent inside
    · refine ⟨1, by simpa using inside, ?_⟩
      intro side member
      have different : side ≠ 0 := by
        intro equal
        rw [equal] at member
        exact inside (by simpa only [ite_true] using member)
      apply Fin.ext
      have bound := side.isLt
      have nonzero : side.val ≠ 0 := fun equal => different (Fin.ext equal)
      omega
  · intro side
    by_cases equal : side = 0
    · simpa only [ite_eq_left equal] using measurable
    · simpa only [ite_eq_right equal] using measurable.compl

def actualNonweakProfileCellWord {M N : LabeledMolecule} (gain : InitialGainSet M.data) (d : ℕ)
    (trace : ODeletionPrefix M.data N.data)
    (cell : Set (Definition73RealAssociatedVariables d M.data.incidence))
    (measurable : MeasurableSet cell)
    (phase : CutStaged d (.leaf N.data N.wellFormed)) :
    Word (⟨M, gain⟩ : InitialGainMolecule) d where
  preSplit := profileCellSplit d cell
  preSplit_noCut := fun _ => True.intro
  preSplit_certified := profileCellSplit_certified d cell measurable
  target _ := N.data
  trace _ := trace
  tree branch := match branch with
    | .split side .leaf => if side = 0 then CutStaged.normalize phase else .leaf
  tree_certified branch := by
    cases branch with
    | split side rest =>
      cases rest
      by_cases equal : side = 0
      · simpa only [ite_eq_left equal] using CutStaged.splitCertified_normalize phase
      · simp only [ite_eq_right equal, SplitCertified]

private theorem profileCellWord_legal {M N : LabeledMolecule} (gain : InitialGainSet M.data) (d : ℕ)
    (trace : ODeletionPrefix M.data N.data)
    (cell : Set (Definition73RealAssociatedVariables d M.data.incidence))
    (measurable : MeasurableSet cell)
    (phase : CutStaged d (.leaf N.data N.wellFormed))
    (legal : ∀ branch : (CutStaged.normalize phase).Branch,
      branch.Legal (initialState (d := d) N.data))
    (leaf : Leaf (actualNonweakProfileCellWord gain d trace cell measurable phase)) :
    leaf.2.Legal (initialState ((actualNonweakProfileCellWord gain d trace cell measurable phase).target leaf.1)) := by
  obtain ⟨first, second⟩ := leaf
  cases first with
  | split side rest =>
    cases rest
    revert second
    change ∀ second : (if side = 0 then CutStaged.normalize phase else
      (.leaf : OperationTree N.data.incidence
        (Definition73RealAssociatedVariables d N.data.incidence))).Branch,
      second.Legal (initialState (d := d) N.data)
    have sideCases : side = 0 ∨ side = 1 := by
      have bound := side.isLt
      by_cases zero : side.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by omega))
    rcases sideCases with rfl | rfl
    · exact legal
    · intro second
      cases second
      exact True.intro

private theorem profileCellWord_lower_no_weak
    {M N : LabeledMolecule} {factorFamily : Family}
    (gain : InitialGainSet M.data) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (trace : ODeletionPrefix M.data N.data) (full : N.data.IsFull)
    (cell : Set (Definition73RealAssociatedVariables d M.data.incidence))
    (measurable : MeasurableSet cell)
    (phase : CutStaged d (.leaf N.data N.wellFormed))
    (readback : ∀ branch : (CutStaged.normalize phase).Branch,
      ∀ original ∈ cell,
      ∀ X ∈ (branch.run (initialState (d := d) N.data)).molecule,
        X.IsThirtyThreeB →
        ∃ L : Finset N.data.incidence.Atom, X.atoms ⊆ L ∧
          N.data.incidence.definition1216WeakDegeneracyCount
            (q1217PhysicalStateData (q1218_actual_prefix_splittingData trace originalD)
              (trace.stateTransport
                (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original))) L = 0) :
    let word := actualNonweakProfileCellWord gain d trace cell measurable phase
    ∀ leaf : Leaf word, ∀ X ∈ outputMolecule word leaf,
      X.IsThirtyThreeB →
      ∀ point ∈ (goodnessContext input word leaf).restriction,
        ∃ L : Finset (word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
          ∃ pointD : (word.target leaf.1).incidence.SplittingData d,
            pointD.eps = originalD.eps ∧
            (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
            (word.target leaf.1).incidence.definition1216WeakDegeneracyCount pointD L = 0 := by
  intro word leaf
  obtain ⟨first, second⟩ := leaf
  cases first with
  | split side rest =>
    cases rest
    revert second
    change ∀ second : (if side = 0 then CutStaged.normalize phase else
      (.leaf : OperationTree N.data.incidence
        (Definition73RealAssociatedVariables d N.data.incidence))).Branch, _
    have sideCases : side = 0 ∨ side = 1 := by
      have bound := side.isLt
      by_cases zero : side.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by omega))
    rcases sideCases with rfl | rfl
    · intro second X inOutput shape point inRestriction
      dsimp only [goodnessContext, originalCell, word, actualNonweakProfileCellWord,
        profileCellSplit, Branch.cells] at inRestriction
      obtain ⟨current, ⟨original, ⟨_support, inCell⟩, rfl⟩, rfl⟩ := inRestriction
      have selected : original ∈ cell := inCell.1.1
      have nativeMember : X ∈ (second.run (initialState (d := d) N.data)).molecule := inOutput
      obtain ⟨L, inside, zero⟩ := readback second original selected X nativeMember shape
      refine ⟨L, inside, q1217PhysicalStateData
        (q1218_actual_prefix_splittingData trace originalD)
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
            (trace.target_isFull input.full) (stageMap trace input.full original)),
        rfl, fun _ => rfl, rfl, ?_⟩
      dsimp only [word, actualNonweakProfileCellWord]
      simpa only [stageMap, MeasurableEquiv.apply_symm_apply] using zero
    · intro second
      cases second
      intro X inOutput shape _point _inRestriction
      change X ∈ CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ) at inOutput
      have same : X = CutComponent.remainderOf N.data.incidence Finset.univ := by
        unfold CutMolecule.optional at inOutput
        split_ifs at inOutput with empty
        · exact False.elim (List.not_mem_nil (a := X) inOutput)
        · exact List.mem_singleton.mp inOutput
      exact False.elim (full_remainder_no_thirtyThreeB N.data N.wellFormed full (same ▸ shape))

/-- Keep the original produced profile packet, refine its same tally once,
and construct its actual word with literal original support. Every final
33B in its goodness restriction has the same physical epsilon, all original
velocities and clocks, and a containing region with zero weak count. The
complementary profile-cell branch retains the full original target. This
source companion asserts no final gain estimate or full Output record. -/
theorem q97_actual_thirtyThreeB_profile_word_lower_no_weak_with_owners_of_source_clauses
    {parameters : MoleculeData.Definition320Parameters} {factorFamily : Family}
    (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (sourceLowest : M.data.layers.bounds.ellLo = 1)
    (sourceClauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (sourceForests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (sourceLayerCap : M.data.layers.bounds.ellHi ≤ parameters.L)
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
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) factorFamily d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let presentations := input.presentations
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
            (((∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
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
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b))) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  ∃ L : Finset band.incidence.Atom, sa.2 ⊆ L ∧
                    ∃ pointD : band.incidence.SplittingData d,
                      pointD = q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete ∧
                      pointD.eps = originalD.eps ∧
                      (∀ edge : band.incidence.Edge,
                        pointD.v edge = ((bandReader state).1 edge).2) ∧
                      pointD.t = (bandReader state).2 ∧
                      band.incidence.definition1216WeakDegeneracyCount pointD L = 0)) ∧
            (let profileCell : Set (Definition73RealAssociatedVariables d M.data.incidence) :=
               (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
                 {state | splitting.Part code state}
             ∃ cellMeasurable : MeasurableSet profileCell,
             ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
               (CutStaged.normalize phase).subCases ≤ 8 ^ Fintype.card band.incidence.Atom ∧
               Nonempty (q97ActualNonweakProfileExecutionPacketWithOwners N full R sel.zetaU A D input.tau code
                 (q1217ActualOutputGain N.data N.wellFormed A
                   (q1218ActualInitialGain trace gain) true) complete phase parameters.L) ∧
               let word := actualNonweakProfileCellWord gain d trace profileCell cellMeasurable phase
               (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
               ∀ leaf : Leaf word, ∀ X ∈ outputMolecule word leaf,
                 X.IsThirtyThreeB →
                 ∀ point ∈ (goodnessContext input word leaf).restriction,
                   ∃ L : Finset (word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
                     ∃ pointD : (word.target leaf.1).incidence.SplittingData d,
                       pointD.eps = originalD.eps ∧
                       (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
                       (word.target leaf.1).incidence.definition1216WeakDegeneracyCount pointD L = 0) := by
  intro _presentations D _Y _originalV _G A band _bandWf _atoms _ports _bandD _bandReader splitting _qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
      profileSources⟩ :=
    q97_actual_thirtyThreeB_profile_source_lower_no_weak_of_source_clauses M N
      sourceLowest sourceClauseB sourceForests one trace
      budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo
      full reduction seven numericConstants thinConstants lowerLayer selected d originalD
      input.presentations cTwo cThree cFour threePower fourPower fivePower large
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact, ?_⟩
  intro code
  rcases profileSources code with emptyCell | produced
  · exact Or.inl emptyCell
  · obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
        prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
        originalCertificate⟩ := produced
    refine Or.inr ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
      prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44, ?_⟩
    intro _referenceD _referencePrefixD _referenceBandD _referenceActual
    refine ⟨originalCertificate, ?_⟩
    intro profileCell
    have cellMeasurable : MeasurableSet profileCell :=
      (originalParts code).preimage
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).measurable
    have weak : ∀ state : Definition94Variables d M.data.incidence,
        splitting.Part code state → ∀ sa ∈ complete.steps,
        band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
        band.incidence.definition1216WeakDegeneracyCount
          (q1217_actual_tally_splittingData
            (q1217PhysicalStateData (p1218_actual_output_splittingData N.data N.wellFormed A true D)
              (q1217ActualOutputState N.data N.wellFormed A true d
                (trace.stateTransport state))) complete) sa.2 = 0 := by
      intro state statePart sa inT shape
      obtain ⟨L, inside, pointD, dataRead, _epsilon, _velocity, _clock, zero⟩ :=
        originalCertificate.2 state statePart sa inT shape
      rw [dataRead] at zero
      exact Nat.eq_zero_of_le_zero
        ((definition1216_weakDegeneracyCount_mono inside).trans zero.le)
    have loHi : lowerLayer.Le sel.zetaU :=
      ThinLayer.le_of_lt (lower.below lowerLayer selected)
    obtain ⟨phase, caseBound, execution, phaseRead⟩ := produced_profile_phase_lower_no_weak_with_execution
      M N gain sourceLowest sourceForests sourceLayerCap trace full noTwo R empty ordered lowerLayer sel.zetaU loHi
      originalD input.tau code complete completeStart no44 weak
    refine ⟨cellMeasurable, phase, caseBound, execution, ?_⟩
    intro word
    refine ⟨?_, ?_⟩
    · exact profileCellWord_legal gain d trace profileCell cellMeasurable phase
        (fun branch => (phaseRead branch).1)
    · apply profileCellWord_lower_no_weak gain originalD input trace full profileCell cellMeasurable phase
      intro branch original inCell X memberX shape
      exact (phaseRead branch).2
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original)
        inCell X memberX shape
/-- Exact legacy execution projection from the same natural owner-producing core. -/
theorem q97_actual_thirtyThreeB_profile_word_lower_no_weak_with_execution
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
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let presentations := input.presentations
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
            (((∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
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
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b))) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  ∃ L : Finset band.incidence.Atom, sa.2 ⊆ L ∧
                    ∃ pointD : band.incidence.SplittingData d,
                      pointD = q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete ∧
                      pointD.eps = originalD.eps ∧
                      (∀ edge : band.incidence.Edge,
                        pointD.v edge = ((bandReader state).1 edge).2) ∧
                      pointD.t = (bandReader state).2 ∧
                      band.incidence.definition1216WeakDegeneracyCount pointD L = 0)) ∧
            (let profileCell : Set (Definition73RealAssociatedVariables d M.data.incidence) :=
               (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
                 {state | splitting.Part code state}
             ∃ cellMeasurable : MeasurableSet profileCell,
             ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
               (CutStaged.normalize phase).subCases ≤ 8 ^ Fintype.card band.incidence.Atom ∧
               Nonempty (q97ActualNonweakProfileExecutionPacket N full R sel.zetaU A D input.tau code
                 (q1217ActualOutputGain N.data N.wellFormed A
                   (q1218ActualInitialGain trace gain) true) complete phase parameters.L) ∧
               let word := actualNonweakProfileCellWord gain d trace profileCell cellMeasurable phase
               (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
               ∀ leaf : Leaf word, ∀ X ∈ outputMolecule word leaf,
                 X.IsThirtyThreeB →
                 ∀ point ∈ (goodnessContext input word leaf).restriction,
                   ∃ L : Finset (word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
                     ∃ pointD : (word.target leaf.1).incidence.SplittingData d,
                       pointD.eps = originalD.eps ∧
                       (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
                       (word.target leaf.1).incidence.definition1216WeakDegeneracyCount pointD L = 0) := by
  intro _presentations _D _Y _originalV _G _A _band _bandWf _atoms _ports _bandD _bandReader _splitting _qualified
  obtain ⟨measurable, cases, cost, parts, coverage, contacts, profiles⟩ :=
    q97_actual_thirtyThreeB_profile_word_lower_no_weak_with_owners_of_source_clauses M N gain
      member.1.1 (fun layer => member.1.2.2.2.2.2.1 layer)
      (fun layer => member.1.2.2.2.2.2.2.1.1 layer)
      (by rw [member.1.2.1]; exact parameters.ell_le_L) one trace
      budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo
      full reduction seven numericConstants thinConstants lowerLayer selected d originalD
      input cTwo cThree cFour threePower fourPower fivePower large
  refine ⟨measurable, cases, cost, parts, coverage, contacts, ?_⟩
  intro code
  rcases profiles code with emptyCell | produced
  · exact Or.inl emptyCell
  · obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
        prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
        originalPacket⟩ := produced
    refine Or.inr ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
      prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44, ?_⟩
    intro _referenceD _referencePrefixD _referenceBandD _referenceActual
    rcases originalPacket with ⟨⟨⟨goodB, _unionGain, rest⟩, noWeak⟩, phasePacket⟩
    refine ⟨⟨⟨goodB, rest⟩, noWeak⟩, ?_⟩
    intro _profileCell
    obtain ⟨measurableCell, phase, bound, rich, wordPacket⟩ := phasePacket
    obtain ⟨rich⟩ := rich
    exact ⟨measurableCell, phase, bound, ⟨rich.execution⟩, wordPacket⟩

/-- Exact legacy projection from the same produced profile execution. -/
theorem q97_actual_thirtyThreeB_profile_word_lower_no_weak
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
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let presentations := input.presentations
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
            (((∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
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
                          (q1217PhysicalStateData bandD (bandReader state)) complete) a b))) ∧
            (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
              splitting.Part code state →
              ∀ sa : Finset band.incidence.Atom × Finset band.incidence.Atom,
                sa ∈ complete.steps → band.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
                  ∃ L : Finset band.incidence.Atom, sa.2 ⊆ L ∧
                    ∃ pointD : band.incidence.SplittingData d,
                      pointD = q1217_actual_tally_splittingData
                        (q1217PhysicalStateData bandD (bandReader state)) complete ∧
                      pointD.eps = originalD.eps ∧
                      (∀ edge : band.incidence.Edge,
                        pointD.v edge = ((bandReader state).1 edge).2) ∧
                      pointD.t = (bandReader state).2 ∧
                      band.incidence.definition1216WeakDegeneracyCount pointD L = 0)) ∧
            (let profileCell : Set (Definition73RealAssociatedVariables d M.data.incidence) :=
               (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
                 {state | splitting.Part code state}
             ∃ cellMeasurable : MeasurableSet profileCell,
             ∃ phase : CutStaged d (.leaf N.data N.wellFormed),
               (CutStaged.normalize phase).subCases ≤ 8 ^ Fintype.card band.incidence.Atom ∧
               let word := actualNonweakProfileCellWord gain d trace profileCell cellMeasurable phase
               (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
               ∀ leaf : Leaf word, ∀ X ∈ outputMolecule word leaf,
                 X.IsThirtyThreeB →
                 ∀ point ∈ (goodnessContext input word leaf).restriction,
                   ∃ L : Finset (word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
                     ∃ pointD : (word.target leaf.1).incidence.SplittingData d,
                       pointD.eps = originalD.eps ∧
                       (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
                       (word.target leaf.1).incidence.definition1216WeakDegeneracyCount pointD L = 0) := by
  intro _presentations _D _Y _originalV _G _A _band _bandWf _atoms _ports _bandD _bandReader _splitting _qualified
  obtain ⟨measurable, cases, cost, parts, coverage, contacts, profiles⟩ :=
    q97_actual_thirtyThreeB_profile_word_lower_no_weak_with_execution M N gain member one trace
      budget R empty cap ordered forests zero positive sel lower sameCutoff regular noTwo
      full reduction seven numericConstants thinConstants lowerLayer selected d originalD
      input cTwo cThree cFour threePower fourPower fivePower large
  refine ⟨measurable, cases, cost, parts, coverage, contacts, ?_⟩
  intro code
  rcases profiles code with emptyCell | produced
  · exact Or.inl emptyCell
  · obtain ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
        prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44,
        originalPacket⟩ := produced
    refine Or.inr ⟨reference, qualifiedReference, referencePart, prefixRun, tail, complete,
      prefixStart, tailStart, completeStart, steps, four, prefixFour, prefixShapes, no44, ?_⟩
    intro _referenceD _referencePrefixD _referenceBandD _referenceActual
    rcases originalPacket with ⟨originalCertificate, phasePacket⟩
    refine ⟨originalCertificate, ?_⟩
    intro _profileCell
    obtain ⟨measurableCell, phase, bound, _execution, wordPacket⟩ := phasePacket
    exact ⟨measurableCell, phase, bound, wordPacket⟩

/-- Reflect the same actual parent B component to its native recorded piece.
This geometry reader does not choose or execute a refiner. -/
theorem q97_actual_native_profile_parent_thirtyThreeB_reflect
    (N : MoleculeData) (wf : N.WellFormed) (regular : N.incidence.IsRegular)
    (A : Finset N.incidence.Atom)
    (V B : Finset (generalCutOutputData N wf A true).incidence.Atom) (inside : B ⊆ V)
    (elementary : ((CutComponent.remainderOf
      (generalCutOutputData N wf A true).incidence V).piece B).IsElementary)
    (no44 : ¬ ((CutComponent.remainderOf
      (generalCutOutputData N wf A true).incidence V).piece B).IsFortyFour)
    (shape : ((CutComponent.remainderOf N.incidence
      (Finset.univ \ (A \ V.map (outputAtomEmbedding N wf A true)))).piece
      (B.map (outputAtomEmbedding N wf A true))).IsThirtyThreeB) :
    ((CutComponent.remainderOf
      (generalCutOutputData N wf A true).incidence V).piece B).IsThirtyThreeB :=
  parent_thirtyThreeB_reflect N wf regular A V B inside elementary no44 shape

/-- Read the literal weak count on the same convex free-region atom image.
The datum is evaluated at the supplied actual point. -/
theorem q97_actual_native_profile_weak_count_readback
    (N : MoleculeData) (wf : N.WellFormed) (A : Finset N.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen N.incidence.Parent a c →
      Relation.TransGen N.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : N.incidence.SplittingData d)
    (point : Definition94Variables d N.incidence)
    (B : Finset (generalCutOutputData N wf A true).incidence.Atom) :
    (generalCutOutputData N wf A true).incidence.definition1216WeakDegeneracyCount
      (q1217PhysicalStateData (p1218_actual_output_splittingData N wf A true D)
        (q1217ActualOutputState N wf A true d point)) B =
      N.incidence.definition1216WeakDegeneracyCount (q1217PhysicalStateData D point)
        (B.map (outputAtomEmbedding N wf A true)) :=
  actual_region_weak_count_readback N wf A convex D point B


end
end Boltzmann.HardSphere
