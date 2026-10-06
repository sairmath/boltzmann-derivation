module

public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeGeometricEvent
public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJoint
public import Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussian
public import Boltzmann.Estimates.Section92ActualCoveredOriginalPlusSpatialBox

/-!
# The actual weighted Covered test supplies its same-frame C-three event

The original Definition 9.4 witnesses are selected before the state.
Their initial gain and owned links stay unchanged. In the geometric
branch, nonzero of the literal graph-masked weighted Covered restoration
produces its original chart support and leaf cell. Its actual expansion
transports to the SAME target state, so the original port witness applies
at the computed canonical component frame. No event, source alignment,
velocity cap or integral rate is supplied as an additional premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWeightedCanonicalThreeEvent

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open Section92ActualWordCanonicalThreeFrameReadback
open Section92ActualWordCanonicalThreeGeometricEvent Section92ActualCanonicalPrefixJoint
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree.P818 ActualODeletionContactReconstruction
open ActualODeletionPrefixClockBlock ActualNormalCNativeState
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

private theorem measurable_actual_weighted_original
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (_schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredWeightedGraphOriginalTest p hd two f0 finite output leaf no33B
      choices orientations theta beta) := by
  have graph : MeasurableSet
      {original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraph output leaf no33B choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  have originalTest : Measurable (coveredWeightedGraphOriginalTest p hd two f0 finite output
      leaf no33B choices orientations theta beta) :=
    ((Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
      p hd two f0 finite input beta q ell before highest).ite graph measurable_const).indicator
      (measurableSet_allEdgeCell output leaf)
  exact originalTest

private theorem measurable_actual_weighted_restored
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta) := by
  exact measurable_restoredObservable (output.word.trace leaf.1) schedule input.presentations
    p.epsilon (measurable_actual_weighted_original p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta q ell before highest)

private theorem actual_weighted_original_component_clock_support
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta state ≠ 0) :
    let R := actualComponentFreeRemainder output leaf no33B i
    let current := actualComponentState output leaf no33B i d state
    (∀ atom, current ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
    ∀ atom, current.2 atom ∈ Set.Ioo
      ((((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
        (input.tau.1 : ℝ))
      (((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
        (input.tau.1 : ℝ)) := by
  have testMeasurable := measurable_actual_weighted_original p hd two f0 finite output leaf
    no33B choices orientations schedule theta beta q ell before highest
  have mask := weighted_original_graph_test_eq_masked p hd two f0 finite output leaf no33B
    choices orientations theta beta
  rw [mask] at testMeasurable
  unfold coveredWeightedGraphRestoredTest at nonzero
  rw [mask] at nonzero
  have facts := ActualWordRestoredCanonicalClockSupport.restored_masked_payload_actual_clock_support
    output leaf no33B i schedule
    (fun original =>
      if (parameterProjection (wordSpine output leaf no33B).2 d theta, original) ∈
          wordReadbackGraph output leaf no33B choices orientations input.presentations then
        ENNReal.ofReal (Section92ActualCoveredOriginalPlusSource.coveredPlusQ
          p hd two f0 finite input original) *
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
              ‖(original.1 edge).2‖ ^ 2)) else 0)
    state testMeasurable nonzero
  exact ⟨facts.2.2.2.1, facts.2.2.2.2.2⟩

/-- An actual Three leaves a strictly shorter later refined prefix. -/
theorem refined_three_suffix_shorter {M : RawIncidence}
    (select : ℕ → Bool) (mol : M.CutMolecule) :
    ∀ (k j : ℕ) (X : M.CutComponent), mol[j]? = some X → X.IsThree →
      (refinePlanFrom select (k + j + 1) (mol.drop (j + 1))).length <
        (refinePlanFrom select k mol).length := by
  induction mol with
  | nil =>
      intro k j X lookup _three
      simp at lookup
  | cons Y rest ih =>
      intro k j X lookup three
      cases j with
      | zero =>
          have same : Y = X := Option.some.inj lookup
          subst Y
          have positive : 0 < (refineComponent (select k) k X).length := by
            by_cases two : X.IsTwo <;> simp [refineComponent, two, three]
          change (refinePlanFrom select (k + 1) rest).length <
            (refineComponent (select k) k X ++ refinePlanFrom select (k + 1) rest).length
          rw [List.length_append]
          omega
      | succ j =>
          have nextLookup : rest[j]? = some X := by simpa using lookup
          have shorter := ih (k + 1) j X nextLookup three
          have sameIndex : k + (j + 1) + 1 = (k + 1) + j + 1 := by omega
          change (refinePlanFrom select (k + (j + 1) + 1) (rest.drop (j + 1))).length <
            (refineComponent (select k) k Y ++ refinePlanFrom select (k + 1) rest).length
          rw [sameIndex, List.length_append]
          omega

private theorem lift_event_indicator {X Y : Type*}
    (lift : (ℝ≥0∞ → Y → ℝ≥0∞) → ℝ≥0∞ → X → ℝ≥0∞)
    (Q : Y → ℝ≥0∞) (reader : Y → X) (event : Set X)
    (supported : ∀ original, Q original ≠ 0 → reader original ∈ event)
    (joint : ∀ H : ℝ≥0∞ → X → Y → ℝ≥0∞, ∀ scalar state,
      lift (fun b original => Q original * H b (reader original) original) scalar state =
        lift (fun b original => Q original * H b state original) scalar state)
    (zero : ∀ scalar state, lift (fun _ _ => 0) scalar state = 0)
    (H : ℝ≥0∞ → Y → ℝ≥0∞) (scalar : ℝ≥0∞) (state : X) :
    lift (fun b original => Q original * H b original) scalar state =
      event.indicator (fun current =>
        lift (fun b original => Q original * H b original) scalar current) state := by
  by_cases member : state ∈ event
  · rw [Set.indicator_of_mem member]
  · rw [Set.indicator_of_notMem member]
    have insert : (fun b original => Q original * H b original) =
        (fun b original => Q original *
          event.indicator (fun _ => H b original) (reader original)) := by
      funext b original
      by_cases nonzero : Q original = 0
      · rw [nonzero, zero_mul, zero_mul]
      · rw [Set.indicator_of_mem (supported original nonzero)]
    rw [insert, joint (fun b current original =>
      event.indicator (fun _ => H b original) current) scalar state]
    have outside : (fun b original => Q original *
        event.indicator (fun _ => H b original) state) = fun _ _ => 0 := by
      funext b original
      rw [Set.indicator_of_notMem member, mul_zero]
    rw [outside, zero]

/-- The original PLUS sector and all-original-edge cap restrict the SAME
restored source through its actual contact expansion. The scalar is kept. -/
def plusSectorCapTest
    (output : Output constants input) (leaf : Leaf output.word)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (V : ℝ)
    (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) : ℝ≥0∞ :=
  let original := prefixContactExpansion (output.word.trace leaf.1) input.presentations
    p.epsilon state
  if original ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∧
      ∀ edge, ‖(original.1 edge).2‖ ≤ V then H scalar state else 0

theorem measurable_plusSectorCapTest
    (output : Output constants input) (leaf : Leaf output.word)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (V : ℝ)
    (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (hH : Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence => H obs.1 obs.2)) :
    Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence => plusSectorCapTest p output leaf alpha V H obs.1 obs.2) := by
  have expansion : Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence => prefixContactExpansion (output.word.trace leaf.1)
        input.presentations p.epsilon obs.2) :=
    (measurable_prefixContactExpansion (output.word.trace leaf.1)
      input.presentations p.epsilon).comp measurable_snd
  have sector := (Section92ActualCoveredOriginalPlusSpatialBox.measurableSet_plusBottomCellSector
    input alpha).preimage expansion
  have cap : MeasurableSet {raw : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence | ∀ edge, ‖(raw.1 edge).2‖ ≤ V} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro edge
    exact measurableSet_le (by fun_prop) measurable_const
  exact hH.ite (sector.inter (cap.preimage expansion)) measurable_const

private theorem lift_product_support {A B : Type*}
    (lift : (ℝ≥0∞ → B → ℝ≥0∞) → ℝ≥0∞ → A → ℝ≥0∞)
    (Q : B → ℝ≥0∞) (reader : B → A)
    (joint : ∀ H : ℝ≥0∞ → A → B → ℝ≥0∞, ∀ scalar state,
      lift (fun b original => Q original * H b (reader original) original) scalar state =
        lift (fun b original => Q original * H b state original) scalar state)
    (zero : ∀ scalar state, lift (fun _ _ => 0) scalar state = 0)
    (H : ℝ≥0∞ → B → ℝ≥0∞) (P : A → Prop)
    (support : ∀ b original, Q original * H b original ≠ 0 → P (reader original))
    (scalar : ℝ≥0∞) (state : A)
    (nonzero : lift (fun b original => Q original * H b original) scalar state ≠ 0) :
    P state := by
  by_contra outside
  have inserted : (fun b original => Q original * H b original) =
      (fun b original => Q original * (if P (reader original) then H b original else 0)) := by
    funext b original
    by_cases member : P (reader original)
    · rw [ite_eq_left member]
    · rw [ite_eq_right member, mul_zero]
      by_contra nonzeroProduct
      exact member (support b original nonzeroProduct)
  have same := joint (fun b current original => if P current then H b original else 0)
    scalar state
  rw [← inserted] at same
  have vanish : lift (fun b original => Q original *
      (if P state then H b original else 0)) scalar state = 0 := by
    simpa only [ite_eq_right outside, mul_zero] using zero scalar state
  exact nonzero (same.trans vanish)

theorem actual_weighted_component_sector_box
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (s : (actualComponentFreeRemainder output leaf no33B i).data.incidence.Atom)
    (read : (actualComponentFreeRemainder output leaf no33B i).atom s = site) :
    let R := actualComponentFreeRemainder output leaf no33B i
    let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
    ∃ originalEdge : fixed.incidence.Edge → source.molecule.data.incidence.Edge,
      ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (V : ℝ), 0 ≤ V →
        ∀ state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence,
          coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
            choices orientations schedule theta beta state ≠ 0 →
          let original := prefixContactExpansion (output.word.trace leaf.1) input.presentations
            p.epsilon state
          original ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha →
          (∀ edge, ‖(original.1 edge).2‖ ≤ V) →
          let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s
            (actualComponentState output leaf no33B i d state)
          ∀ edge : fixed.incidence.Edge,
            ‖(child.1 edge).1 - latticePosition
              (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
                (source.molecule.data.incidence.lineOfEdge (originalEdge edge))))‖ ≤
              ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
                source.molecule.wellFormed.linePathWellFormed input.tau V
                (source.molecule.data.incidence.lineOfEdge (originalEdge edge)) ∧
            ‖(child.1 edge).2‖ ≤ V := by
  intro R fixed
  obtain ⟨s', read', _kind, _shape, originalEdge, boxes⟩ :=
    Section92ActualCoveredOriginalPlusSpatialBox.actual_c_three_original_plus_box
      output leaf no33B i X site lookup atoms three kind unselected
  have same : s' = s := R.atom.injective (read'.trans read.symm)
  subst s'
  refine ⟨originalEdge, ?_⟩
  intro alpha V nonnegativeV state nonzero original sector cap child edge
  obtain ⟨inside, _graph, transport⟩ :=
    Section92ActualCoveredRestoredWordGaussian.restored_coveredWeightedPlusPayload_nonzero_readback
      p hd two f0 finite input beta q ell before highest output leaf no33B
        choices orientations theta schedule state nonzero
  have box := boxes alpha V nonnegativeV original inside sector cap edge
  rw [transport] at box
  exact box.2

/-- The SAME weighted source has its original gain/link payment or its
actual canonical C-three port event. The fixed port and external free-child
port are chosen before every target state, and nonzero of the original
observable supplies all source membership and transport facts. -/
theorem restored_weighted_covered_c_three_sector_joint_event_or_original_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
                    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current,
                    lift (fun b original => restored original *
                      H b (actualComponentState output leaf no33B i d original) original) scalar current =
                    lift (fun b original => restored original * H b current original) scalar current) ∧
                (∀ F G, (∀ b original, F b original ≤ G b original) →
                  ∀ scalar current, lift F scalar current ≤ lift G scalar current) ∧
                (∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar current,
                  lift (fun b original => a * F b original) scalar current = a * lift F scalar current) ∧
                ∃ originalEdge : fixed.incidence.Edge → source.molecule.data.incidence.Edge,
                  (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
                    (V : ℝ), 0 ≤ V →
                    ∀ (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                        (output.word.target leaf.1).incidence → ℝ≥0∞) scalar current,
                      lift (fun b original => restored original *
                        plusSectorCapTest p output leaf alpha V H b original) scalar current ≠ 0 →
                      let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                      ∀ edge : fixed.incidence.Edge,
                        ‖(child.1 edge).1 - latticePosition
                          (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
                            (source.molecule.data.incidence.lineOfEdge (originalEdge edge))))‖ ≤
                          ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
                            source.molecule.wellFormed.linePathWellFormed input.tau V
                            (source.molecule.data.incidence.lineOfEdge (originalEdge edge)) ∧
                        ‖(child.1 edge).2‖ ≤ V) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current, lift (fun b original => restored original * H b original)
                    scalar current ≠ 0 →
                  (∀ atom, current ∈
                    (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
                      p.epsilon) ∧
                  ∀ atom, current.2 atom ∈ Set.Ioo
                    ((((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
                      (input.tau.1 : ℝ))
                    (((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
                      (input.tau.1 : ℝ))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => lift
                      (fun b original => restored original * H b original) obs.1 obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2) := by
  intro restored
  rcases actual_c_three_geometric_fixed_event_or_original_payment output leaf no33B i X site
      lookup atoms three kind unselected with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · right; right
    obtain ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external, ownsExternal, originalEvent⟩ := native
    refine ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external, ownsExternal, ?_⟩
    intro event
    have support : ∀ state, restored state ≠ 0 →
        actualComponentState output leaf no33B i d state ∈ event := by
      intro state nonzero
      obtain ⟨inside, _graph, transport⟩ :=
        Section92ActualCoveredRestoredWordGaussian.restored_coveredWeightedPlusPayload_nonzero_readback
          p hd two f0 finite input beta q ell before highest output leaf no33B
            choices orientations theta schedule state nonzero
      have transportChart : (output.word.trace leaf.1).stateTransport
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
              (prefixContactExpansion (output.word.trace leaf.1) input.presentations
                p.epsilon state))) = state := by
        rw [(definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).apply_symm_apply]
        exact transport
      have selected := originalEvent
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
          (prefixContactExpansion (output.word.trace leaf.1) input.presentations p.epsilon state))
        inside
      simpa only [event, Set.mem_ofPred_eq, transportChart] using selected
    refine ⟨support, ?_⟩
    let n := (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
      ((outputMolecule output.word leaf).drop (i + 1))).length
    have bound : n < (refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length := by
      simpa only [Nat.zero_add, refinePlan] using
        refined_three_suffix_shorter (normalThreeSelect output leaf)
          (outputMolecule output.word leaf) 0 i X lookup three
    obtain ⟨tailChoices, tailTheta, lift, factor, joint, zero, _regular, monotoneLift, finiteMul,
        measurableLift⟩ :=
      exists_covered_weighted_actual_prefix_joint_lift p hd two f0 finite output leaf no33B
        choices orientations schedule theta beta q ell before highest n (Or.inl bound)
    obtain ⟨originalEdge, originalBoxes⟩ := actual_weighted_component_sector_box
      p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
        choices orientations schedule theta beta q ell before highest s read
    refine ⟨tailChoices, tailTheta, lift, ?_, monotoneLift, finiteMul, originalEdge,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro H scalar current
      exact joint H scalar current
    · intro alpha V nonnegativeV H scalar current nonzero child edge
      let R := actualComponentFreeRemainder output leaf no33B i
      let P := fun (current : Definition73AllEdgeRealAssociatedVariables d
          R.data.incidence) =>
        ∀ edge : (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.Edge,
          let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
          ‖(child.1 edge).1 - latticePosition
            (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
              (source.molecule.data.incidence.lineOfEdge (originalEdge edge))))‖ ≤
            ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
              source.molecule.wellFormed.linePathWellFormed input.tau V
              (source.molecule.data.incidence.lineOfEdge (originalEdge edge)) ∧
          ‖(child.1 edge).2‖ ≤ V
      have supported : ∀ b original, restored original *
          plusSectorCapTest p output leaf alpha V H b original ≠ 0 →
          P (actualComponentState output leaf no33B i d original) := by
        intro b original productNonzero
        have sourceNonzero : restored original ≠ 0 := by
          intro zeroSource
          exact productNonzero (by rw [zeroSource, zero_mul])
        have mask : prefixContactExpansion (output.word.trace leaf.1) input.presentations
              p.epsilon original ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector
                input alpha ∧
            ∀ edge, ‖((prefixContactExpansion (output.word.trace leaf.1) input.presentations
              p.epsilon original).1 edge).2‖ ≤ V := by
          by_contra outside
          apply productNonzero
          simp only [plusSectorCapTest, ite_eq_right outside, mul_zero]
        exact originalBoxes alpha V nonnegativeV original sourceNonzero mask.1 mask.2
      exact (lift_product_support lift restored (actualComponentState output leaf no33B i d)
        joint zero (plusSectorCapTest p output leaf alpha V H) P supported scalar current nonzero) edge
    · intro H scalar current nonzero
      let clockSet : Set (Definition73AllEdgeRealAssociatedVariables d
          (actualComponentFreeRemainder output leaf no33B i).data.incidence) :=
        {current | (∀ atom, current ∈
            (ActualNativeFreeSpine.canonicalFamily
              (actualComponentFreeRemainder output leaf no33B i).wf atom).definition73RegularContactStateSet
                p.epsilon) ∧
          ∀ atom, current.2 atom ∈ Set.Ioo
            ((((source.molecule.data.layers.atomLayer
              ((output.word.trace leaf.1).retainedAtomEmbedding
                ((actualComponentFreeRemainder output leaf no33B i).atom atom))).val : ℝ) - 1) *
              (input.tau.1 : ℝ))
            (((source.molecule.data.layers.atomLayer
              ((output.word.trace leaf.1).retainedAtomEmbedding
                ((actualComponentFreeRemainder output leaf no33B i).atom atom))).val : ℝ) *
              (input.tau.1 : ℝ))}
      have supported : ∀ original, restored original ≠ 0 →
          actualComponentState output leaf no33B i d original ∈ clockSet := by
        intro original nonzero
        exact actual_weighted_original_component_clock_support p hd two f0 finite output leaf
          no33B i choices orientations schedule theta beta q ell before highest original nonzero
      have inserted := lift_event_indicator lift restored
        (actualComponentState output leaf no33B i d) clockSet supported joint zero H scalar current
      have member : current ∈ clockSet := by
        by_contra outside
        exact nonzero (inserted.trans (Set.indicator_of_notMem outside _))
      exact member
    · intro H hH
      have measurableQ := measurable_actual_weighted_restored p hd two f0 finite output leaf
        no33B choices orientations schedule theta beta q ell before highest
      exact measurableLift (fun b original => restored original * H b original)
        ((measurableQ.comp measurable_snd).mul hH)
    · intro H hH
      have measurableQ := measurable_actual_weighted_restored p hd two f0 finite output leaf
        no33B choices orientations schedule theta beta q ell before highest
      have sourceTest : Measurable (fun obs : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence =>
          restored obs.2 * H obs.1 obs.2) := (measurableQ.comp measurable_snd).mul hH
      have rawLift := measurableLift (fun b original => restored original * H b original) sourceTest
      have same : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (actualComponentFreeRemainder output leaf no33B i).data.incidence =>
          event.indicator (fun current =>
            lift (fun b original => restored original * H b original) obs.1 current) obs.2) =
          (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (actualComponentFreeRemainder output leaf no33B i).data.incidence =>
          lift (fun b original => restored original * H b original) obs.1 obs.2) := by
        funext obs
        exact (lift_event_indicator lift restored
          (actualComponentState output leaf no33B i d) event support joint zero H obs.1 obs.2).symm
      rw [same]
      exact rawLift
    · intro H
      refine (factor (fun b original => restored original * H b original)).trans ?_
      apply congrArg (unweighted (actualComponentSpine output leaf no33B i).2 tailChoices
        (actualComponentFreeRemainder output leaf no33B i).full d p.epsilon tailTheta)
      funext obs
      exact lift_event_indicator lift restored
        (actualComponentState output leaf no33B i d) event support joint zero H obs.1 obs.2

/-- The original sector interface is the projection of the SAME joint
payment packet. Its declarations and witnesses remain unchanged. -/
theorem restored_weighted_covered_c_three_sector_event_or_original_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                ∃ originalEdge : fixed.incidence.Edge → source.molecule.data.incidence.Edge,
                  (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
                    (V : ℝ), 0 ≤ V →
                    ∀ (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                        (output.word.target leaf.1).incidence → ℝ≥0∞) scalar current,
                      lift (fun b original => restored original *
                        plusSectorCapTest p output leaf alpha V H b original) scalar current ≠ 0 →
                      let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                      ∀ edge : fixed.incidence.Edge,
                        ‖(child.1 edge).1 - latticePosition
                          (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
                            (source.molecule.data.incidence.lineOfEdge (originalEdge edge))))‖ ≤
                          ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
                            source.molecule.wellFormed.linePathWellFormed input.tau V
                            (source.molecule.data.incidence.lineOfEdge (originalEdge edge)) ∧
                        ‖(child.1 edge).2‖ ≤ V) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current, lift (fun b original => restored original * H b original)
                    scalar current ≠ 0 →
                  (∀ atom, current ∈
                    (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
                      p.epsilon) ∧
                  ∀ atom, current.2 atom ∈ Set.Ioo
                    ((((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
                      (input.tau.1 : ℝ))
                    (((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
                      (input.tau.1 : ℝ))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => lift
                      (fun b original => restored original * H b original) obs.1 obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2) := by
  intro restored
  rcases restored_weighted_covered_c_three_sector_joint_event_or_original_payment
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, _joint, _mono, _finiteMul,
      originalEdge, boxSupport, clockSupport, rawMeasurableLift, measurableLift, sameJ⟩
    exact Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, originalEdge, boxSupport, clockSupport,
      rawMeasurableLift, measurableLift, sameJ⟩)

/-- The SAME weighted source has its original gain/link payment or its
actual canonical C-three port event. The fixed port and external free-child
port are chosen before every target state, and nonzero of the original
observable supplies all source membership and transport facts. -/
theorem restored_weighted_covered_c_three_supported_event_or_original_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current, lift (fun b original => restored original * H b original)
                    scalar current ≠ 0 →
                  (∀ atom, current ∈
                    (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
                      p.epsilon) ∧
                  ∀ atom, current.2 atom ∈ Set.Ioo
                    ((((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
                      (input.tau.1 : ℝ))
                    (((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
                      (input.tau.1 : ℝ))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2) := by
  intro restored
  rcases restored_weighted_covered_c_three_sector_event_or_original_payment
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, _originalEdge, _boxes,
      clocks, _rawMeasurable, measurableLift, sameJ⟩
    exact Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, clocks, measurableLift, sameJ⟩)

/-- The original fixed-event arity forgets only the same-lift physical clock support. -/
theorem restored_weighted_covered_c_three_fixed_event_or_original_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2) := by
  intro restored
  rcases restored_weighted_covered_c_three_supported_event_or_original_payment
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot,
      external, ownsExternal, support, tailChoices, tailTheta, lift, _clockSupport,
      measurableLift, sameJ⟩
    exact Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, measurableLift, sameJ⟩)

/-- The original public weighted event/J statement keeps its exact arity.
The strengthened producer supplies this same event, external witness and
same lift, with only its fixed-end provenance forgotten here. -/
theorem restored_weighted_covered_c_three_event_or_original_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2) := by
  intro restored
  rcases restored_weighted_covered_c_three_fixed_event_or_original_payment
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, _fixedPort, nativeSlot,
      external, ownsExternal, support, tailChoices, tailTheta, lift, measurableLift, sameJ⟩
    exact Or.inr (Or.inr ⟨s, read, kindR, shape, port, nativeSlot, external, ownsExternal,
      support, tailChoices, tailTheta, lift, measurableLift, sameJ⟩)


end
end Boltzmann.Estimates.Section92ActualCoveredWeightedCanonicalThreeEvent
