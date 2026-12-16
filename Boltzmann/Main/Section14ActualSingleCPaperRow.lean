module

public import Boltzmann.Main.Section14ActualSingleCRegularExtension
public import Boltzmann.Main.Section14ActualPaperRowIntegrability
public import Boltzmann.HardSphere.Section5ActualSingleOrbitIntegrable
public import Boltzmann.Molecule.Section14PhysicalPrefactor
public import Boltzmann.Kinetic.Mass

/-!
# Signed root-set pairing for the original actual single-C paper row

The original singleton fixed-top chart and physical free shear turn the
paper root integral into the actual retained composition product. Signed
Fubini and its proved joint law retain the original complete input Q. The
joint source restricted by its original chronological domain and physical
root test pushes forward to ALL original bottom phases. The genuine none
isomorphism and layer-origin shear then read the same native whole input.

The one-C regular-extension theorem supplies the actual strict contact and
the genuine forward C root output. No fixed source slice, inverse physical
flow, Gaussian bound or conditional row-equality premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section14ActualSingleCPaperRow

open Classical MeasureTheory ProbabilityTheory Set Boltzmann.Molecule Boltzmann.HardSphere
open RetainedFixedTopDisintegration Section14ActualInputIntegrability
open Section14ActualSingleOOrbit Section5ActualAE.Topological
open Boltzmann.Estimates.Section14ActualFNativePaperStep
open Boltzmann.Main.Section14ActualSingleCRegularExtension
open scoped BigOperators ProbabilityTheory

noncomputable section

private def allMarked {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactF parameters ell 1) :
    Definition514MarkedExactFAtRoot parameters ell (Finset.Icc 1 1) where
  molecule := ⟨M.1, (definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1 M.1).mpr M.2⟩
  previousLabels := M.1.labels.labelSet
  previousLabels_subset := Finset.Subset.refl _

variable {parameters : Definition57Parameters} {ell : ℕ}
  (M : Definition57ExactF parameters ell 1) (two : 2 ≤ parameters.Lambda)
  (supported : M.1.data.IsFull ∧ M.1.data.incidence.linkCount = 0)
  (permutation : NonrootLinePermutation
    (definition514QNormalizedMarkedExactFAtRoot (allMarked M)).molecule.1)
  (atom : M.1.data.incidence.CAtom)

private abbrev presentation := actualSingleOOrbitPresentation M two supported permutation
private abbrev nativeData := (presentation M two supported permutation).markedNone.molecule.1.data
private def dataIso : MoleculeDataIso M.1.data (nativeData M two supported permutation) :=
  (presentation M two supported permutation).noneIso.dataIso
private abbrev root := (actualFNativePaperGeometry parameters ell).rooted M supported ⟨atom.1⟩
private abbrev boundary := M.1.section14RootBoundary
  (root M supported atom).uniqueRoot (root M supported atom).connected ⟨atom.1⟩
private abbrev rootEdge := (M.1.wellFormed.lineEndWellFormed.topEndOf
  (M.1.section14RootLine (root M supported atom).uniqueRoot)).1
private abbrev origin (tau : PositiveLayerWidth) : ℝ :=
  (((boundary M supported atom).data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)

private def retainedRoot : FixedTopEdge (boundary M supported atom).data.incidence := by
  let B := boundary M supported atom
  have top : B.data.incidence.IsTopEnd (rootEdge M supported atom) :=
    (M.1.section14RootBoundary_isEndOnSide_iff (root M supported atom).uniqueRoot
      (root M supported atom).connected ⟨atom.1⟩ .top _).mpr
        (M.1.wellFormed.lineEndWellFormed.topEndOf _).2
  have fixed : rootEdge M supported atom ∈ B.data.incidence.fixedEndEdges :=
    (B.data.incidence.mem_fixedEndEdges _).mpr
      ((M.1.section14RootBoundary_fixed_iff (root M supported atom).uniqueRoot
        (root M supported atom).connected ⟨atom.1⟩ _).mpr rfl)
  exact ⟨⟨rootEdge M supported atom, top⟩, fixed⟩

private theorem retainedRoot_unique (edge : FixedTopEdge (boundary M supported atom).data.incidence) :
    edge = retainedRoot M supported atom := by
  apply Subtype.ext
  apply Subtype.ext
  exact (M.1.section14RootBoundary_fixed_iff (root M supported atom).uniqueRoot
    (root M supported atom).connected ⟨atom.1⟩ _).mp
      (((boundary M supported atom).data.incidence.mem_fixedEndEdges _).mp edge.2)

private theorem physical_root_chart {d : ℕ} (clock : ℝ) :
    MeasurePreserving (fun phase : PhasePoint d =>
      fun _ : FixedTopEdge (boundary M supported atom).data.incidence => Kinetic.freeTransport (-clock) phase)
      volume volume ∧
    MeasurableEmbedding (fun phase : PhasePoint d =>
      fun _ : FixedTopEdge (boundary M supported atom).data.incidence => Kinetic.freeTransport (-clock) phase) := by
  let B := boundary M supported atom
  letI : Unique (FixedTopEdge B.data.incidence) :=
    { default := retainedRoot M supported atom
      uniq := retainedRoot_unique M supported atom }
  letI : Fintype (FixedTopEdge B.data.incidence) := Subtype.fintype _
  let chart := (MeasurableEquiv.funUnique (FixedTopEdge B.data.incidence) (PhasePoint d)).symm
  have preserving := (volume_preserving_funUnique (FixedTopEdge B.data.incidence) (PhasePoint d)).symm
    (MeasurableEquiv.funUnique (FixedTopEdge B.data.incidence) (PhasePoint d))
  have same : (Unique.fintype : Fintype (FixedTopEdge B.data.incidence)) = Subtype.fintype _ :=
    Subsingleton.elim _ _
  rw [same] at preserving
  exact ⟨preserving.comp (Kinetic.measurePreserving_freeTransport (-clock)),
    chart.measurableEmbedding.comp (Kinetic.freeTransportMeasurableEquiv (-clock)).measurableEmbedding⟩

private def configurationChart {source target : MoleculeData}
    (iso : MoleculeDataIso source target) (d : ℕ) :
    Configuration d target.incidence.lineCount ≃ᵐ Configuration d source.incidence.lineCount where
  toEquiv := iso.configurationEquiv d
  measurable_toFun := Measurable.of_eval (fun _ => measurable_pi_apply _)
  measurable_invFun := Measurable.of_eval (fun _ => measurable_pi_apply _)

private theorem signed_retained_root_test {d : ℕ} (data : MoleculeData)
    (schedule : data.incidence.Definition73AtomLinearization)
    (path : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixedRoot : FixedTopEdge data.incidence) (clock : ℝ)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ state in {state | Kinetic.freeTransport clock (fixedTopReader state fixedRoot) ∈ s},
      data.section14InputQ tau g state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫ fixed : FixedTopPhase d data.incidence,
        (if Kinetic.freeTransport clock (fixed fixedRoot) ∈ s then
          ∫ state, data.section14InputQ tau g state
            ∂retainedFixedTopKernel schedule path presentations epsilon fixed else 0) ∂volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (FixedTopPhase d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule path presentations epsilon
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let read : Definition73AllEdgeRealAssociatedVariables d data.incidence →
      FixedTopPhase d data.incidence × Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    fun state => (fixedTopReader state, state)
  let pairs : Set (FixedTopPhase d data.incidence × Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
    {pair | Kinetic.freeTransport clock (pair.1 fixedRoot) ∈ s}
  let test := pairs.indicator (fun pair => data.section14InputQ tau g pair.2)
  have hread : Measurable read := measurable_fixedTopReader.prodMk measurable_id
  have hpairs : MeasurableSet pairs := hs.preimage
    ((Kinetic.measurable_freeTransport clock).comp ((measurable_pi_apply fixedRoot).comp measurable_fst))
  have htest : Measurable test :=
    ((data.section14InputQ_measurable tau g gMeasurable).comp measurable_snd).indicator hpairs
  have jointL1 := integrable_section14InputQ_joint data schedule path presentations epsilon tau g
    gMeasurable gIntegrable
  have mappedL1 : Integrable (fun pair : FixedTopPhase d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence => data.section14InputQ tau g pair.2)
      (joint.map read) :=
    (integrable_map_measure
      (((data.section14InputQ_measurable tau g gMeasurable).comp measurable_snd).aestronglyMeasurable)
      hread.aemeasurable).mpr jointL1
  have law := joint_map_retainedFixedTop_eq_compProd schedule path presentations hd positive
  have testL1 : Integrable test ((volume : Measure (FixedTopPhase d data.incidence)) ⊗ₘ
      retainedFixedTopKernel schedule path presentations epsilon) := by
    have result := mappedL1.indicator hpairs
    rw [law] at result
    exact result
  have rootMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        Kinetic.freeTransport clock (fixedTopReader state fixedRoot) ∈ s} :=
    hpairs.preimage hread
  calc
    _ = ∫ state, test (read state) ∂joint := by
      rw [← integral_indicator rootMeasurable]
      rfl
    _ = ∫ pair, test pair ∂joint.map read :=
      (integral_map hread.aemeasurable htest.aestronglyMeasurable).symm
    _ = ∫ pair, test pair ∂((volume : Measure (FixedTopPhase d data.incidence)) ⊗ₘ
        retainedFixedTopKernel schedule path presentations epsilon) := by rw [law]
    _ = ∫ fixed, ∫ state, test (fixed, state)
        ∂retainedFixedTopKernel schedule path presentations epsilon fixed ∂volume :=
      Measure.integral_compProd testL1
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun fixed => by
      by_cases member : Kinetic.freeTransport clock (fixed fixedRoot) ∈ s
      · rw [ite_eq_left member]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun state =>
          Set.indicator_of_mem (show (fixed, state) ∈ pairs from member) _
      · rw [ite_eq_right member]
        calc
          _ = ∫ _state, (0 : ℝ)
              ∂retainedFixedTopKernel schedule path presentations epsilon fixed :=
            integral_congr_ae (Filter.Eventually.of_forall fun state =>
              Set.indicator_of_notMem (show (fixed, state) ∉ pairs from member) _)
          _ = 0 := integral_zero _ _)

private def bottomWeight {d : ℕ} (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d (boundary M supported atom).data.incidence) : ℝ :=
  ∏ edge : (boundary M supported atom).data.incidence.BottomEnd,
    g (Kinetic.freeTransport (origin M supported atom tau) (bottom edge))

private theorem bottomWeight_measurable {d : ℕ} (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ) (hg : Measurable g) :
    Measurable (bottomWeight M supported atom tau g) := by
  apply Finset.measurable_prod
  intro edge _
  exact hg.comp ((Kinetic.measurable_freeTransport (origin M supported atom tau)).comp (measurable_pi_apply edge))

private theorem bottomWeight_native {d : ℕ} (tau : PositiveLayerWidth)
    (g : PhasePoint d → ℝ)
    (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) :
    bottomWeight M supported atom tau g
        (actualSingleCNativeBottom M two supported permutation atom tau initial) =
      ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val) := by
  let B := boundary M supported atom
  let chart := definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    B.wellFormed.lineEndWellFormed (MoleculeDataIso.canonicalNormalizedLineLabeling B.data) d
  let oldInitial := (dataIso M two supported permutation).configurationEquiv d initial
  change (∏ edge : B.data.incidence.BottomEnd,
    g (Kinetic.freeTransport (origin M supported atom tau)
      (Kinetic.freeTransport (-(origin M supported atom tau)) (chart.symm oldInitial edge)))) = _
  simp only [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero]
  rw [← B.wellFormed.lineEndWellFormed.lineEquivBottomEnd.prod_comp]
  have sourceRead : (∏ line : B.data.incidence.Line,
      g (chart.symm oldInitial (B.wellFormed.lineEndWellFormed.lineEquivBottomEnd line))) =
      ∏ line : M.1.data.incidence.Line, g (oldInitial line.val) := by
    apply Finset.prod_congr rfl
    intro line _
    have coordinate := definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply
      B.wellFormed.lineEndWellFormed (MoleculeDataIso.canonicalNormalizedLineLabeling B.data) d
      (chart.symm oldInitial) line
    rw [chart.apply_symm_apply] at coordinate
    exact congrArg g coordinate.symm
  rw [sourceRead]
  apply Fintype.prod_equiv (dataIso M two supported permutation).incidenceIso.lineEquiv
  intro line
  apply congrArg g
  change (dataIso M two supported permutation).configurationEquiv d initial line.val = _
  rw [(dataIso M two supported permutation).configurationEquiv_apply,
    (dataIso M two supported permutation).lineFinEquiv_apply]
  exact congrArg (fun oldLine => initial ((dataIso M two supported permutation).incidenceIso.lineEquiv oldLine).val)
    (Identity.equivFin.symm_apply_apply line)

private theorem native_bottom_chart {d : ℕ} (tau : PositiveLayerWidth) :
    MeasurePreserving (actualSingleCNativeBottom M two supported permutation atom (d := d) tau)
      volume volume ∧
    MeasurableEmbedding (actualSingleCNativeBottom M two supported permutation atom (d := d) tau) := by
  let B := boundary M supported atom
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling B.data
  let chart := definition73BottomEndToNormalizedConfigurationMeasurableEquiv B.wellFormed.lineEndWellFormed labels d
  have preserving := (measurePreserving_definition73PhysicalInitialBottom (d := d)
    B.wellFormed.lineEndWellFormed labels (origin M supported atom tau)).comp
      (moleculeDataIso_configurationEquiv_measurePreserving (dataIso M two supported permutation) d)
  refine ⟨preserving, ?_⟩
  exact (definition73BottomClockOriginMeasurableEquiv (origin M supported atom tau)).measurableEmbedding.comp
    (chart.symm.measurableEmbedding.comp (configurationChart (dataIso M two supported permutation) d).measurableEmbedding)

private theorem indicator_apply_eq_ite {α : Type*} (s : Set α) (weight : α → ℝ)
    (point : α) (event : Prop) (value : ℝ)
    (membership : point ∈ s ↔ event) (weightRead : weight point = value) :
    s.indicator weight point = if event then value else 0 := by
  by_cases active : event
  · rw [Set.indicator_of_mem (membership.mpr active), ite_eq_left active]
    exact weightRead
  · rw [Set.indicator_of_notMem (fun member => active (membership.mp member)), ite_eq_right active]

private theorem original_joint_root_pairing {d : ℕ}
    (schedule : (boundary M supported atom).data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ) (hg : Measurable g)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s)
    (one : M.1.data.incidence.atomCount = 1) :
    (∫ state in {state | Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ))
        (state.1 (rootEdge M supported atom)) ∈ s},
      (boundary M supported atom).data.section14InputQ tau g state
        ∂schedule.definition73ScheduledRegularJointMeasure
          (boundary M supported atom).section14CanonicalPresentations epsilon) =
      ∫ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount,
        (if actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ∧
          actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s then
          ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val) else 0) ∂volume := by
  let B := boundary M supported atom
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) B.section14CanonicalPresentations epsilon
  let reader : Definition73AllEdgeRealAssociatedVariables d B.data.incidence →
      Definition73BottomEndPhaseConfiguration d B.data.incidence := fun state => definition73BottomEndPhaseRestriction state.1
  let rootTest : Set (Definition73AllEdgeRealAssociatedVariables d B.data.incidence) :=
    {state | Kinetic.freeTransport ((ell : ℝ) * (tau.1 : ℝ)) (state.1 (rootEdge M supported atom)) ∈ s}
  let states := actualSingleCRegularRootStateSet M supported atom tau s
  let bottoms := definition73RegularExtensionBottomSet B.section14CanonicalPresentations epsilon states
  let weight := bottomWeight M supported atom tau g
  have hrootTest : MeasurableSet rootTest := hs.preimage
    ((Kinetic.measurable_freeTransport ((ell : ℝ) * (tau.1 : ℝ))).comp
      ((measurable_pi_apply (rootEdge M supported atom)).comp measurable_fst))
  have hstates : MeasurableSet states :=
    ((measurableSet_definition73RealAssociatedTimeDomain B.data.layers tau).preimage measurable_snd).inter hrootTest
  have hreader : Measurable reader := measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  have hweight : Measurable weight := bottomWeight_measurable M supported atom tau g hg
  have hbottoms : MeasurableSet bottoms := schedule.measurableSet_definition73RegularExtensionBottomSet
    B.wellFormed.linePathWellFormed B.section14CanonicalPresentations epsilon states hstates
  have inputEq : rootTest.indicator (B.data.section14InputQ tau g) = states.indicator (weight ∘ reader) := by
    funext state
    by_cases inside : state.2 ∈ definition73RealAssociatedTimeDomain B.data.layers tau
    · by_cases rootMember : state ∈ rootTest
      · have member : state ∈ states := ⟨inside, rootMember⟩
        rw [Set.indicator_of_mem rootMember, Set.indicator_of_mem member]
        unfold MoleculeData.section14InputQ
        rw [ite_eq_left inside]
        rfl
      · have outside : state ∉ states := fun member => rootMember member.2
        rw [Set.indicator_of_notMem rootMember, Set.indicator_of_notMem outside]
    · have outside : state ∉ states := fun member => inside member.1
      rw [Set.indicator_of_notMem outside]
      by_cases rootMember : state ∈ rootTest
      · rw [Set.indicator_of_mem rootMember]
        simp only [MoleculeData.section14InputQ, ite_eq_right inside]
      · rw [Set.indicator_of_notMem rootMember]
  have law := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    B.wellFormed.linePathWellFormed B.section14CanonicalPresentations epsilon states hstates
  have bottomFintypeSame :
      (Fintype.ofFinite B.data.incidence.BottomEnd : Fintype B.data.incidence.BottomEnd) =
        Subtype.fintype B.data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [bottomFintypeSame] at law
  have nativeChart :
      MeasurePreserving
        (fun initial : Configuration d (nativeData M two supported permutation).incidence.lineCount =>
          (actualSingleCNativeBottom M two supported permutation atom tau initial :
            Definition73BottomEndPhaseConfiguration d B.data.incidence))
        (volume : Measure (Configuration d (nativeData M two supported permutation).incidence.lineCount))
        (volume : Measure (Definition73BottomEndPhaseConfiguration d B.data.incidence)) ∧
      MeasurableEmbedding
        (fun initial : Configuration d (nativeData M two supported permutation).incidence.lineCount =>
          (actualSingleCNativeBottom M two supported permutation atom tau initial :
            Definition73BottomEndPhaseConfiguration d B.data.incidence)) :=
    native_bottom_chart M two supported permutation atom (d := d) tau
  calc
    _ = ∫ state, states.indicator (weight ∘ reader) state ∂joint := by
      rw [← integral_indicator hrootTest, inputEq]
    _ = ∫ state in states, weight (reader state) ∂joint := integral_indicator hstates
    _ = ∫ bottom, weight bottom ∂(joint.restrict states).map reader :=
      (integral_map hreader.aemeasurable hweight.aestronglyMeasurable).symm
    _ = ∫ bottom in bottoms, weight bottom ∂volume := by
      rw [law]
    _ = ∫ bottom, bottoms.indicator weight bottom ∂volume := (integral_indicator hbottoms).symm
    _ = ∫ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount,
        bottoms.indicator weight
        (actualSingleCNativeBottom M two supported permutation atom tau initial) ∂volume :=
      (nativeChart.1.integral_comp nativeChart.2 _).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall
      fun (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) =>
        indicator_apply_eq_ite bottoms weight
          (actualSingleCNativeBottom M two supported permutation atom tau initial)
          (actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ∧
            actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s)
          (∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val))
          (actualSingleC_regularExtension_iff M two supported permutation atom one epsilon tau initial s)
          (bottomWeight_native M two supported permutation atom tau g initial))
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall
      fun (initial : Configuration d (nativeData M two supported permutation).incidence.lineCount) => by
        by_cases active : actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ∧
          actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s
        · simp only [ite_eq_left active]
        · simp only [ite_eq_right active])

include atom in
private theorem singleC_sign (one : M.1.data.incidence.atomCount = 1) :
    (-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card = 1 := by
  have cardinal : Fintype.card M.1.data.incidence.Atom = 1 := by simpa only [Identity.card] using one
  obtain ⟨_chosen, unique⟩ := Fintype.card_eq_one_iff.mp cardinal
  have empty : M.1.data.incidence.overlapAtoms = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro other member
    have kind := (M.1.data.incidence.mem_overlapAtoms other).mp member
    rw [(unique other).trans (unique atom.1).symm, atom.2] at kind
    cases kind
  rw [empty, Finset.card_empty, pow_zero]

/-- Every measurable physical root set has the same original signed paper
pairing as the actual native strict-C source with the entire input tensor.
The original epsilon factor and positive one-C sign are retained. -/
theorem actualFNativePaperRow_singleC_setIntegral
    (one : M.1.data.incidence.atomCount = 1) {d : ℕ}
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (g : PhasePoint d → ℝ)
    (gMeasurable : Measurable g) (gIntegrable : Integrable g volume)
    (s : Set (PhasePoint d)) (hs : MeasurableSet s) :
    (∫ phase in s, actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g phase ∂volume) =
      associatedIntegralEpsilonFactor d M.1.data epsilon *
        ∫ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount,
          (if actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ∧
            actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s then
            ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val) else 0) ∂volume := by
  let B := boundary M supported atom
  let noParent : ∀ parent : B.data.incidence.Atom, ¬ B.data.incidence.Parent parent (root M supported atom).current :=
    fun parent relation => (root M supported atom).noParent parent
      ((M.1.section14RootBoundary_parent_iff (root M supported atom).uniqueRoot
        (root M supported atom).connected ⟨atom.1⟩ parent (root M supported atom).current).mp relation)
  let schedule := B.section14CanonicalLastSchedule (root M supported atom).current noParent
  let clock : ℝ := (ell : ℝ) * (tau.1 : ℝ)
  let marginal := fun fixed : FixedTopPhase d B.data.incidence =>
    ∫ state, B.data.section14InputQ tau g state
      ∂retainedFixedTopKernel schedule B.wellFormed.linePathWellFormed B.section14CanonicalPresentations epsilon fixed
  have prefactor : (-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d B.data.incidence epsilon =
        associatedIntegralEpsilonFactor d M.1.data epsilon := by
    rw [singleC_sign M atom one,
      M.1.section14RootBoundary_epsilonFactor (root M supported atom).uniqueRoot
        (root M supported atom).connected ⟨atom.1⟩ d epsilon, one_mul]
  have row : actualFNativePaperRow (actualFNativePaperGeometry parameters ell) M epsilon tau g =
      fun phase => associatedIntegralEpsilonFactor d M.1.data epsilon *
        marginal (fun _ => Kinetic.freeTransport (-clock) phase) := by
    funext phase
    unfold actualFNativePaperRow
    rw [dite_eq_left supported, dite_eq_left (show Nonempty M.1.data.incidence.Atom from ⟨atom.1⟩)]
    dsimp only
    change ((-1 : ℝ) ^ M.1.data.incidence.overlapAtoms.card *
      definition73AssociatedEpsilonFactor d B.data.incidence epsilon) *
        marginal (fun _ => Kinetic.freeTransport (-clock) phase) = _
    exact congrArg (fun factor : ℝ =>
      factor * marginal (fun _ => Kinetic.freeTransport (-clock) phase)) prefactor
  have chart := physical_root_chart M supported atom (d := d) clock
  have testIntegral := signed_retained_root_test B.data schedule B.wellFormed.linePathWellFormed
    B.section14CanonicalPresentations (retainedRoot M supported atom) clock hd positive tau g
    gMeasurable gIntegrable s hs
  have source := original_joint_root_pairing M two supported permutation atom schedule epsilon tau g gMeasurable s hs one
  have paired : (∫ phase in s, marginal (fun _ => Kinetic.freeTransport (-clock) phase) ∂volume) =
      ∫ initial : Configuration d (nativeData M two supported permutation).incidence.lineCount,
        (if actualSingleCNativeStrictContact M two supported permutation atom epsilon tau initial ∧
          actualSingleCNativeObservedRoot M two supported permutation atom epsilon tau initial ∈ s then
          ∏ line : (nativeData M two supported permutation).incidence.Line, g (initial line.val) else 0) ∂volume := by
    calc
      _ = ∫ phase, (if phase ∈ s then marginal (fun _ => Kinetic.freeTransport (-clock) phase) else 0) ∂volume := by
        rw [← integral_indicator hs]
        rfl
      _ = ∫ fixed : FixedTopPhase d B.data.incidence,
          (if Kinetic.freeTransport clock (fixed (retainedRoot M supported atom)) ∈ s then marginal fixed else 0) ∂volume := by
        have actual := chart.1.integral_comp chart.2
          (fun fixed : FixedTopPhase d B.data.incidence =>
            if Kinetic.freeTransport clock (fixed (retainedRoot M supported atom)) ∈ s then marginal fixed else 0)
        simpa only [← Kinetic.freeTransport_add, add_neg_cancel, Kinetic.freeTransport_zero] using actual
      _ = ∫ state in {state | Kinetic.freeTransport clock (fixedTopReader state (retainedRoot M supported atom)) ∈ s},
          B.data.section14InputQ tau g state ∂schedule.definition73ScheduledRegularJointMeasure
            B.section14CanonicalPresentations epsilon := testIntegral.symm
      _ = _ := source
  rw [row, integral_const_mul, paired]

end
end Boltzmann.Main.Section14ActualSingleCPaperRow
