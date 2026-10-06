module

public import Boltzmann.HardSphere.Section5SourcePieceOperators
public import Boltzmann.HardSphere.Section5SourcePieceRawFiberTransport

/-!
# Ordered original source-piece operators and the actual lifespan shears

Finite physical fibers justify the exact ordered transport algebra on
arbitrary real inputs. Each indicator is evaluated at its actual prefix
input. The original whole-support comparison then gives equation (5.92)
on one output conull set before all input densities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceOperatorComposition
open Classical Boltzmann.Molecule MeasureTheory Set
open Section5SourcePieceStages Section5SourcePieceOperators Section5RawFiberTransport
open Section5SourcePieceComposition
open scoped NNReal
noncomputable section

private def rawTransport {X : Type*} (flow : X → X) (support : Set X)
    (density : X → ℝ) (output : X) : ℝ :=
  ∑' initial : {initial // flow initial = output}, support.indicator density initial.1

private def compositionFiberEquiv {X : Type*} (first second : X → X) (output : X) :
    (Σ middle : {middle // second middle = output}, {initial // first initial = middle.1}) ≃
      {initial // second (first initial) = output} where
  toFun pair := ⟨pair.2.1, by rw [pair.2.2]; exact pair.1.2⟩
  invFun initial := ⟨⟨first initial.1, initial.2⟩, ⟨initial.1, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨middle, atOutput⟩, ⟨initial, atMiddle⟩⟩
    dsimp
    change first initial = middle at atMiddle
    subst middle
    rfl
  right_inv := fun _ => rfl

private theorem finite_composition_fiber {X : Type*} (first second : X → X)
    (finiteFirst : ∀ output, {initial | first initial = output}.Finite)
    (finiteSecond : ∀ output, {initial | second initial = output}.Finite) (output : X) :
    {initial | second (first initial) = output}.Finite := by
  letI : Fintype {middle // second middle = output} := (finiteSecond output).fintype
  letI : ∀ middle : {middle // second middle = output}, Fintype {initial // first initial = middle.1} :=
    fun middle => (finiteFirst middle.1).fintype
  letI : Finite {initial // second (first initial) = output} :=
    Finite.of_equiv _ (compositionFiberEquiv first second output)
  exact Set.finite_def.mpr ⟨Fintype.ofFinite {initial // second (first initial) = output}⟩

private theorem rawTransport_comp {X : Type*} (first second : X → X)
    (firstSupport secondSupport : Set X)
    (finiteFirst : ∀ output, {initial | first initial = output}.Finite)
    (finiteSecond : ∀ output, {initial | second initial = output}.Finite)
    (density : X → ℝ) (output : X) :
    rawTransport second secondSupport (rawTransport first firstSupport density) output =
      rawTransport (fun initial => second (first initial))
        (firstSupport ∩ first ⁻¹' secondSupport) density output := by
  letI : Fintype {middle // second middle = output} := (finiteSecond output).fintype
  letI : ∀ middle : {middle // second middle = output}, Fintype {initial // first initial = middle.1} :=
    fun middle => (finiteFirst middle.1).fintype
  let summand := fun pair : Σ middle : {middle // second middle = output}, {initial // first initial = middle.1} =>
    (firstSupport ∩ first ⁻¹' secondSupport).indicator density pair.2.1
  have summable : Summable summand := summable_of_hasFiniteSupport (Set.toFinite _)
  unfold rawTransport
  rw [← (compositionFiberEquiv first second output).tsum_eq
    (fun initial => (firstSupport ∩ first ⁻¹' secondSupport).indicator density initial.1)]
  change _ = ∑' pair, summand pair
  rw [summable.tsum_sigma' (fun _ => summable_of_hasFiniteSupport (Set.toFinite _))]
  apply tsum_congr
  intro middle
  by_cases supported : middle.1 ∈ secondSupport
  · rw [indicator_of_mem supported]
    apply tsum_congr
    intro initial
    change firstSupport.indicator density initial.1 =
      (firstSupport ∩ first ⁻¹' secondSupport).indicator density initial.1
    have pulled : first initial.1 ∈ secondSupport := by rw [initial.2]; exact supported
    simp only [indicator_apply, mem_inter_iff, mem_preimage, pulled, and_true]
  · rw [indicator_of_notMem supported]
    symm
    calc
      _ = ∑' _ : {initial // first initial = middle.1}, (0 : ℝ) := by
        apply tsum_congr
        intro initial
        apply indicator_of_notMem
        intro both
        apply supported
        rw [← initial.2]
        exact both.2
      _ = 0 := tsum_zero

private def flowPrefix {X : Type*} {total : ℕ} (flows : Fin total → X → X)
    (initialChart : X ≃ X) (count : ℕ) (bounded : count ≤ total) (initial : X) : X :=
  (List.ofFn (fun index : Fin count => flows ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)).foldl
    (fun phases flow => flow phases) (initialChart initial)

private def supportPrefix {X : Type*} {total : ℕ} (flows : Fin total → X → X)
    (supports : Fin total → Set X) (initialChart : X ≃ X) (count : ℕ) (bounded : count ≤ total) : Set X :=
  {initial | ∀ index : Fin count,
    flowPrefix flows initialChart index.1 (by omega) initial ∈
      supports ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩}

private def operatorPrefix {X : Type*} {total : ℕ} (flows : Fin total → X → X)
    (supports : Fin total → Set X) (count : ℕ) (bounded : count ≤ total)
    (density : X → ℝ) : X → ℝ :=
  (List.ofFn (fun index : Fin count => rawTransport
    (flows ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩)
    (supports ⟨index.1, Nat.lt_of_lt_of_le index.2 bounded⟩))).foldl
      (fun current operator => operator current) density

private theorem flowPrefix_step {X : Type*} {total : ℕ} (flows : Fin total → X → X)
    (initialChart : X ≃ X) (count : ℕ) (bounded : count < total) :
    flowPrefix flows initialChart (count + 1) (by omega) =
      fun initial => flows ⟨count, bounded⟩ (flowPrefix flows initialChart count bounded.le initial) := by
  funext initial
  unfold flowPrefix
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

private theorem supportPrefix_step {X : Type*} {total : ℕ} (flows : Fin total → X → X)
    (supports : Fin total → Set X) (initialChart : X ≃ X) (count : ℕ) (bounded : count < total) :
    supportPrefix flows supports initialChart (count + 1) (by omega) =
      supportPrefix flows supports initialChart count bounded.le ∩
        flowPrefix flows initialChart count bounded.le ⁻¹' supports ⟨count, bounded⟩ := by
  ext initial
  constructor
  · intro all
    exact ⟨fun index => all index.castSucc, all (Fin.last count)⟩
  · rintro ⟨previous, last⟩ index
    by_cases earlier : index.1 < count
    · exact previous ⟨index.1, earlier⟩
    · have equal : index = Fin.last count := Fin.ext (by change index.1 = count; omega)
      subst index
      exact last

private theorem finite_flowPrefix_fiber {X : Type*} {total : ℕ} (flows : Fin total → X → X)
    (finiteFlows : ∀ index output, {initial | flows index initial = output}.Finite)
    (initialChart : X ≃ X) (count : ℕ) (bounded : count ≤ total) (output : X) :
    {initial | flowPrefix flows initialChart count bounded initial = output}.Finite := by
  induction count generalizing output with
  | zero =>
    change {initial | initialChart initial = output}.Finite
    exact (finite_singleton output).preimage initialChart.injective.injOn
  | succ count ih =>
    rw [flowPrefix_step flows initialChart count (by omega)]
    exact finite_composition_fiber _ _ (ih (by omega)) (finiteFlows _) output

private theorem operatorPrefix_eq_rawTransport {X : Type*} {total : ℕ} (flows : Fin total → X → X)
    (supports : Fin total → Set X)
    (finiteFlows : ∀ index output, {initial | flows index initial = output}.Finite)
    (initialChart : X ≃ X) (count : ℕ) (bounded : count ≤ total)
    (density : X → ℝ) (output : X) :
    operatorPrefix flows supports count bounded density output =
      rawTransport (flowPrefix flows initialChart count bounded)
        (supportPrefix flows supports initialChart count bounded) (density ∘ initialChart) output := by
  induction count generalizing output with
  | zero =>
    change density output = ∑' initial : {initial // initialChart initial = output},
      (supportPrefix flows supports initialChart 0 (by omega)).indicator (density ∘ initialChart) initial.1
    have supportEq : supportPrefix flows supports initialChart 0 (by omega) = univ := by
      ext initial
      simp only [supportPrefix, mem_ofPred_eq, IsEmpty.forall_iff, mem_univ]
    rw [supportEq]
    simp only [indicator_univ, Function.comp_apply]
    symm
    rw [tsum_eq_single (⟨initialChart.symm output, initialChart.apply_symm_apply output⟩ :
      {initial // initialChart initial = output})]
    · rw [initialChart.apply_symm_apply]
    · intro other distinct
      exact False.elim (distinct (Subtype.ext (initialChart.injective
        (other.2.trans (initialChart.apply_symm_apply output).symm))))
  | succ count ih =>
    have operatorStep : operatorPrefix flows supports (count + 1) bounded density =
        rawTransport (flows ⟨count, by omega⟩) (supports ⟨count, by omega⟩)
          (operatorPrefix flows supports count (by omega) density) := by
      unfold operatorPrefix
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
      rfl
    rw [operatorStep, funext (ih (by omega))]
    rw [rawTransport_comp _ _ _ _ (finite_flowPrefix_fiber flows finiteFlows initialChart count (by omega))
      (finiteFlows ⟨count, by omega⟩)]
    rw [flowPrefix_step flows initialChart count (by omega), supportPrefix_step]

variable {parameters : Proposition325Parameters}
variable {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private def pieceAtIndex (index : Fin ell.1) : PositiveCumulantLayerIndex ell.1 :=
  ⟨index.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- The original unsigned mixed source-piece operators in increasing
physical layer order, acting on an arbitrary full-configuration density. -/
def equation592SourcePieceOperatorProduct
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ) :
    Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ :=
  (List.ofFn (fun index : Fin ell.1 => sourcePieceUnsignedOperator sequence (pieceAtIndex index)
    (deleted (pieceAtIndex index)) labels (originalLabels (pieceAtIndex index)) hd positive tau)).foldl
      (fun current operator => operator current) density

/-- Exact finite-fiber expansion of the actual ordered product. Every
original mixed piece indicator is evaluated on its genuine original T1 /
preceding-piece prefix input. No separability, integrability, fiber, or
summability premise is imposed on the arbitrary real density. -/
theorem sourcePieceUnsignedOperatorProduct_eq_rawFiber
    (sequence : Section15StructuralSequence parameters ell H)
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ)
    (output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) :
    let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
    let stage := equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
    equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau density output =
      ∑' initial : {initial // stage ell.1 le_rfl initial = output},
        {initial | ∀ piece, stage (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
          sourcePieceOriginalSupport sequence piece (deleted piece) labels (originalLabels piece) hd positive tau}.indicator
          (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)) initial.1 := by
  let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
  let flows := fun index : Fin ell.1 => sourcePieceAllOUpdate sequence (pieceAtIndex index)
    (deleted (pieceAtIndex index)) labels (pieceLabels (pieceAtIndex index)) hd positive tau
  let supports := fun index : Fin ell.1 => sourcePieceOriginalSupport sequence (pieceAtIndex index)
    (deleted (pieceAtIndex index)) labels (originalLabels (pieceAtIndex index)) hd positive tau
  let initialChart := (equation593InitialShearMeasurableEquiv (d := d) labels (tau.1 : ℝ)).toEquiv
  have finiteFlows : ∀ index output, {initial | flows index initial = output}.Finite :=
    fun index output => finite_fiber_sourcePieceAllOUpdate sequence (pieceAtIndex index)
      (deleted (pieceAtIndex index)) labels (pieceLabels (pieceAtIndex index)) hd positive tau output
  have prefixes (count : ℕ) (bounded : count ≤ ell.1) :
      flowPrefix flows initialChart count bounded =
        equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau count bounded := rfl
  have supportEq : supportPrefix flows supports initialChart ell.1 le_rfl =
      {initial | ∀ piece, equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
          sourcePieceOriginalSupport sequence piece (deleted piece) labels (originalLabels piece) hd positive tau} := by
    ext initial
    constructor
    · intro all piece
      have lower := (Finset.mem_Icc.mp piece.2).1
      have upper := (Finset.mem_Icc.mp piece.2).2
      let index : Fin ell.1 := ⟨piece.1 - 1, by omega⟩
      have pieceEq : pieceAtIndex index = piece := by
        apply Subtype.ext
        change piece.1 - 1 + 1 = piece.1
        omega
      have member := all index
      change flowPrefix flows initialChart index.1 (by omega) initial ∈ supports index at member
      rw [prefixes] at member
      change equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (piece.1 - 1) (by omega) initial ∈ sourcePieceOriginalSupport sequence (pieceAtIndex index)
          (deleted (pieceAtIndex index)) labels (originalLabels (pieceAtIndex index)) hd positive tau at member
      erw [pieceEq] at member
      exact member
    · intro all index
      have member := all (pieceAtIndex index)
      change flowPrefix flows initialChart index.1 (by omega) initial ∈ supports index
      rw [prefixes]
      change equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
        (index.1 + 1 - 1) (by omega) initial ∈ supports index at member
      have stageName : equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
          (index.1 + 1 - 1) (by omega) initial =
          equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau index.1 (by omega) initial := by
        congr 1
      rw [stageName] at member
      exact member
  have expanded := operatorPrefix_eq_rawTransport flows supports finiteFlows initialChart ell.1 le_rfl density output
  rw [supportEq, prefixes] at expanded
  exact expanded

/-- The original whole mixed molecule's unsigned raw-fiber operator on
its genuine AllO replay, retaining the original reduction and labels. -/
def equation592WholeUnsignedOperator
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ)
    (output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount) : ℝ :=
  let source := equation588CandidateMoleculeData sequence
  let replay := fun (initial : Configuration d source.incidence.lineCount) time particle =>
    (alexanderModifiedDynamicsRegularRealization hd positive
      (section5CausalReplayGoverning (globalDeleted.deletion.transportNormalizedLineLabeling labels))).trajectory
      (globalDeleted.deletion.definition73PhysicalConfigurationMeasurableEquiv d initial)
      time (finCongr globalDeleted.deletion.lineCount_eq particle)
  ∑' initial : {initial // replay initial (associatedTransportTime source tau.1) = output},
    {initial | ∃ actual : AssociatedTopologicalReduction source epsilon (replay initial) tau.1,
      actual.lineParticleEquiv = labels}.indicator density initial.1

/-- Equation (5.92) for the actual original unsigned source-piece
operators and the original whole mixed support: the ordered product equals
R2⁻¹ / whole / R1⁻¹, with Rj f = f ∘ Tj⁻¹. ONE output conull set is
chosen before ALL real densities. Only genuine AllO deletions are supplied;
actual support equivalence, flow comparison, null images and all fiber
summability are derived internally. -/
theorem ae_equation592_sourcePiece_unsigned_operators
    (sequence : Section15StructuralSequence parameters ell H)
    (globalDeleted : AllODeletedCMolecule (equation588CandidateMoleculeData sequence))
    (deleted : ∀ piece, AllODeletedCMolecule (sequence.pieces piece).1.data)
    (labels : NormalizedLineLabeling (equation588CandidateMoleculeData sequence).incidence)
    (originalLabels : ∀ piece, NormalizedLineLabeling (sequence.pieces piece).1.data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount ∂volume,
      ∀ density : Configuration d (equation588CandidateMoleculeData sequence).incidence.lineCount → ℝ,
        equation592SourcePieceOperatorProduct sequence deleted labels originalLabels hd positive tau density output =
          equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau
            (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))
            (equation593FinalShear labels (tau.1 : ℝ) output) := by
  let source := equation588CandidateMoleculeData sequence
  let pieceLabels := fun piece => (deleted piece).deletion.transportNormalizedLineLabeling (originalLabels piece)
  let stage := equation594SourcePieceAllOStage sequence deleted labels pieceLabels hd positive tau
  let support : Set (Configuration d source.incidence.lineCount) :=
    {initial | ∀ piece, stage (piece.1 - 1) ((Nat.sub_le _ _).trans (Finset.mem_Icc.mp piece.2).2) initial ∈
      sourcePieceOriginalSupport sequence piece (deleted piece) labels (originalLabels piece) hd positive tau}
  let finalChart : Configuration d source.incidence.lineCount ≃ᵐ Configuration d source.incidence.lineCount :=
    MeasurableEquiv.piCongrRight fun particle => Kinetic.freeTransportMeasurableEquiv
      (equation593FinalShearDuration source (tau.1 : ℝ) (labels.symm particle))
  have finalPreserving : MeasurePreserving finalChart volume volume :=
    volume_preserving_pi fun particle => Kinetic.measurePreserving_freeTransport
      (equation593FinalShearDuration source (tau.1 : ℝ) (labels.symm particle))
  have transported := sourcePieceAllO_original_rawFiber_transport sequence globalDeleted deleted labels originalLabels hd positive tau
  filter_upwards [finalPreserving.quasiMeasurePreserving.ae transported] with output equal
  intro density
  have raw := (equal.1 (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial))).2.2
  have raw' : equation592WholeUnsignedOperator sequence globalDeleted labels hd positive tau
      (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)) (finalChart output) =
      ∑' initial : {initial // finalChart (stage ell.1 le_rfl initial) = finalChart output},
        support.indicator (fun initial => density (equation593InitialShearMeasurableEquiv labels (tau.1 : ℝ) initial)) initial.1 := raw
  rw [sourcePieceUnsignedOperatorProduct_eq_rawFiber]
  have fiberEq : (fun initial => finalChart (stage ell.1 le_rfl initial) = finalChart output) =
      (fun initial => stage ell.1 le_rfl initial = output) := by
    funext initial
    exact propext finalChart.injective.eq_iff
  rw [fiberEq] at raw'
  exact raw'.symm

end
end Boltzmann.HardSphere.Section15StructuralEngine.Section5SourcePieceOperatorComposition
