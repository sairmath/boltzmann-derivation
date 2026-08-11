import Boltzmann.HardSphere.Remark513Equation532BoundedRawIncidenceFiniteCode
import Boltzmann.HardSphere.Remark513Equation532FixedCountNormalizationFinite

/-!
# Finite dependent codes above bounded raw incidence

This file assumes explicit bounds for all five `RawIncidence` counts.  It
constructs finite codes for single-layer `LayerData`, `InitialLinkData`, and
natural-number `LineLabeling` with fixed normalized image.  No C-atom or
recollision bound is used.
-/

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Single-layer data -/

/-- Layer data whose physical interval is the singleton layer `ell`. -/
abbrev SingleLayerData (raw : RawIncidence) (ell : ℕ) :=
  {layers : LayerData raw //
    layers.bounds.ellLo = ell ∧ layers.bounds.ellHi = ell}

private def finishLayerCode {bounds : LayerBounds} :
    FinishLayer bounds → Bool
  | .physical _ => false
  | .rootSentinel => true

private theorem atomLayer_eq_of_singleLayer
    {bounds : LayerBounds} {ell : ℕ}
    (lower : bounds.ellLo = ell) (upper : bounds.ellHi = ell)
    (first second : AtomLayer bounds) : first = second := by
  apply Subtype.ext
  have firstLower := AtomLayer.lower_le first
  have firstUpper := AtomLayer.le_upper first
  have secondLower := AtomLayer.lower_le second
  have secondUpper := AtomLayer.le_upper second
  omega

private theorem finishLayerCode_injective_of_singleLayer
    {bounds : LayerBounds} {ell : ℕ}
    (lower : bounds.ellLo = ell) (upper : bounds.ellHi = ell) :
    Function.Injective (@finishLayerCode bounds) := by
  intro first second equal
  cases first with
  | physical firstLayer =>
      cases second with
      | physical secondLayer =>
          exact congrArg FinishLayer.physical
            (atomLayer_eq_of_singleLayer lower upper firstLayer secondLayer)
      | rootSentinel => simp [finishLayerCode] at equal
  | rootSentinel =>
      cases second with
      | physical secondLayer => simp [finishLayerCode] at equal
      | rootSentinel => rfl

private def singleLayerDataToCode
    {raw : RawIncidence} {ell : ℕ} :
    SingleLayerData raw ell → (raw.Line → Bool) :=
  fun layers line ↦ finishLayerCode (layers.1.finishLayer line)

private theorem singleLayerDataToCode_injective
    {raw : RawIncidence} {ell : ℕ} :
    Function.Injective (@singleLayerDataToCode raw ell) := by
  rintro ⟨first, firstLower, firstUpper⟩
    ⟨second, secondLower, secondUpper⟩ equal
  apply Subtype.ext
  rcases first with ⟨firstBounds, firstAtom, firstStart, firstFinish⟩
  rcases second with ⟨secondBounds, secondAtom, secondStart, secondFinish⟩
  dsimp only at firstLower firstUpper secondLower secondUpper equal ⊢
  have boundsEqual : firstBounds = secondBounds := by
    rcases firstBounds with ⟨firstLo, firstHi, firstNonempty⟩
    rcases secondBounds with ⟨secondLo, secondHi, secondNonempty⟩
    simp only [LayerBounds.mk.injEq]
    exact ⟨firstLower.trans secondLower.symm,
      firstUpper.trans secondUpper.symm⟩
  subst secondBounds
  have atomEqual : firstAtom = secondAtom := by
    funext atom
    exact atomLayer_eq_of_singleLayer firstLower firstUpper _ _
  have startEqual : firstStart = secondStart := by
    funext line
    exact atomLayer_eq_of_singleLayer firstLower firstUpper _ _
  have finishEqual : firstFinish = secondFinish := by
    funext line
    apply finishLayerCode_injective_of_singleLayer firstLower firstUpper
    exact congrFun equal line
  cases atomEqual
  cases startEqual
  cases finishEqual
  rfl

/-- Single-layer `LayerData` over one fixed raw incidence carrier is finite. -/
theorem singleLayerData_finite (raw : RawIncidence) (ell : ℕ) :
    Finite (SingleLayerData raw ell) :=
  Finite.of_injective singleLayerDataToCode
    singleLayerDataToCode_injective

/-! ## Initial-link data -/

/-- Initial-link endpoint assignments over one fixed raw incidence carrier
form a finite family. -/
theorem initialLinkData_finite (raw : RawIncidence) :
    Finite (InitialLinkData raw) := by
  letI : Fintype raw.BottomEnd := Fintype.ofFinite _
  letI : Finite (Sym2 raw.BottomEnd) := inferInstance
  exact Finite.of_injective InitialLinkData.linkEnds (by
    intro first second equal
    rcases first with ⟨firstEnds⟩
    rcases second with ⟨secondEnds⟩
    dsimp only at equal
    cases equal
    rfl)

/-! ## Normalized natural-number line labelings -/

/-- Natural line labelings whose literal image is the fixed interval
`[1,p]`. -/
abbrev NormalizedLineLabelingAtCount (raw : RawIncidence) (p : ℕ) :=
  {labels : LineLabeling raw ℕ //
    labels.labelSet = Finset.Icc 1 p}

private def normalizedLineLabelingAtCountToCode
    {raw : RawIncidence} {p : ℕ} :
    NormalizedLineLabelingAtCount raw p → (raw.Line → Fin (p + 1)) :=
  fun labels line ↦ ⟨labels.1 line, by
    have member : labels.1 line ∈ labels.1.labelSet :=
      (labels.1.mem_labelSet (labels.1 line)).2 ⟨line, rfl⟩
    rw [labels.2] at member
    exact Nat.lt_succ_of_le (Finset.mem_Icc.mp member).2⟩

private theorem normalizedLineLabelingAtCountToCode_injective
    {raw : RawIncidence} {p : ℕ} :
    Function.Injective (@normalizedLineLabelingAtCountToCode raw p) := by
  intro first second equal
  apply Subtype.ext
  apply LineLabeling.ext
  intro line
  exact congrArg Fin.val (congrFun equal line)

/-- Fixed-image natural-number line labelings over one raw carrier are
finite. -/
theorem normalizedLineLabelingAtCount_finite
    (raw : RawIncidence) (p : ℕ) :
    Finite (NormalizedLineLabelingAtCount raw p) :=
  Finite.of_injective normalizedLineLabelingAtCountToCode
    normalizedLineLabelingAtCountToCode_injective

/-! ## The combined bounded dependent code -/

/-- Labeled molecules with all five raw carrier counts explicitly bounded,
with the exact Definition-5.7 single-layer predicate, fixed particle count,
and Remark-5.13 normalization.  The five bounds are assumptions of this
carrier; this definition makes no claim that a particular error family
satisfies them. -/
abbrev BoundedSingleLayerNormalizedLabeledMolecule
    (atomBound edgeBound portBound lineBound linkBound ell p : ℕ) :=
  {M : LabeledMolecule //
    (M.data.incidence.atomCount ≤ atomBound ∧
      M.data.incidence.edgeCount ≤ edgeBound ∧
      M.data.incidence.portCount ≤ portBound ∧
      M.data.incidence.lineCount ≤ lineBound ∧
      M.data.incidence.linkCount ≤ linkBound) ∧
    Definition57IsSingleLayerAt ell M ∧
    M.data.incidence.particleLineNumber = p ∧
    Remark513NormalizedLabelSet M}

/-- The dependent finite code retains the raw incidence object itself, then
records exactly the layer, initial-link, and labeling fields over that raw
carrier. -/
private abbrev BoundedSingleLayerNormalizedLabeledMoleculeCode
    (atomBound edgeBound portBound lineBound linkBound ell p : ℕ) :=
  Σ raw : RawIncidenceWithBoundedCounts
      atomBound edgeBound portBound lineBound linkBound,
    SingleLayerData raw.1 ell ×
      InitialLinkData raw.1 ×
      NormalizedLineLabelingAtCount raw.1 p

private def boundedSingleLayerNormalizedLabeledMoleculeToCode
    {atomBound edgeBound portBound lineBound linkBound ell p : ℕ} :
    BoundedSingleLayerNormalizedLabeledMolecule
        atomBound edgeBound portBound lineBound linkBound ell p →
      BoundedSingleLayerNormalizedLabeledMoleculeCode
        atomBound edgeBound portBound lineBound linkBound ell p :=
  fun M ↦
    ⟨⟨M.1.data.incidence, M.2.1⟩,
      ⟨⟨M.1.data.layers, M.2.2.1⟩,
        ⟨M.1.data.links,
          ⟨M.1.labels, by
            simpa only [Remark513NormalizedLabelSet, M.2.2.2.1] using
              M.2.2.2.2⟩⟩⟩⟩

/-- The fields of a labeled molecule other than its proof-valued
well-formedness certificate.  Equality of this skeleton determines equality
of labeled molecules by proof irrelevance. -/
private abbrev LabeledMoleculeSkeleton :=
  Σ data : MoleculeData, LineLabeling data.incidence ℕ

private def labeledMoleculeSkeleton (M : LabeledMolecule) :
    LabeledMoleculeSkeleton :=
  ⟨M.data, M.labels⟩

private theorem labeledMoleculeSkeleton_injective :
    Function.Injective labeledMoleculeSkeleton := by
  intro first second equal
  rcases first with ⟨firstData, firstWellFormed, firstLabels⟩
  rcases second with ⟨secondData, secondWellFormed, secondLabels⟩
  dsimp only [labeledMoleculeSkeleton] at equal
  cases equal
  rfl

private def boundedSingleLayerNormalizedCodeToSkeleton
    {atomBound edgeBound portBound lineBound linkBound ell p : ℕ} :
    BoundedSingleLayerNormalizedLabeledMoleculeCode
        atomBound edgeBound portBound lineBound linkBound ell p →
      LabeledMoleculeSkeleton :=
  fun code ↦
    ⟨{
        incidence := code.1.1
        layers := code.2.1.1
        links := code.2.2.1
      },
      code.2.2.2.1⟩

private theorem boundedSingleLayerNormalizedCodeToSkeleton_encode
    {atomBound edgeBound portBound lineBound linkBound ell p : ℕ}
    (M : BoundedSingleLayerNormalizedLabeledMolecule
      atomBound edgeBound portBound lineBound linkBound ell p) :
    boundedSingleLayerNormalizedCodeToSkeleton
        (boundedSingleLayerNormalizedLabeledMoleculeToCode M) =
      labeledMoleculeSkeleton M.1 :=
  rfl

private theorem boundedSingleLayerNormalizedLabeledMoleculeToCode_injective
    {atomBound edgeBound portBound lineBound linkBound ell p : ℕ} :
    Function.Injective
      (@boundedSingleLayerNormalizedLabeledMoleculeToCode
        atomBound edgeBound portBound lineBound linkBound ell p) := by
  intro first second equal
  apply Subtype.ext
  apply labeledMoleculeSkeleton_injective
  rw [← boundedSingleLayerNormalizedCodeToSkeleton_encode first,
    equal, boundedSingleLayerNormalizedCodeToSkeleton_encode second]

/-- Once all five raw counts have explicit bounds, the exact single-layer,
fixed-particle-count, normalized labeled-molecule family is finite. -/
theorem boundedSingleLayerNormalizedLabeledMolecule_finite
    (atomBound edgeBound portBound lineBound linkBound ell p : ℕ) :
    Finite (BoundedSingleLayerNormalizedLabeledMolecule
      atomBound edgeBound portBound lineBound linkBound ell p) := by
  letI : Finite (RawIncidenceWithBoundedCounts
      atomBound edgeBound portBound lineBound linkBound) :=
    rawIncidenceWithBoundedCounts_finite
      atomBound edgeBound portBound lineBound linkBound
  letI (raw : RawIncidenceWithBoundedCounts
      atomBound edgeBound portBound lineBound linkBound) :
      Finite (SingleLayerData raw.1 ell) :=
    singleLayerData_finite raw.1 ell
  letI (raw : RawIncidenceWithBoundedCounts
      atomBound edgeBound portBound lineBound linkBound) :
      Finite (InitialLinkData raw.1) :=
    initialLinkData_finite raw.1
  letI (raw : RawIncidenceWithBoundedCounts
      atomBound edgeBound portBound lineBound linkBound) :
      Finite (NormalizedLineLabelingAtCount raw.1 p) :=
    normalizedLineLabelingAtCount_finite raw.1 p
  letI : Finite (BoundedSingleLayerNormalizedLabeledMoleculeCode
      atomBound edgeBound portBound lineBound linkBound ell p) :=
    inferInstance
  exact Finite.of_injective
    boundedSingleLayerNormalizedLabeledMoleculeToCode
    boundedSingleLayerNormalizedLabeledMoleculeToCode_injective

/-! ## Exact-error representatives: the remaining count-bound interface -/

/-- The exact normalized fixed-count representatives for which the five raw
carrier bounds are supplied literally.  This is a subtype of the exact
paper-facing carrier; none of its exact representative conditions are
replaced by the encoding predicates. -/
abbrev BoundedDefinition57ExactFErrorNormalizedFixedParticleCount
    (parameters : Definition57Parameters) (ell s p : ℕ)
    (atomBound edgeBound portBound lineBound linkBound : ℕ) :=
  {M : Definition57ExactFErrorNormalizedFixedParticleCount
      parameters ell s p //
    M.1.1.data.incidence.atomCount ≤ atomBound ∧
      M.1.1.data.incidence.edgeCount ≤ edgeBound ∧
      M.1.1.data.incidence.portCount ≤ portBound ∧
      M.1.1.data.incidence.lineCount ≤ lineBound ∧
      M.1.1.data.incidence.linkCount ≤ linkBound}

private def boundedDefinition57ExactFErrorNormalizedToLabeled
    {parameters : Definition57Parameters} {ell s p : ℕ}
    {atomBound edgeBound portBound lineBound linkBound : ℕ} :
    BoundedDefinition57ExactFErrorNormalizedFixedParticleCount
        parameters ell s p
        atomBound edgeBound portBound lineBound linkBound →
      BoundedSingleLayerNormalizedLabeledMolecule
        atomBound edgeBound portBound lineBound linkBound ell p :=
  fun M ↦ ⟨M.1.1.1, M.2,
    M.1.1.2.1.2.1, M.1.2.1, M.1.2.2⟩

private theorem boundedDefinition57ExactFErrorNormalizedToLabeled_injective
    {parameters : Definition57Parameters} {ell s p : ℕ}
    {atomBound edgeBound portBound lineBound linkBound : ℕ} :
    Function.Injective
      (@boundedDefinition57ExactFErrorNormalizedToLabeled
        parameters ell s p
        atomBound edgeBound portBound lineBound linkBound) := by
  intro first second equal
  have moleculeEqual : first.1.1.1 = second.1.1.1 :=
    congrArg (fun M ↦ M.1) equal
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact moleculeEqual

/-- Every explicitly five-count-bounded exact normalized fixed-count
representative family is finite. -/
theorem boundedDefinition57ExactFErrorNormalizedFixedParticleCount_finite
    (parameters : Definition57Parameters) (ell s p : ℕ)
    (atomBound edgeBound portBound lineBound linkBound : ℕ) :
    Finite (BoundedDefinition57ExactFErrorNormalizedFixedParticleCount
      parameters ell s p
      atomBound edgeBound portBound lineBound linkBound) := by
  letI : Finite (BoundedSingleLayerNormalizedLabeledMolecule
      atomBound edgeBound portBound lineBound linkBound ell p) :=
    boundedSingleLayerNormalizedLabeledMolecule_finite
      atomBound edgeBound portBound lineBound linkBound ell p
  exact Finite.of_injective
    boundedDefinition57ExactFErrorNormalizedToLabeled
    boundedDefinition57ExactFErrorNormalizedToLabeled_injective

/-- A strict interface for the remaining combinatorial task: simultaneous
uniform bounds for all five raw counts imply finiteness of the complete exact
normalized fixed-particle-count carrier. -/
theorem definition57ExactFErrorNormalizedFixedParticleCount_finite_of_rawCountBounds
    {parameters : Definition57Parameters} {ell s p : ℕ}
    {atomBound edgeBound portBound lineBound linkBound : ℕ}
    (bounds : ∀ M : Definition57ExactFErrorNormalizedFixedParticleCount
        parameters ell s p,
      M.1.1.data.incidence.atomCount ≤ atomBound ∧
        M.1.1.data.incidence.edgeCount ≤ edgeBound ∧
        M.1.1.data.incidence.portCount ≤ portBound ∧
        M.1.1.data.incidence.lineCount ≤ lineBound ∧
        M.1.1.data.incidence.linkCount ≤ linkBound) :
    Finite (Definition57ExactFErrorNormalizedFixedParticleCount
      parameters ell s p) := by
  letI : Finite (BoundedDefinition57ExactFErrorNormalizedFixedParticleCount
      parameters ell s p
      atomBound edgeBound portBound lineBound linkBound) :=
    boundedDefinition57ExactFErrorNormalizedFixedParticleCount_finite
      parameters ell s p
      atomBound edgeBound portBound lineBound linkBound
  let encode : Definition57ExactFErrorNormalizedFixedParticleCount
      parameters ell s p →
      BoundedDefinition57ExactFErrorNormalizedFixedParticleCount
        parameters ell s p
        atomBound edgeBound portBound lineBound linkBound :=
    fun M ↦ ⟨M, bounds M⟩
  exact Finite.of_injective encode (by
    intro first second equal
    exact congrArg (fun M ↦ M.1) equal)

/-- End-to-end fixed-count reduction: simultaneous uniform raw count bounds
on exact normalized representatives imply finiteness of the corresponding
Definition-5.11 quotient fiber.  Surjectivity is supplied by the exact
normalization theorem; no representative choice is introduced here. -/
theorem definition511FError_fixedParticleCount_finite_of_rawCountBounds
    {parameters : Definition57Parameters} {ell s p : ℕ}
    {atomBound edgeBound portBound lineBound linkBound : ℕ}
    (bounds : ∀ M : Definition57ExactFErrorNormalizedFixedParticleCount
        parameters ell s p,
      M.1.1.data.incidence.atomCount ≤ atomBound ∧
        M.1.1.data.incidence.edgeCount ≤ edgeBound ∧
        M.1.1.data.incidence.portCount ≤ portBound ∧
        M.1.1.data.incidence.lineCount ≤ lineBound ∧
        M.1.1.data.incidence.linkCount ≤ linkBound) :
    Finite
      {moleculeClass : Definition511FError parameters ell s //
        definition537Definition511FErrorParticleCount moleculeClass = p} := by
  letI : Finite (Definition57ExactFErrorNormalizedFixedParticleCount
      parameters ell s p) :=
    definition57ExactFErrorNormalizedFixedParticleCount_finite_of_rawCountBounds
      bounds
  exact definition511FError_fixedParticleCount_finite_of_normalized

end

end Boltzmann.HardSphere
