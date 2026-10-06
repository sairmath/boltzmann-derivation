module

public import Boltzmann.HardSphere.Proposition512Equation537PhysicalPairTailFibers
public import Boltzmann.HardSphere.Proposition512Equation537Definition511TailResidualNormalization
public import Boltzmann.HardSphere.Remark513Equation532Definition511RegularFinite

/-!
# Finiteness of broad physical complement fibers and the regular fixed-tail index

The exact equation-(5.37) reindexing retains two honest quotient fibers:
the residual placement of nonroot labels and the discarded C-molecule
complement.  Both are finite without an additional premise.

For the placement fiber, the existing normalization construction is a
surjection from the finite nonroot-line permutation family whenever the
fiber is nonempty.  For the complement fiber, this file fixes a retained
representative and uses a finite code for single-layer labeled molecules
whose physical labels lie in `[1,N]`.  The global collision-atom bound and
the C-molecule condition give uniform raw-carrier bounds; componentwise
physical quotienting then gives a surjection onto the honest complement
fiber.

The complement argument is branch-independent.  Applying the same anchored
finite carrier to an exact-error retained representative proves finiteness of
the literal broad actual-error discarded-complement fiber as well; no
implementation carrier occurs in the public theorem.

Combining these facts with the finite regular Definition-5.11 quotient and
the finite tail powerset proves that the complete broad fixed-tail index is
finite.  The existing exact equivalence transports the result back to the
original strict regular physical pair-class carrier.  No analytic,
summability, coverage, positivity, or physical-realization premise is used.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private abbrev AmbientLineLabeling (raw : RawIncidence) (N : ℕ) :=
  {labels : LineLabeling raw ℕ //
    labels.labelSet ⊆ Finset.Icc 1 N}

private def ambientLineLabelingToCode
    {raw : RawIncidence} {N : ℕ} :
    AmbientLineLabeling raw N → (raw.Line → Fin (N + 1)) :=
  fun labels line ↦ ⟨labels.1 line, by
    have member : labels.1 line ∈ labels.1.labelSet :=
      (labels.1.mem_labelSet (labels.1 line)).2 ⟨line, rfl⟩
    exact Nat.lt_succ_of_le (Finset.mem_Icc.mp (labels.2 member)).2⟩

private theorem ambientLineLabelingToCode_injective
    {raw : RawIncidence} {N : ℕ} :
    Function.Injective (@ambientLineLabelingToCode raw N) := by
  intro first second equal
  apply Subtype.ext
  apply LineLabeling.ext
  intro line
  exact congrArg Fin.val (congrFun equal line)

private theorem ambientLineLabeling_finite (raw : RawIncidence) (N : ℕ) :
    Finite (AmbientLineLabeling raw N) :=
  Finite.of_injective ambientLineLabelingToCode
    ambientLineLabelingToCode_injective

private abbrev BoundedSingleLayerAmbientLabeledMolecule
    (atomBound edgeBound portBound lineBound linkBound ell N : ℕ) :=
  {M : LabeledMolecule //
    (M.data.incidence.atomCount ≤ atomBound ∧
      M.data.incidence.edgeCount ≤ edgeBound ∧
      M.data.incidence.portCount ≤ portBound ∧
      M.data.incidence.lineCount ≤ lineBound ∧
      M.data.incidence.linkCount ≤ linkBound) ∧
    Definition57IsSingleLayerAt ell M ∧
    M.labels.labelSet ⊆ Finset.Icc 1 N}

private abbrev BoundedSingleLayerAmbientLabeledMoleculeCode
    (atomBound edgeBound portBound lineBound linkBound ell N : ℕ) :=
  Σ raw : RawIncidenceWithBoundedCounts
      atomBound edgeBound portBound lineBound linkBound,
    SingleLayerData raw.1 ell ×
      InitialLinkData raw.1 ×
      AmbientLineLabeling raw.1 N

private def boundedSingleLayerAmbientLabeledMoleculeToCode
    {atomBound edgeBound portBound lineBound linkBound ell N : ℕ} :
    BoundedSingleLayerAmbientLabeledMolecule
        atomBound edgeBound portBound lineBound linkBound ell N →
      BoundedSingleLayerAmbientLabeledMoleculeCode
        atomBound edgeBound portBound lineBound linkBound ell N :=
  fun M ↦
    ⟨⟨M.1.data.incidence, M.2.1⟩,
      ⟨⟨M.1.data.layers, M.2.2.1⟩,
        ⟨M.1.data.links, ⟨M.1.labels, M.2.2.2⟩⟩⟩⟩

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

private def boundedSingleLayerAmbientCodeToSkeleton
    {atomBound edgeBound portBound lineBound linkBound ell N : ℕ} :
    BoundedSingleLayerAmbientLabeledMoleculeCode
        atomBound edgeBound portBound lineBound linkBound ell N →
      LabeledMoleculeSkeleton :=
  fun code ↦
    ⟨{
        incidence := code.1.1
        layers := code.2.1.1
        links := code.2.2.1
      },
      code.2.2.2.1⟩

private theorem boundedSingleLayerAmbientCodeToSkeleton_encode
    {atomBound edgeBound portBound lineBound linkBound ell N : ℕ}
    (M : BoundedSingleLayerAmbientLabeledMolecule
      atomBound edgeBound portBound lineBound linkBound ell N) :
    boundedSingleLayerAmbientCodeToSkeleton
        (boundedSingleLayerAmbientLabeledMoleculeToCode M) =
      labeledMoleculeSkeleton M.1 :=
  rfl

private theorem boundedSingleLayerAmbientLabeledMoleculeToCode_injective
    {atomBound edgeBound portBound lineBound linkBound ell N : ℕ} :
    Function.Injective
      (@boundedSingleLayerAmbientLabeledMoleculeToCode
        atomBound edgeBound portBound lineBound linkBound ell N) := by
  intro first second equal
  apply Subtype.ext
  apply labeledMoleculeSkeleton_injective
  rw [← boundedSingleLayerAmbientCodeToSkeleton_encode first,
    equal, boundedSingleLayerAmbientCodeToSkeleton_encode second]

private theorem boundedSingleLayerAmbientLabeledMolecule_finite
    (atomBound edgeBound portBound lineBound linkBound ell N : ℕ) :
    Finite (BoundedSingleLayerAmbientLabeledMolecule
      atomBound edgeBound portBound lineBound linkBound ell N) := by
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
      Finite (AmbientLineLabeling raw.1 N) :=
    ambientLineLabeling_finite raw.1 N
  letI : Finite (BoundedSingleLayerAmbientLabeledMoleculeCode
      atomBound edgeBound portBound lineBound linkBound ell N) :=
    inferInstance
  exact Finite.of_injective
    boundedSingleLayerAmbientLabeledMoleculeToCode
    boundedSingleLayerAmbientLabeledMoleculeToCode_injective

private theorem portCount_eq_four_mul_atomCount (M : LabeledMolecule) :
    M.data.incidence.portCount = 4 * M.data.incidence.atomCount := by
  let raw := M.data.incidence
  have fiberCard (atom : raw.Atom) :
      Fintype.card {port : raw.Port // raw.portAtom port = atom} = 4 := by
    rw [Fintype.card_subtype]
    change (raw.portsAtAtom atom).card = 4
    rw [← raw.topPortsAt_union_bottomPortsAt atom,
      Finset.card_union_of_disjoint
        (raw.disjoint_topPortsAt_bottomPortsAt atom),
      M.wellFormed.atomsHaveTwoTopPorts atom,
      M.wellFormed.atomsHaveTwoBottomPorts atom]
  calc
    raw.portCount = Fintype.card raw.Port := Identity.card.symm
    _ = Fintype.card (Σ atom : raw.Atom,
          {port : raw.Port // raw.portAtom port = atom}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv raw.portAtom)).symm
    _ = ∑ atom : raw.Atom,
          Fintype.card {port : raw.Port // raw.portAtom port = atom} :=
      Fintype.card_sigma
    _ = ∑ _atom : raw.Atom, 4 := by
      exact Finset.sum_congr rfl fun atom _ ↦ fiberCard atom
    _ = Fintype.card raw.Atom * 4 := by simp
    _ = raw.atomCount * 4 := by rw [Identity.card]
    _ = 4 * raw.atomCount := Nat.mul_comm _ _

private theorem edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty
    (M : LabeledMolecule) (edge : M.data.incidence.Edge)
    (empty : M.data.incidence.portsOfEdge edge = ∅) :
    M.data.incidence.edgeForm edge = .emptyEnd := by
  cases form : M.data.incidence.edgeForm edge with
  | bond =>
      have card := M.wellFormed.bondsHaveTwoPorts edge form
      rw [empty] at card
      simp at card
  | nonemptyEnd status =>
      have card := M.wellFormed.nonemptyEndsHaveOnePort edge status form
      rw [empty] at card
      simp at card
  | emptyEnd => rfl

private noncomputable def edgeToPortOrLine (M : LabeledMolecule) :
    M.data.incidence.Edge →
      M.data.incidence.Port ⊕ M.data.incidence.Line :=
  fun edge ↦
    if nonempty : (M.data.incidence.portsOfEdge edge).Nonempty then
      Sum.inl (Classical.choose nonempty)
    else
      Sum.inr (M.data.incidence.lineOfEdge edge)

private theorem edgeToPortOrLine_injective (M : LabeledMolecule) :
    Function.Injective (edgeToPortOrLine M) := by
  intro first second equal
  by_cases firstNonempty :
      (M.data.incidence.portsOfEdge first).Nonempty
  · by_cases secondNonempty :
        (M.data.incidence.portsOfEdge second).Nonempty
    · have portEqual : Classical.choose firstNonempty =
          Classical.choose secondNonempty := by
        simpa [edgeToPortOrLine, firstNonempty, secondNonempty] using equal
      have firstOwner := (M.data.incidence.mem_portsOfEdge first
        (Classical.choose firstNonempty)).1
          (Classical.choose_spec firstNonempty)
      have secondOwner := (M.data.incidence.mem_portsOfEdge second
        (Classical.choose secondNonempty)).1
          (Classical.choose_spec secondNonempty)
      exact firstOwner.symm.trans (portEqual ▸ secondOwner)
    · simp [edgeToPortOrLine, firstNonempty, secondNonempty] at equal
  · by_cases secondNonempty :
        (M.data.incidence.portsOfEdge second).Nonempty
    · simp [edgeToPortOrLine, firstNonempty, secondNonempty] at equal
    · have lineEqual : M.data.incidence.lineOfEdge first =
          M.data.incidence.lineOfEdge second := by
        simpa [edgeToPortOrLine, firstNonempty, secondNonempty] using equal
      have firstEmpty : M.data.incidence.portsOfEdge first = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp firstNonempty
      have secondEmpty : M.data.incidence.portsOfEdge second = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp secondNonempty
      let firstEnd : M.data.incidence.BottomEnd :=
        ⟨first, M.data.incidence.emptyEnd_mem_bottomEndEdges
          (edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty M first firstEmpty)⟩
      let secondEnd : M.data.incidence.BottomEnd :=
        ⟨second, M.data.incidence.emptyEnd_mem_bottomEndEdges
          (edgeForm_eq_emptyEnd_of_portsOfEdge_eq_empty M second secondEmpty)⟩
      calc
        first = (M.wellFormed.lineEndWellFormed.bottomEndOf
            (M.data.incidence.lineOfEdge first)).1 := by
          exact congrArg Subtype.val
            (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge
              firstEnd).symm
        _ = (M.wellFormed.lineEndWellFormed.bottomEndOf
            (M.data.incidence.lineOfEdge second)).1 := by rw [lineEqual]
        _ = second := by
          exact congrArg Subtype.val
            (M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge secondEnd)

private theorem edgeCount_le_portCount_add_lineCount (M : LabeledMolecule) :
    M.data.incidence.edgeCount ≤
      M.data.incidence.portCount + M.data.incidence.lineCount := by
  simpa only [Identity.card, Fintype.card_sum] using
    Fintype.card_le_of_injective (edgeToPortOrLine M)
      (edgeToPortOrLine_injective M)

private theorem particleLineNumber_le_of_labels_subset_Icc
    (M : LabeledMolecule) (N : ℕ)
    (labelsSubset : M.labels.labelSet ⊆ Finset.Icc 1 N) :
    M.data.incidence.particleLineNumber ≤ N := by
  have cardLe := Finset.card_le_card labelsSubset
  rw [LineLabeling.card_labelSet] at cardLe
  simpa using cardLe

private theorem atomCount_eq_collisionAtoms_card_of_isCMolecule
    (M : LabeledMolecule) (isC : M.data.IsCMolecule) :
    M.data.incidence.atomCount =
      M.data.incidence.collisionAtoms.card := by
  calc
    M.data.incidence.atomCount =
        M.data.incidence.atomFinset.card := by simp
    _ = M.data.incidence.collisionAtoms.card := by
      rw [isC.collisionAtoms_eq_atomFinset]

private theorem discarded_rawCountBounds
    (parameters : Definition57Parameters) (N : ℕ)
    (M : LabeledMolecule)
    (isC : M.data.IsCMolecule)
    (bounds : Definition57ExactEveryClusterWithinBounds parameters M)
    (labelsSubset : M.labels.labelSet ⊆ Finset.Icc 1 N)
    (noLinks : M.data.incidence.linkCount = 0) :
    M.data.incidence.atomCount ≤
        N * (parameters.Lambda + parameters.Gamma) ∧
      M.data.incidence.edgeCount ≤
        4 * (N * (parameters.Lambda + parameters.Gamma)) + N ∧
      M.data.incidence.portCount ≤
        4 * (N * (parameters.Lambda + parameters.Gamma)) ∧
      M.data.incidence.lineCount ≤ N ∧
      M.data.incidence.linkCount ≤ 0 := by
  let p := M.data.incidence.particleLineNumber
  have particleLe : p ≤ N :=
    particleLineNumber_le_of_labels_subset_Icc M N labelsSubset
  have collisionLe : M.data.incidence.collisionAtoms.card ≤
      N * (parameters.Lambda + parameters.Gamma) :=
    (definition57Exact_collisionAtoms_card_le_particle_mul_Lambda_add_Gamma
      parameters M p rfl bounds).trans
      (Nat.mul_le_mul_right _ particleLe)
  have atomLe : M.data.incidence.atomCount ≤
      N * (parameters.Lambda + parameters.Gamma) := by
    rw [atomCount_eq_collisionAtoms_card_of_isCMolecule M isC]
    exact collisionLe
  have portLe : M.data.incidence.portCount ≤
      4 * (N * (parameters.Lambda + parameters.Gamma)) := by
    rw [portCount_eq_four_mul_atomCount M]
    exact Nat.mul_le_mul_left 4 atomLe
  have lineLe : M.data.incidence.lineCount ≤ N := by
    rw [← M.data.incidence.particleLineNumber_eq_lineCount]
    exact particleLe
  have edgeLe : M.data.incidence.edgeCount ≤
      4 * (N * (parameters.Lambda + parameters.Gamma)) + N :=
    (edgeCount_le_portCount_add_lineCount M).trans
      (Nat.add_le_add portLe lineLe)
  exact ⟨atomLe, edgeLe, portLe, lineLe, noLinks.le⟩

private abbrev AnchoredPhysicalDiscardedRepresentative
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :=
  {M : LabeledMolecule //
    Definition57IsSingleLayerAt ell M ∧
      M.data.IsCMolecule ∧
      Definition57ExactEveryClusterWithinBounds parameters M ∧
      M.labels.labelSet =
        Finset.Icc 1 N \ retained.1.labels.labelSet ∧
      M.data.incidence.linkCount = 0}

private theorem anchoredPhysicalDiscardedRepresentative_finite
    (N ell s : ℕ) (parameters : Definition57Parameters)
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters) :
    Finite (AnchoredPhysicalDiscardedRepresentative
      N ell s parameters retained) := by
  let atomBound := N * (parameters.Lambda + parameters.Gamma)
  let edgeBound := 4 * atomBound + N
  let portBound := 4 * atomBound
  let lineBound := N
  let linkBound := 0
  letI : Finite (BoundedSingleLayerAmbientLabeledMolecule
      atomBound edgeBound portBound lineBound linkBound ell N) :=
    boundedSingleLayerAmbientLabeledMolecule_finite
      atomBound edgeBound portBound lineBound linkBound ell N
  let encode : AnchoredPhysicalDiscardedRepresentative
      N ell s parameters retained →
      BoundedSingleLayerAmbientLabeledMolecule
        atomBound edgeBound portBound lineBound linkBound ell N :=
    fun M ↦ ⟨M.1, by
      have labelsSubset : M.1.labels.labelSet ⊆ Finset.Icc 1 N := by
        rw [M.2.2.2.2.1]
        exact Finset.sdiff_subset
      exact ⟨discarded_rawCountBounds parameters N M.1
          M.2.2.1 M.2.2.2.1 labelsSubset M.2.2.2.2.2,
        M.2.1, labelsSubset⟩⟩
  exact Finite.of_injective encode (by
    intro first second equal
    exact Subtype.ext (congrArg (fun M ↦ M.1) equal))

private noncomputable def regularRetainedRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters :=
  Quotient.out retained.1

private theorem regularRetainedRepresentative_class
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    definition510Equation517PhysicalRetainedClass
        (regularRetainedRepresentative retained) = retained.1 :=
  Quotient.out_eq retained.1

private theorem regularRetainedRepresentative_regular
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    Definition57PhysicalExactIsFRepresentative parameters ell s
      (regularRetainedRepresentative retained).1 := by
  have regular := retained.2
  change Definition510Equation517PhysicalRetainedClassIsRegular
    retained.1 at regular
  rw [← regularRetainedRepresentative_class retained] at regular
  exact regular

private def anchoredPhysicalPairRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters)
    (discarded : AnchoredPhysicalDiscardedRepresentative N ell s parameters
      (regularRetainedRepresentative retained)) :
    Definition510Equation526PhysicalPairRepresentative
      N ell s parameters := {
  retained :=
    ⟨(regularRetainedRepresentative retained).1,
      (regularRetainedRepresentative retained).2.1⟩
  retainedLabels_subset :=
    (regularRetainedRepresentative retained).2.2
  discarded := discarded.1
  discarded_singleLayer := discarded.2.1
  discarded_isCMolecule := discarded.2.2.1
  discarded_bounded := discarded.2.2.2.1
  discardedLabels_eq := discarded.2.2.2.2.1
  discarded_linkCount_eq_zero := discarded.2.2.2.2.2 }

private noncomputable def anchoredDiscardedToRegularComplementFiber
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    AnchoredPhysicalDiscardedRepresentative N ell s parameters
        (regularRetainedRepresentative retained) →
      Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained :=
  fun discarded ↦ by
    let pair := anchoredPhysicalPairRepresentative retained discarded
    let regularPair : Definition510Equation526PhysicalRegularPairClass
        N ell s parameters :=
      ⟨definition510Equation526PhysicalPairClass pair, by
        exact regularRetainedRepresentative_regular retained⟩
    refine ⟨regularPair, ?_⟩
    apply Subtype.ext
    change definition510Equation517PhysicalPairClassToRetainedClass
        (definition510Equation526PhysicalPairClass pair) = retained.1
    exact regularRetainedRepresentative_class retained

private theorem anchoredDiscardedToRegularComplementFiber_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    Function.Surjective
      (anchoredDiscardedToRegularComplementFiber retained) := by
  intro target
  let pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters := Quotient.out target.1.1
  have pairClass_eq :
      definition510Equation526PhysicalPairClass pair = target.1.1 :=
    Quotient.out_eq target.1.1
  have targetProjection_eq :
      definition510Equation517PhysicalPairClassToRetainedClass target.1.1 =
        retained.1 :=
    congrArg Subtype.val target.2
  let pairRetained :
      Definition510Equation517PhysicalRetainedRepresentative
        N ell s parameters :=
    definition510Equation517PhysicalPairRetainedRepresentative pair
  have pairRetainedClass_eq :
      definition510Equation517PhysicalRetainedClass pairRetained =
        definition510Equation517PhysicalRetainedClass
          (regularRetainedRepresentative retained) := by
    calc
      definition510Equation517PhysicalRetainedClass pairRetained =
          definition510Equation517PhysicalPairClassToRetainedClass
            (definition510Equation526PhysicalPairClass pair) := rfl
      _ = definition510Equation517PhysicalPairClassToRetainedClass
          target.1.1 := congrArg
            definition510Equation517PhysicalPairClassToRetainedClass
            pairClass_eq
      _ = retained.1 := targetProjection_eq
      _ = definition510Equation517PhysicalRetainedClass
          (regularRetainedRepresentative retained) :=
        (regularRetainedRepresentative_class retained).symm
  obtain ⟨retainedIso⟩ : PhysicalLabeledMoleculeEquivalent
      pairRetained.1 (regularRetainedRepresentative retained).1 :=
    (definition510Equation517PhysicalRetainedClass_eq_iff
      pairRetained (regularRetainedRepresentative retained)).mp
      pairRetainedClass_eq
  have discardedLabels_eq : pair.discarded.labels.labelSet =
      Finset.Icc 1 N \
        (regularRetainedRepresentative retained).1.labels.labelSet :=
    pair.discardedLabels_eq.trans
      (congrArg (fun labels ↦ Finset.Icc 1 N \ labels)
        retainedIso.labelSet_eq.symm)
  let discarded : AnchoredPhysicalDiscardedRepresentative
      N ell s parameters (regularRetainedRepresentative retained) :=
    ⟨pair.discarded, pair.discarded_singleLayer,
      pair.discarded_isCMolecule, pair.discarded_bounded,
      discardedLabels_eq, pair.discarded_linkCount_eq_zero⟩
  refine ⟨discarded, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change definition510Equation526PhysicalPairClass
      (anchoredPhysicalPairRepresentative retained discarded) = target.1.1
  rw [← pairClass_eq]
  apply (definition510Equation526PhysicalPairClass_eq_iff
    (anchoredPhysicalPairRepresentative retained discarded) pair).2
  refine ⟨⟨retainedIso.symm⟩, ?_⟩
  exact ⟨PhysicalLabeledMoleculeIso.refl pair.discarded⟩

/-- Every broad strict physical regular discarded-complement fiber is finite,
with no support, coverage, or realization premise.  This is the regular twin of
`definition510Equation517PhysicalErrorDiscardedComplementFiber_finite`. -/
theorem definition510Equation517PhysicalRegularDiscardedComplementFiber_finite
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRegularRetainedClass
      N ell s parameters) :
    Finite
      (Definition510Equation517PhysicalRegularDiscardedComplementFiber
        retained) := by
  letI : Finite (AnchoredPhysicalDiscardedRepresentative
      N ell s parameters (regularRetainedRepresentative retained)) :=
    anchoredPhysicalDiscardedRepresentative_finite
      N ell s parameters (regularRetainedRepresentative retained)
  exact Finite.of_surjective
    (anchoredDiscardedToRegularComplementFiber retained)
    (anchoredDiscardedToRegularComplementFiber_surjective retained)

private noncomputable def errorRetainedRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters :=
  Quotient.out retained.1

private theorem errorRetainedRepresentative_class
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    definition510Equation517PhysicalRetainedClass
        (errorRetainedRepresentative retained) = retained.1 :=
  Quotient.out_eq retained.1

private theorem errorRetainedRepresentative_error
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s
      (errorRetainedRepresentative retained).1 := by
  have error := retained.2
  change Definition510Equation517PhysicalRetainedClassIsError
    retained.1 at error
  rw [← errorRetainedRepresentative_class retained] at error
  exact error

private def errorAnchoredPhysicalPairRepresentative
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters)
    (discarded : AnchoredPhysicalDiscardedRepresentative N ell s parameters
      (errorRetainedRepresentative retained)) :
    Definition510Equation526PhysicalPairRepresentative
      N ell s parameters := {
  retained :=
    ⟨(errorRetainedRepresentative retained).1,
      (errorRetainedRepresentative retained).2.1⟩
  retainedLabels_subset :=
    (errorRetainedRepresentative retained).2.2
  discarded := discarded.1
  discarded_singleLayer := discarded.2.1
  discarded_isCMolecule := discarded.2.2.1
  discarded_bounded := discarded.2.2.2.1
  discardedLabels_eq := discarded.2.2.2.2.1
  discarded_linkCount_eq_zero := discarded.2.2.2.2.2 }

private noncomputable def anchoredDiscardedToErrorComplementFiber
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    AnchoredPhysicalDiscardedRepresentative N ell s parameters
        (errorRetainedRepresentative retained) →
      Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained :=
  fun discarded ↦ by
    let pair := errorAnchoredPhysicalPairRepresentative retained discarded
    let errorPair : Definition510Equation526PhysicalErrorPairClass
        N ell s parameters :=
      ⟨definition510Equation526PhysicalPairClass pair, by
        exact errorRetainedRepresentative_error retained⟩
    refine ⟨errorPair, ?_⟩
    apply Subtype.ext
    change definition510Equation517PhysicalPairClassToRetainedClass
        (definition510Equation526PhysicalPairClass pair) = retained.1
    exact errorRetainedRepresentative_class retained

private theorem anchoredDiscardedToErrorComplementFiber_surjective
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    Function.Surjective
      (anchoredDiscardedToErrorComplementFiber retained) := by
  intro target
  let pair : Definition510Equation526PhysicalPairRepresentative
      N ell s parameters := Quotient.out target.1.1
  have pairClass_eq :
      definition510Equation526PhysicalPairClass pair = target.1.1 :=
    Quotient.out_eq target.1.1
  have targetProjection_eq :
      definition510Equation517PhysicalPairClassToRetainedClass target.1.1 =
        retained.1 :=
    congrArg Subtype.val target.2
  let pairRetained :
      Definition510Equation517PhysicalRetainedRepresentative
        N ell s parameters :=
    definition510Equation517PhysicalPairRetainedRepresentative pair
  have pairRetainedClass_eq :
      definition510Equation517PhysicalRetainedClass pairRetained =
        definition510Equation517PhysicalRetainedClass
          (errorRetainedRepresentative retained) := by
    calc
      definition510Equation517PhysicalRetainedClass pairRetained =
          definition510Equation517PhysicalPairClassToRetainedClass
            (definition510Equation526PhysicalPairClass pair) := rfl
      _ = definition510Equation517PhysicalPairClassToRetainedClass
          target.1.1 := congrArg
            definition510Equation517PhysicalPairClassToRetainedClass
            pairClass_eq
      _ = retained.1 := targetProjection_eq
      _ = definition510Equation517PhysicalRetainedClass
          (errorRetainedRepresentative retained) :=
        (errorRetainedRepresentative_class retained).symm
  obtain ⟨retainedIso⟩ : PhysicalLabeledMoleculeEquivalent
      pairRetained.1 (errorRetainedRepresentative retained).1 :=
    (definition510Equation517PhysicalRetainedClass_eq_iff
      pairRetained (errorRetainedRepresentative retained)).mp
      pairRetainedClass_eq
  have discardedLabels_eq : pair.discarded.labels.labelSet =
      Finset.Icc 1 N \
        (errorRetainedRepresentative retained).1.labels.labelSet :=
    pair.discardedLabels_eq.trans
      (congrArg (fun labels ↦ Finset.Icc 1 N \ labels)
        retainedIso.labelSet_eq.symm)
  let discarded : AnchoredPhysicalDiscardedRepresentative
      N ell s parameters (errorRetainedRepresentative retained) :=
    ⟨pair.discarded, pair.discarded_singleLayer,
      pair.discarded_isCMolecule, pair.discarded_bounded,
      discardedLabels_eq, pair.discarded_linkCount_eq_zero⟩
  refine ⟨discarded, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change definition510Equation526PhysicalPairClass
      (errorAnchoredPhysicalPairRepresentative retained discarded) = target.1.1
  rw [← pairClass_eq]
  apply (definition510Equation526PhysicalPairClass_eq_iff
    (errorAnchoredPhysicalPairRepresentative retained discarded) pair).2
  refine ⟨⟨retainedIso.symm⟩, ?_⟩
  exact ⟨PhysicalLabeledMoleculeIso.refl pair.discarded⟩

/-- Every broad strict physical actual-error discarded-complement fiber is
finite, with no support, coverage, or realization premise. -/
theorem definition510Equation517PhysicalErrorDiscardedComplementFiber_finite
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalErrorRetainedClass
      N ell s parameters) :
    Finite
      (Definition510Equation517PhysicalErrorDiscardedComplementFiber
        retained) := by
  letI : Finite (AnchoredPhysicalDiscardedRepresentative
      N ell s parameters (errorRetainedRepresentative retained)) :=
    anchoredPhysicalDiscardedRepresentative_finite
      N ell s parameters (errorRetainedRepresentative retained)
  exact Finite.of_surjective
    (anchoredDiscardedToErrorComplementFiber retained)
    (anchoredDiscardedToErrorComplementFiber_surjective retained)

/-- The residual placement fiber of one admissible regular tail subset is
finite: it is either empty or the surjective image of the finite nonroot-line
permutation family of any of its anchors. -/
theorem definition537PhysicalRegularTailPlacementFiber_finite
    {parameters : Definition57Parameters} {ell s n : ℕ}
    {definition511Class : Definition511F parameters ell s}
    (subset : Definition537PhysicalRegularAdmissibleTailSubset
      n definition511Class) :
    Finite (Definition537PhysicalRegularTailPlacementFiber subset) := by
  cases isEmpty_or_nonempty
      (Definition537PhysicalRegularTailPlacementFiber subset) with
  | inl empty =>
    letI := empty
    infer_instance
  | inr nonempty =>
    let fiber : Definition537PhysicalRegularTailPlacementFiber subset :=
      Classical.choice nonempty
    let anchor :=
      Definition537PhysicalRegularTailPlacementAnchor.ofFiber fiber
    exact Finite.of_surjective anchor.permutationToFiber
      anchor.permutationToFiber_surjective

/-- The complete broad regular fixed-tail strict index is finite, with no
additional premise. -/
theorem definition537PhysicalRegularPairTailFiberIndex_finite
    (n ell s : ℕ) (parameters : Definition57Parameters) :
    Finite (Definition537PhysicalRegularPairTailFiberIndex
      n ell s parameters) := by
  letI : Finite (Definition511F parameters ell s) :=
    @definition511F_finite parameters ell s
  letI (definition511Class : Definition511F parameters ell s) :
      Finite (Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class) :=
    inferInstance
  letI (definition511Class : Definition511F parameters ell s)
      (subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class) :
      Finite (Definition537PhysicalRegularTailPlacementFiber subset) :=
    definition537PhysicalRegularTailPlacementFiber_finite subset
  letI (definition511Class : Definition511F parameters ell s)
      (subset : Definition537PhysicalRegularAdmissibleTailSubset
        n definition511Class)
      (placement : Definition537PhysicalRegularTailPlacementFiber subset) :
      Finite
        (Definition510Equation517PhysicalRegularDiscardedComplementFiber
          placement.1.1) :=
    definition510Equation517PhysicalRegularDiscardedComplementFiber_finite
      placement.1.1
  infer_instance

/-- The exact pair-to-tail equivalence transports the same finite result to
the original strict physical regular pair-class carrier. -/
theorem definition510Equation526PhysicalRegularPairClass_finite
    (n ell s : ℕ) (parameters : Definition57Parameters) :
    Finite (Definition510Equation526PhysicalRegularPairClass
      (s + n) ell s parameters) := by
  letI : Finite (Definition537PhysicalRegularPairTailFiberIndex
      n ell s parameters) :=
    definition537PhysicalRegularPairTailFiberIndex_finite
      n ell s parameters
  exact Finite.of_injective
    (definition537PhysicalRegularPairTailFiberEquiv
      n ell s parameters)
    (definition537PhysicalRegularPairTailFiberEquiv
      n ell s parameters).injective

end


end Boltzmann.HardSphere
