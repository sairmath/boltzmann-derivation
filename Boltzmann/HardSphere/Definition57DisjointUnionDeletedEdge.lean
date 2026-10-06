module

public import Boltzmann.HardSphere.Definition57DisjointUnionODeletion
public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterSourceTargetEdge

/-!
# Ordered maximal segments and cluster-owned deleted edges in a disjoint union

Definition 5.7(2b) uses a literal disconnected union.  This file records the
missing edge-level representation data for that carrier.  It first embeds the
source-facing ordered ov-segment lists, retaining their order, chain, and
nodup certificates.  It then proves that the extensional maximal-segment
carrier is exactly the coproduct of the two source carriers and restricts that
equivalence to the deleted edges owned by each exact cluster.

The final section aligns these source carriers with the actual all-O-deleted
target supplied by the disjoint-union O-deletion module.  No cardinality-only
replacement is used: all principal carrier identifications are equivalences of
the concrete edge and segment carriers, and cluster
ownership is transported representative by representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

noncomputable section

/-! ## Ordered source-facing ov-segments -/

/-- Inject an ordered ov-segment into the left summand, preserving its edge
list literally under the canonical edge injection. -/
def OvSegment.disjointUnionInl {left : RawIncidence}
    (segment : left.OvSegment) (right : RawIncidence) :
    (RawIncidence.disjointUnion left right).OvSegment where
  edges := segment.edges.map (RawIncidence.inlEdge left right)
  nonempty := by simpa using segment.nonempty
  nodup := segment.nodup.map (RawIncidence.inlEdge left right).injective
  chain := by
    rw [List.isChain_map]
    exact segment.chain.imp (by
      intro lower upper hnext
      exact (RawIncidence.disjointUnion_oSerialNext_inl_iff
        left right lower upper).2 hnext)

/-- Inject an ordered ov-segment into the right summand, preserving its edge
list literally under the canonical edge injection. -/
def OvSegment.disjointUnionInr (left : RawIncidence)
    {right : RawIncidence} (segment : right.OvSegment) :
    (RawIncidence.disjointUnion left right).OvSegment where
  edges := segment.edges.map (RawIncidence.inrEdge left right)
  nonempty := by simpa using segment.nonempty
  nodup := segment.nodup.map (RawIncidence.inrEdge left right).injective
  chain := by
    rw [List.isChain_map]
    exact segment.chain.imp (by
      intro lower upper hnext
      exact (RawIncidence.disjointUnion_oSerialNext_inr_iff
        left right lower upper).2 hnext)

@[simp]
theorem OvSegment.disjointUnionInl_edges {left : RawIncidence}
    (segment : left.OvSegment) (right : RawIncidence) :
    (segment.disjointUnionInl right).edges =
      segment.edges.map (RawIncidence.inlEdge left right) :=
  rfl

@[simp]
theorem OvSegment.disjointUnionInr_edges (left : RawIncidence)
    {right : RawIncidence} (segment : right.OvSegment) :
    (segment.disjointUnionInr left).edges =
      segment.edges.map (RawIncidence.inrEdge left right) :=
  rfl

/-! ## Extensional maximal-segment coproduct -/

/-- Inject a left maximal ov-segment as the exact image of its edge finset. -/
def disjointUnionMaximalOvSegmentInl (left right : RawIncidence)
    (segment : left.MaximalOvSegment) :
    (RawIncidence.disjointUnion left right).MaximalOvSegment := by
  refine ⟨segment.1.map (RawIncidence.inlEdge left right), ?_⟩
  rw [(RawIncidence.disjointUnion left right).mem_maximalOvSegments]
  rcases (left.mem_maximalOvSegments segment.1).mp segment.2 with
    ⟨generator, hgenerator⟩
  refine ⟨RawIncidence.inlEdge left right generator, ?_⟩
  ext edge
  apply RawIncidence.disjointUnion_edge_cases left right
    (fun edge => edge ∈
        (RawIncidence.disjointUnion left right).maximalOvSegmentEdges
          (RawIncidence.inlEdge left right generator) ↔
      edge ∈ segment.1.map (RawIncidence.inlEdge left right))
  · intro source
    rw [(RawIncidence.disjointUnion left right).mem_maximalOvSegmentEdges,
      RawIncidence.disjointUnion_sameMaximalOvSegment_inl_iff]
    rw [← left.mem_maximalOvSegmentEdges]
    rw [hgenerator]
    simp
  · intro source
    constructor
    · intro hmem
      have hsame :=
        ((RawIncidence.disjointUnion left right).mem_maximalOvSegmentEdges
          _ _).mp hmem
      exact False.elim
        (RawIncidence.not_disjointUnion_sameMaximalOvSegment_inl_inr
          left right generator source hsame)
    · intro hmem
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨sourceEdge, _, heq⟩
      exact False.elim
        (RawIncidence.inlEdge_ne_inrEdge left right sourceEdge source heq)

/-- Inject a right maximal ov-segment as the exact image of its edge finset. -/
def disjointUnionMaximalOvSegmentInr (left right : RawIncidence)
    (segment : right.MaximalOvSegment) :
    (RawIncidence.disjointUnion left right).MaximalOvSegment := by
  refine ⟨segment.1.map (RawIncidence.inrEdge left right), ?_⟩
  rw [(RawIncidence.disjointUnion left right).mem_maximalOvSegments]
  rcases (right.mem_maximalOvSegments segment.1).mp segment.2 with
    ⟨generator, hgenerator⟩
  refine ⟨RawIncidence.inrEdge left right generator, ?_⟩
  ext edge
  apply RawIncidence.disjointUnion_edge_cases left right
    (fun edge => edge ∈
        (RawIncidence.disjointUnion left right).maximalOvSegmentEdges
          (RawIncidence.inrEdge left right generator) ↔
      edge ∈ segment.1.map (RawIncidence.inrEdge left right))
  · intro source
    constructor
    · intro hmem
      have hsame :=
        ((RawIncidence.disjointUnion left right).mem_maximalOvSegmentEdges
          _ _).mp hmem
      exact False.elim
        (RawIncidence.not_disjointUnion_sameMaximalOvSegment_inl_inr
          left right source generator
          ((RawIncidence.disjointUnion left right).sameMaximalOvSegment_symm
            hsame))
    · intro hmem
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨sourceEdge, _, heq⟩
      exact False.elim
        (RawIncidence.inlEdge_ne_inrEdge left right source sourceEdge heq.symm)
  · intro source
    rw [(RawIncidence.disjointUnion left right).mem_maximalOvSegmentEdges,
      RawIncidence.disjointUnion_sameMaximalOvSegment_inr_iff]
    rw [← right.mem_maximalOvSegmentEdges]
    rw [hgenerator]
    simp

@[simp]
theorem disjointUnionMaximalOvSegmentInl_val (left right : RawIncidence)
    (segment : left.MaximalOvSegment) :
    (disjointUnionMaximalOvSegmentInl left right segment).1 =
      segment.1.map (RawIncidence.inlEdge left right) :=
  rfl

@[simp]
theorem disjointUnionMaximalOvSegmentInr_val (left right : RawIncidence)
    (segment : right.MaximalOvSegment) :
    (disjointUnionMaximalOvSegmentInr left right segment).1 =
      segment.1.map (RawIncidence.inrEdge left right) :=
  rfl

/-- Literal membership in a left-injected maximal segment. -/
@[simp]
theorem mem_disjointUnionMaximalOvSegmentInl_iff
    (left right : RawIncidence) (segment : left.MaximalOvSegment)
    (edge : left.Edge) :
    RawIncidence.inlEdge left right edge ∈
        (disjointUnionMaximalOvSegmentInl left right segment).1 ↔
      edge ∈ segment.1 := by
  simp [disjointUnionMaximalOvSegmentInl]

/-- A right edge is absent from every left-injected maximal segment. -/
@[simp]
theorem not_mem_disjointUnionMaximalOvSegmentInl_inr
    (left right : RawIncidence) (segment : left.MaximalOvSegment)
    (edge : right.Edge) :
    RawIncidence.inrEdge left right edge ∉
      (disjointUnionMaximalOvSegmentInl left right segment).1 := by
  intro hmem
  rw [disjointUnionMaximalOvSegmentInl_val, Finset.mem_map] at hmem
  rcases hmem with ⟨source, _, heq⟩
  exact RawIncidence.inlEdge_ne_inrEdge left right source edge heq

/-- Literal membership in a right-injected maximal segment. -/
@[simp]
theorem mem_disjointUnionMaximalOvSegmentInr_iff
    (left right : RawIncidence) (segment : right.MaximalOvSegment)
    (edge : right.Edge) :
    RawIncidence.inrEdge left right edge ∈
        (disjointUnionMaximalOvSegmentInr left right segment).1 ↔
      edge ∈ segment.1 := by
  simp [disjointUnionMaximalOvSegmentInr]

/-- A left edge is absent from every right-injected maximal segment. -/
@[simp]
theorem not_mem_disjointUnionMaximalOvSegmentInr_inl
    (left right : RawIncidence) (segment : right.MaximalOvSegment)
    (edge : left.Edge) :
    RawIncidence.inlEdge left right edge ∉
      (disjointUnionMaximalOvSegmentInr left right segment).1 := by
  intro hmem
  rw [disjointUnionMaximalOvSegmentInr_val, Finset.mem_map] at hmem
  rcases hmem with ⟨source, _, heq⟩
  exact RawIncidence.inlEdge_ne_inrEdge left right edge source heq.symm

/-- Injecting the left maximal segment generated by an edge gives exactly
the union maximal segment generated by the injected edge. -/
@[simp]
theorem disjointUnionMaximalOvSegmentInl_maximalOvSegmentOf
    (left right : RawIncidence) (edge : left.Edge) :
    disjointUnionMaximalOvSegmentInl left right
        (left.maximalOvSegmentOf edge) =
      (RawIncidence.disjointUnion left right).maximalOvSegmentOf
        (RawIncidence.inlEdge left right edge) := by
  exact (RawIncidence.disjointUnion left right).eq_maximalOvSegmentOf_of_mem
    _ (by simp)

/-- Injecting the right maximal segment generated by an edge gives exactly
the union maximal segment generated by the injected edge. -/
@[simp]
theorem disjointUnionMaximalOvSegmentInr_maximalOvSegmentOf
    (left right : RawIncidence) (edge : right.Edge) :
    disjointUnionMaximalOvSegmentInr left right
        (right.maximalOvSegmentOf edge) =
      (RawIncidence.disjointUnion left right).maximalOvSegmentOf
        (RawIncidence.inrEdge left right edge) := by
  exact (RawIncidence.disjointUnion left right).eq_maximalOvSegmentOf_of_mem
    _ (by simp)

/-- The sum map on maximal ov-segments. -/
def disjointUnionMaximalOvSegmentSum (left right : RawIncidence) :
    left.MaximalOvSegment ⊕ right.MaximalOvSegment →
      (RawIncidence.disjointUnion left right).MaximalOvSegment
  | .inl segment => disjointUnionMaximalOvSegmentInl left right segment
  | .inr segment => disjointUnionMaximalOvSegmentInr left right segment

@[simp]
theorem disjointUnionMaximalOvSegmentSum_inl
    (left right : RawIncidence) (segment : left.MaximalOvSegment) :
    disjointUnionMaximalOvSegmentSum left right (.inl segment) =
      disjointUnionMaximalOvSegmentInl left right segment :=
  rfl

@[simp]
theorem disjointUnionMaximalOvSegmentSum_inr
    (left right : RawIncidence) (segment : right.MaximalOvSegment) :
    disjointUnionMaximalOvSegmentSum left right (.inr segment) =
      disjointUnionMaximalOvSegmentInr left right segment :=
  rfl

/-- Maximal ov-segments of a genuine disjoint union are exactly the
coproduct of the two source maximal-segment carriers. -/
def disjointUnionMaximalOvSegmentEquiv (left right : RawIncidence) :
    left.MaximalOvSegment ⊕ right.MaximalOvSegment ≃
      (RawIncidence.disjointUnion left right).MaximalOvSegment :=
  Equiv.ofBijective (disjointUnionMaximalOvSegmentSum left right) ⟨by
    intro first second heq
    cases first with
    | inl first =>
        cases second with
        | inl second =>
            congr 1
            apply Subtype.ext
            apply Finset.map_injective
            exact congrArg Subtype.val heq
        | inr second =>
            rcases first.nonempty with ⟨edge, hedge⟩
            have hmem : RawIncidence.inlEdge left right edge ∈
                (disjointUnionMaximalOvSegmentInl left right first).1 := by
              simp [hedge]
            have heq' : disjointUnionMaximalOvSegmentInl left right first =
                disjointUnionMaximalOvSegmentInr left right second := by
              simpa using heq
            rw [heq'] at hmem
            exact False.elim
              (not_mem_disjointUnionMaximalOvSegmentInr_inl
                left right second edge hmem)
    | inr first =>
        cases second with
        | inl second =>
            rcases first.nonempty with ⟨edge, hedge⟩
            have hmem : RawIncidence.inrEdge left right edge ∈
                (disjointUnionMaximalOvSegmentInr left right first).1 := by
              simp [hedge]
            have heq' : disjointUnionMaximalOvSegmentInr left right first =
                disjointUnionMaximalOvSegmentInl left right second := by
              simpa using heq
            rw [heq'] at hmem
            exact False.elim
              (not_mem_disjointUnionMaximalOvSegmentInl_inr
                left right second edge hmem)
        | inr second =>
            congr 1
            apply Subtype.ext
            apply Finset.map_injective
            exact congrArg Subtype.val heq, by
    intro segment
    rcases segment.nonempty with ⟨edge, hedge⟩
    revert hedge
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun edge => edge ∈ segment.1 →
        ∃ source, disjointUnionMaximalOvSegmentSum left right source = segment)
    · intro source hedge
      refine ⟨.inl (left.maximalOvSegmentOf source), ?_⟩
      rw [disjointUnionMaximalOvSegmentSum_inl,
        disjointUnionMaximalOvSegmentInl_maximalOvSegmentOf]
      exact ((RawIncidence.disjointUnion left right).eq_maximalOvSegmentOf_of_mem
        segment hedge).symm
    · intro source hedge
      refine ⟨.inr (right.maximalOvSegmentOf source), ?_⟩
      rw [disjointUnionMaximalOvSegmentSum_inr,
        disjointUnionMaximalOvSegmentInr_maximalOvSegmentOf]
      exact ((RawIncidence.disjointUnion left right).eq_maximalOvSegmentOf_of_mem
        segment hedge).symm⟩

@[simp]
theorem disjointUnionMaximalOvSegmentEquiv_inl
    (left right : RawIncidence) (segment : left.MaximalOvSegment) :
    disjointUnionMaximalOvSegmentEquiv left right (.inl segment) =
      disjointUnionMaximalOvSegmentInl left right segment :=
  rfl

@[simp]
theorem disjointUnionMaximalOvSegmentEquiv_inr
    (left right : RawIncidence) (segment : right.MaximalOvSegment) :
    disjointUnionMaximalOvSegmentEquiv left right (.inr segment) =
      disjointUnionMaximalOvSegmentInr left right segment :=
  rfl

/-- The inverse maximal-segment decomposition recovers a literal left
injection. -/
@[simp]
theorem disjointUnionMaximalOvSegmentEquiv_symm_inl
    (left right : RawIncidence) (segment : left.MaximalOvSegment) :
    (disjointUnionMaximalOvSegmentEquiv left right).symm
        (disjointUnionMaximalOvSegmentInl left right segment) =
      .inl segment := by
  apply (disjointUnionMaximalOvSegmentEquiv left right).injective
  rw [(disjointUnionMaximalOvSegmentEquiv left right).apply_symm_apply]
  rfl

/-- The inverse maximal-segment decomposition recovers a literal right
injection. -/
@[simp]
theorem disjointUnionMaximalOvSegmentEquiv_symm_inr
    (left right : RawIncidence) (segment : right.MaximalOvSegment) :
    (disjointUnionMaximalOvSegmentEquiv left right).symm
        (disjointUnionMaximalOvSegmentInr left right segment) =
      .inr segment := by
  apply (disjointUnionMaximalOvSegmentEquiv left right).injective
  rw [(disjointUnionMaximalOvSegmentEquiv left right).apply_symm_apply]
  rfl

/-! ## Maximal ordered representatives -/

/-- The ordered left injection preserves maximality.  The two path
well-formedness hypotheses make orientation recovery explicit. -/
theorem OvSegment.IsMaximal.disjointUnionInl
    {left : RawIncidence} {segment : left.OvSegment}
    (hmaximal : segment.IsMaximal) (right : RawIncidence)
    (leftPath : left.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed) :
    (segment.disjointUnionInl right).IsMaximal := by
  rw [LinePathWellFormed.isMaximal_ovSegment_iff_toFinset_mem unionPath]
  change (segment.edges.map (RawIncidence.inlEdge left right)).toFinset ∈
    (RawIncidence.disjointUnion left right).maximalOvSegments
  have hsource : segment.edges.toFinset ∈ left.maximalOvSegments :=
    (LinePathWellFormed.isMaximal_ovSegment_iff_toFinset_mem
      leftPath segment).mp hmaximal
  have hmapped := (disjointUnionMaximalOvSegmentInl left right
    ⟨segment.edges.toFinset, hsource⟩).2
  have hedges :
      (segment.edges.map (RawIncidence.inlEdge left right)).toFinset =
        segment.edges.toFinset.map (RawIncidence.inlEdge left right) := by
    ext edge
    simp
  rw [hedges]
  exact hmapped

/-- The ordered right injection preserves maximality. -/
theorem OvSegment.IsMaximal.disjointUnionInr
    {right : RawIncidence} {segment : right.OvSegment}
    (hmaximal : segment.IsMaximal) (left : RawIncidence)
    (rightPath : right.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed) :
    (segment.disjointUnionInr left).IsMaximal := by
  rw [LinePathWellFormed.isMaximal_ovSegment_iff_toFinset_mem unionPath]
  change (segment.edges.map (RawIncidence.inrEdge left right)).toFinset ∈
    (RawIncidence.disjointUnion left right).maximalOvSegments
  have hsource : segment.edges.toFinset ∈ right.maximalOvSegments :=
    (LinePathWellFormed.isMaximal_ovSegment_iff_toFinset_mem
      rightPath segment).mp hmaximal
  have hmapped := (disjointUnionMaximalOvSegmentInr left right
    ⟨segment.edges.toFinset, hsource⟩).2
  have hedges :
      (segment.edges.map (RawIncidence.inrEdge left right)).toFinset =
        segment.edges.toFinset.map (RawIncidence.inrEdge left right) := by
    ext edge
    simp
  rw [hedges]
  exact hmapped

/-- Ordered maximal-segment coproduct.  Its construction passes through the
extensional carrier equivalence only to choose the inverse representative;
the forward formulas below recover the literal mapped source lists. -/
def disjointUnionMaximalOrientedOvSegmentEquiv
    (left right : RawIncidence)
    (leftPath : left.LinePathWellFormed)
    (rightPath : right.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed) :
    OvSegment.MaximalOrientedOvSegment left ⊕
        OvSegment.MaximalOrientedOvSegment right ≃
      OvSegment.MaximalOrientedOvSegment
        (RawIncidence.disjointUnion left right) :=
  (Equiv.sumCongr
      (OvSegment.maximalOrientedOvSegmentEquiv leftPath)
      (OvSegment.maximalOrientedOvSegmentEquiv rightPath)).trans
    ((disjointUnionMaximalOvSegmentEquiv left right).trans
      (OvSegment.maximalOrientedOvSegmentEquiv unionPath).symm)

/-- The literal ordered left injection as a maximal oriented segment. -/
def disjointUnionMaximalOrientedOvSegmentInl
    (left right : RawIncidence)
    (leftPath : left.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed)
    (segment : OvSegment.MaximalOrientedOvSegment left) :
    OvSegment.MaximalOrientedOvSegment
      (RawIncidence.disjointUnion left right) :=
  ⟨segment.1.disjointUnionInl right,
    segment.2.disjointUnionInl right leftPath unionPath⟩

/-- The literal ordered right injection as a maximal oriented segment. -/
def disjointUnionMaximalOrientedOvSegmentInr
    (left right : RawIncidence)
    (rightPath : right.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed)
    (segment : OvSegment.MaximalOrientedOvSegment right) :
    OvSegment.MaximalOrientedOvSegment
      (RawIncidence.disjointUnion left right) :=
  ⟨segment.1.disjointUnionInr left,
    segment.2.disjointUnionInr left rightPath unionPath⟩

@[simp]
theorem disjointUnionMaximalOrientedOvSegmentInl_edges
    (left right : RawIncidence)
    (leftPath : left.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed)
    (segment : OvSegment.MaximalOrientedOvSegment left) :
    (disjointUnionMaximalOrientedOvSegmentInl left right leftPath unionPath
      segment).1.edges =
      segment.1.edges.map (RawIncidence.inlEdge left right) :=
  rfl

@[simp]
theorem disjointUnionMaximalOrientedOvSegmentInr_edges
    (left right : RawIncidence)
    (rightPath : right.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed)
    (segment : OvSegment.MaximalOrientedOvSegment right) :
    (disjointUnionMaximalOrientedOvSegmentInr left right rightPath unionPath
      segment).1.edges =
      segment.1.edges.map (RawIncidence.inrEdge left right) :=
  rfl

/-- The abstract ordered coproduct equivalence sends a left segment to the
literal list-mapped segment. -/
@[simp]
theorem disjointUnionMaximalOrientedOvSegmentEquiv_inl
    (left right : RawIncidence)
    (leftPath : left.LinePathWellFormed)
    (rightPath : right.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed)
    (segment : OvSegment.MaximalOrientedOvSegment left) :
    disjointUnionMaximalOrientedOvSegmentEquiv left right leftPath rightPath
        unionPath (.inl segment) =
      disjointUnionMaximalOrientedOvSegmentInl left right leftPath unionPath
        segment := by
  apply (OvSegment.maximalOrientedOvSegmentEquiv unionPath).injective
  simp only [disjointUnionMaximalOrientedOvSegmentEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Equiv.apply_symm_apply]
  change disjointUnionMaximalOvSegmentInl left right
      (OvSegment.maximalOrientedOvSegmentEquiv leftPath segment) = _
  apply Subtype.ext
  change segment.1.edges.toFinset.map
      (RawIncidence.inlEdge left right) =
    (segment.1.edges.map (RawIncidence.inlEdge left right)).toFinset
  ext edge
  simp

/-- The abstract ordered coproduct equivalence sends a right segment to the
literal list-mapped segment. -/
@[simp]
theorem disjointUnionMaximalOrientedOvSegmentEquiv_inr
    (left right : RawIncidence)
    (leftPath : left.LinePathWellFormed)
    (rightPath : right.LinePathWellFormed)
    (unionPath : (RawIncidence.disjointUnion left right).LinePathWellFormed)
    (segment : OvSegment.MaximalOrientedOvSegment right) :
    disjointUnionMaximalOrientedOvSegmentEquiv left right leftPath rightPath
        unionPath (.inr segment) =
      disjointUnionMaximalOrientedOvSegmentInr left right rightPath unionPath
        segment := by
  apply (OvSegment.maximalOrientedOvSegmentEquiv unionPath).injective
  simp only [disjointUnionMaximalOrientedOvSegmentEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Equiv.apply_symm_apply]
  change disjointUnionMaximalOvSegmentInr left right
      (OvSegment.maximalOrientedOvSegmentEquiv rightPath segment) = _
  apply Subtype.ext
  change segment.1.edges.toFinset.map
      (RawIncidence.inrEdge left right) =
    (segment.1.edges.map (RawIncidence.inrEdge left right)).toFinset
  ext edge
  simp

/-! The C-skeleton edge carrier is the same maximal-segment carrier, but the
following name fixes the interpretation needed by equation (5.10). -/

/-- C-skeleton edges of a disjoint union split into the two source
C-skeleton-edge carriers. -/
def disjointUnionCSkeletonEdgeEquiv (left right : RawIncidence) :
    left.CSkeletonEdge ⊕ right.CSkeletonEdge ≃
      (RawIncidence.disjointUnion left right).CSkeletonEdge :=
  disjointUnionMaximalOvSegmentEquiv left right

@[simp]
theorem disjointUnionCSkeletonEdgeEquiv_inl
    (left right : RawIncidence) (segment : left.CSkeletonEdge) :
    disjointUnionCSkeletonEdgeEquiv left right (.inl segment) =
      disjointUnionMaximalOvSegmentInl left right segment :=
  rfl

@[simp]
theorem disjointUnionCSkeletonEdgeEquiv_inr
    (left right : RawIncidence) (segment : right.CSkeletonEdge) :
    disjointUnionCSkeletonEdgeEquiv left right (.inr segment) =
      disjointUnionMaximalOvSegmentInr left right segment :=
  rfl

/-- Side-resolved incidence of a left C-skeleton edge is preserved and
reflected by the literal union injections. -/
theorem disjointUnionCSkeletonEdgeIncidentAtOnSide_inl_iff
    (left right : RawIncidence) (segment : left.CSkeletonEdge)
    (atom : left.Atom) (side : Side) :
    (RawIncidence.disjointUnion left right).CSkeletonEdgeIncidentAtOnSide
        (disjointUnionMaximalOvSegmentInl left right segment)
        (RawIncidence.inlAtom left right atom) side ↔
      left.CSkeletonEdgeIncidentAtOnSide segment atom side := by
  constructor
  · rintro ⟨unionEdge, hmem, hincidence⟩
    revert hincidence hmem
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun unionEdge =>
        unionEdge ∈ (disjointUnionMaximalOvSegmentInl
          left right segment).1 →
        (RawIncidence.disjointUnion left right).EdgeAtAtomOnSide
            (RawIncidence.inlAtom left right atom) side unionEdge →
          left.CSkeletonEdgeIncidentAtOnSide segment atom side)
    · intro sourceEdge hmem hincidence
      exact ⟨sourceEdge,
        (mem_disjointUnionMaximalOvSegmentInl_iff
          left right segment sourceEdge).1 hmem,
        (RawIncidence.disjointUnion_edgeAtAtomOnSide_inl_iff
          left right atom side sourceEdge).1 hincidence⟩
    · intro sourceEdge _ hincidence
      exact False.elim
        (RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inl_inr
          left right atom side sourceEdge hincidence)
  · rintro ⟨sourceEdge, hmem, hincidence⟩
    exact ⟨RawIncidence.inlEdge left right sourceEdge,
      (mem_disjointUnionMaximalOvSegmentInl_iff
        left right segment sourceEdge).2 hmem,
      (RawIncidence.disjointUnion_edgeAtAtomOnSide_inl_iff
        left right atom side sourceEdge).2 hincidence⟩

/-- Side-resolved incidence of a right C-skeleton edge is preserved and
reflected by the literal union injections. -/
theorem disjointUnionCSkeletonEdgeIncidentAtOnSide_inr_iff
    (left right : RawIncidence) (segment : right.CSkeletonEdge)
    (atom : right.Atom) (side : Side) :
    (RawIncidence.disjointUnion left right).CSkeletonEdgeIncidentAtOnSide
        (disjointUnionMaximalOvSegmentInr left right segment)
        (RawIncidence.inrAtom left right atom) side ↔
      right.CSkeletonEdgeIncidentAtOnSide segment atom side := by
  constructor
  · rintro ⟨unionEdge, hmem, hincidence⟩
    revert hincidence hmem
    apply RawIncidence.disjointUnion_edge_cases left right
      (fun unionEdge =>
        unionEdge ∈ (disjointUnionMaximalOvSegmentInr
          left right segment).1 →
        (RawIncidence.disjointUnion left right).EdgeAtAtomOnSide
            (RawIncidence.inrAtom left right atom) side unionEdge →
          right.CSkeletonEdgeIncidentAtOnSide segment atom side)
    · intro sourceEdge _ hincidence
      exact False.elim
        (RawIncidence.not_disjointUnion_edgeAtAtomOnSide_inr_inl
          left right atom side sourceEdge hincidence)
    · intro sourceEdge hmem hincidence
      exact ⟨sourceEdge,
        (mem_disjointUnionMaximalOvSegmentInr_iff
          left right segment sourceEdge).1 hmem,
        (RawIncidence.disjointUnion_edgeAtAtomOnSide_inr_iff
          left right atom side sourceEdge).1 hincidence⟩
  · rintro ⟨sourceEdge, hmem, hincidence⟩
    exact ⟨RawIncidence.inrEdge left right sourceEdge,
      (mem_disjointUnionMaximalOvSegmentInr_iff
        left right segment sourceEdge).2 hmem,
      (RawIncidence.disjointUnion_edgeAtAtomOnSide_inr_iff
        left right atom side sourceEdge).2 hincidence⟩

/-- Unoriented left endpoint incidence is exact. -/
theorem disjointUnionCSkeletonEdgeIncidentAt_inl_iff
    (left right : RawIncidence) (segment : left.CSkeletonEdge)
    (atom : left.Atom) :
    (RawIncidence.disjointUnion left right).CSkeletonEdgeIncidentAt
        (disjointUnionMaximalOvSegmentInl left right segment)
        (RawIncidence.inlAtom left right atom) ↔
      left.CSkeletonEdgeIncidentAt segment atom := by
  constructor
  · rintro ⟨side, hside⟩
    exact ⟨side,
      (disjointUnionCSkeletonEdgeIncidentAtOnSide_inl_iff
        left right segment atom side).1 hside⟩
  · rintro ⟨side, hside⟩
    exact ⟨side,
      (disjointUnionCSkeletonEdgeIncidentAtOnSide_inl_iff
        left right segment atom side).2 hside⟩

/-- Unoriented right endpoint incidence is exact. -/
theorem disjointUnionCSkeletonEdgeIncidentAt_inr_iff
    (left right : RawIncidence) (segment : right.CSkeletonEdge)
    (atom : right.Atom) :
    (RawIncidence.disjointUnion left right).CSkeletonEdgeIncidentAt
        (disjointUnionMaximalOvSegmentInr left right segment)
        (RawIncidence.inrAtom left right atom) ↔
      right.CSkeletonEdgeIncidentAt segment atom := by
  constructor
  · rintro ⟨side, hside⟩
    exact ⟨side,
      (disjointUnionCSkeletonEdgeIncidentAtOnSide_inr_iff
        left right segment atom side).1 hside⟩
  · rintro ⟨side, hside⟩
    exact ⟨side,
      (disjointUnionCSkeletonEdgeIncidentAtOnSide_inr_iff
        left right segment atom side).2 hside⟩

end

end RawIncidence

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## Exact cluster-owned deleted edges -/

/-- A left maximal segment belongs to a left exact cluster exactly when its
literal union image belongs to the image exact cluster. -/
theorem definition57OneLayerDisjointUnionDeletedEdgeBelongs_inl_iff
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (segment : left.molecule.data.incidence.CSkeletonEdge) :
    Definition57ExactDeletedEdgeBelongsToCluster
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster))
        (RawIncidence.disjointUnionMaximalOvSegmentInl
          left.molecule.data.incidence right.molecule.data.incidence
          segment) ↔
      Definition57ExactDeletedEdgeBelongsToCluster left cluster segment := by
  constructor
  · rintro ⟨unionEdge, hmem, howner⟩
    change unionEdge ∈ (RawIncidence.disjointUnionMaximalOvSegmentInl
      left.molecule.data.incidence right.molecule.data.incidence segment).1
      at hmem
    revert howner hmem
    apply RawIncidence.disjointUnion_edge_cases
      left.molecule.data.incidence right.molecule.data.incidence
      (fun unionEdge =>
        definition57ExactClusterOfEdge
            (definition57OneLayerDisjointUnion
              left right labelsDisjoint).molecule unionEdge =
          definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint (.inl cluster) →
        unionEdge ∈ (RawIncidence.disjointUnionMaximalOvSegmentInl
          left.molecule.data.incidence right.molecule.data.incidence
          segment).1 →
          Definition57ExactDeletedEdgeBelongsToCluster left cluster segment)
    · intro sourceEdge howner hsourceMem
      refine ⟨sourceEdge,
        (RawIncidence.mem_disjointUnionMaximalOvSegmentInl_iff
          left.molecule.data.incidence right.molecule.data.incidence
          segment sourceEdge).1 hsourceMem, ?_⟩
      have hsum :
          (.inl (definition57ExactClusterOfEdge left.molecule sourceEdge) :
              Definition57ExactCluster left.molecule ⊕
                Definition57ExactCluster right.molecule) =
            .inl cluster := by
        apply (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint).injective
        rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl]
        exact howner
      exact Sum.inl.inj hsum
    · intro sourceEdge _ hsourceMem
      exact False.elim
        (RawIncidence.not_mem_disjointUnionMaximalOvSegmentInl_inr
          left.molecule.data.incidence right.molecule.data.incidence
          segment sourceEdge hsourceMem)
  · rintro ⟨sourceEdge, hsourceMem, howner⟩
    refine ⟨RawIncidence.inlEdge left.molecule.data.incidence
      right.molecule.data.incidence sourceEdge, ?_, ?_⟩
    · exact (RawIncidence.mem_disjointUnionMaximalOvSegmentInl_iff
        left.molecule.data.incidence right.molecule.data.incidence
        segment sourceEdge).2 hsourceMem
    · rw [← definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl]
      exact congrArg
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint)
        (congrArg Sum.inl howner)

/-- A right maximal segment belongs to a right exact cluster exactly when
its literal union image belongs to the image exact cluster. -/
theorem definition57OneLayerDisjointUnionDeletedEdgeBelongs_inr_iff
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (segment : right.molecule.data.incidence.CSkeletonEdge) :
    Definition57ExactDeletedEdgeBelongsToCluster
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster))
        (RawIncidence.disjointUnionMaximalOvSegmentInr
          left.molecule.data.incidence right.molecule.data.incidence
          segment) ↔
      Definition57ExactDeletedEdgeBelongsToCluster right cluster segment := by
  constructor
  · rintro ⟨unionEdge, hmem, howner⟩
    change unionEdge ∈ (RawIncidence.disjointUnionMaximalOvSegmentInr
      left.molecule.data.incidence right.molecule.data.incidence segment).1
      at hmem
    revert howner hmem
    apply RawIncidence.disjointUnion_edge_cases
      left.molecule.data.incidence right.molecule.data.incidence
      (fun unionEdge =>
        definition57ExactClusterOfEdge
            (definition57OneLayerDisjointUnion
              left right labelsDisjoint).molecule unionEdge =
          definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint (.inr cluster) →
        unionEdge ∈ (RawIncidence.disjointUnionMaximalOvSegmentInr
          left.molecule.data.incidence right.molecule.data.incidence
          segment).1 →
          Definition57ExactDeletedEdgeBelongsToCluster right cluster segment)
    · intro sourceEdge _ hsourceMem
      exact False.elim
        (RawIncidence.not_mem_disjointUnionMaximalOvSegmentInr_inl
          left.molecule.data.incidence right.molecule.data.incidence
          segment sourceEdge hsourceMem)
    · intro sourceEdge howner hsourceMem
      refine ⟨sourceEdge,
        (RawIncidence.mem_disjointUnionMaximalOvSegmentInr_iff
          left.molecule.data.incidence right.molecule.data.incidence
          segment sourceEdge).1 hsourceMem, ?_⟩
      have hsum :
          (.inr (definition57ExactClusterOfEdge right.molecule sourceEdge) :
              Definition57ExactCluster left.molecule ⊕
                Definition57ExactCluster right.molecule) =
            .inr cluster := by
        apply (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint).injective
        rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr]
        exact howner
      exact Sum.inr.inj hsum
  · rintro ⟨sourceEdge, hsourceMem, howner⟩
    refine ⟨RawIncidence.inrEdge left.molecule.data.incidence
      right.molecule.data.incidence sourceEdge, ?_, ?_⟩
    · exact (RawIncidence.mem_disjointUnionMaximalOvSegmentInr_iff
        left.molecule.data.incidence right.molecule.data.incidence
        segment sourceEdge).2 hsourceMem
    · rw [← definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr]
      exact congrArg
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint)
        (congrArg Sum.inr howner)

/-- Inject one left cluster-owned deleted edge into the genuine union. -/
def definition57OneLayerDisjointUnionClusterDeletedEdgeInl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule) :
    Definition57ExactClusterDeletedEdge left cluster →
      Definition57ExactClusterDeletedEdge
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) :=
  fun edge => ⟨RawIncidence.disjointUnionMaximalOvSegmentInl
      left.molecule.data.incidence right.molecule.data.incidence edge.1,
    (definition57OneLayerDisjointUnionDeletedEdgeBelongs_inl_iff
      left right labelsDisjoint cluster edge.1).2 edge.2⟩

/-- Inject one right cluster-owned deleted edge into the genuine union. -/
def definition57OneLayerDisjointUnionClusterDeletedEdgeInr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule) :
    Definition57ExactClusterDeletedEdge right cluster →
      Definition57ExactClusterDeletedEdge
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) :=
  fun edge => ⟨RawIncidence.disjointUnionMaximalOvSegmentInr
      left.molecule.data.incidence right.molecule.data.incidence edge.1,
    (definition57OneLayerDisjointUnionDeletedEdgeBelongs_inr_iff
      left right labelsDisjoint cluster edge.1).2 edge.2⟩

@[simp]
theorem definition57OneLayerDisjointUnionClusterDeletedEdgeInl_val
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (edge : Definition57ExactClusterDeletedEdge left cluster) :
    (definition57OneLayerDisjointUnionClusterDeletedEdgeInl
      left right labelsDisjoint cluster edge).1 =
      RawIncidence.disjointUnionMaximalOvSegmentInl
        left.molecule.data.incidence right.molecule.data.incidence edge.1 :=
  rfl

@[simp]
theorem definition57OneLayerDisjointUnionClusterDeletedEdgeInr_val
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (edge : Definition57ExactClusterDeletedEdge right cluster) :
    (definition57OneLayerDisjointUnionClusterDeletedEdgeInr
      left right labelsDisjoint cluster edge).1 =
      RawIncidence.disjointUnionMaximalOvSegmentInr
        left.molecule.data.incidence right.molecule.data.incidence edge.1 :=
  rfl

/-- Exact left-cluster deleted-edge equivalence.  Surjectivity uses a raw
representative of the target segment and excludes the right summand from
its exact cluster owner, rather than comparing cardinalities. -/
def definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule) :
    Definition57ExactClusterDeletedEdge left cluster ≃
      Definition57ExactClusterDeletedEdge
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) :=
  Equiv.ofBijective
    (definition57OneLayerDisjointUnionClusterDeletedEdgeInl
      left right labelsDisjoint cluster) ⟨by
      intro first second heq
      apply Subtype.ext
      have hsegments :
          RawIncidence.disjointUnionMaximalOvSegmentInl
              left.molecule.data.incidence right.molecule.data.incidence
              first.1 =
            RawIncidence.disjointUnionMaximalOvSegmentInl
              left.molecule.data.incidence right.molecule.data.incidence
              second.1 :=
        congrArg Subtype.val heq
      have hsum :
          (.inl first.1 : left.molecule.data.incidence.CSkeletonEdge ⊕
              right.molecule.data.incidence.CSkeletonEdge) =
            .inl second.1 := by
        apply (RawIncidence.disjointUnionCSkeletonEdgeEquiv
          left.molecule.data.incidence
          right.molecule.data.incidence).injective
        simpa using hsegments
      exact Sum.inl.inj hsum, by
      intro targetEdge
      rcases targetEdge.2 with ⟨unionEdge, hmem, howner⟩
      revert howner hmem
      apply RawIncidence.disjointUnion_edge_cases
        left.molecule.data.incidence right.molecule.data.incidence
        (fun unionEdge =>
          unionEdge ∈ targetEdge.1.1 →
          definition57ExactClusterOfEdge
              (definition57OneLayerDisjointUnion
                left right labelsDisjoint).molecule unionEdge =
            definition57OneLayerDisjointUnionExactClusterEquiv
              left right labelsDisjoint (.inl cluster) →
          ∃ sourceEdge,
            definition57OneLayerDisjointUnionClusterDeletedEdgeInl
              left right labelsDisjoint cluster sourceEdge = targetEdge)
      · intro sourceEdge hmem howner
        have hsegment : targetEdge.1 =
            RawIncidence.disjointUnionMaximalOvSegmentInl
              left.molecule.data.incidence right.molecule.data.incidence
              (left.molecule.data.incidence.maximalOvSegmentOf
                sourceEdge) :=
          (RawIncidence.eq_maximalOvSegmentOf_of_mem
              (definition57OneLayerDisjointUnion
                left right labelsDisjoint).molecule.data.incidence
              targetEdge.1 hmem).trans
            (RawIncidence.disjointUnionMaximalOvSegmentInl_maximalOvSegmentOf
                left.molecule.data.incidence
                right.molecule.data.incidence sourceEdge).symm
        have hsum :
            (.inl (definition57ExactClusterOfEdge
                left.molecule sourceEdge) :
              Definition57ExactCluster left.molecule ⊕
                Definition57ExactCluster right.molecule) =
              .inl cluster := by
          apply (definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint).injective
          rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl]
          exact howner
        let sourceOwned : Definition57ExactClusterDeletedEdge left cluster :=
          ⟨left.molecule.data.incidence.maximalOvSegmentOf sourceEdge,
            ⟨sourceEdge,
              left.molecule.data.incidence.mem_maximalOvSegmentOf sourceEdge,
              Sum.inl.inj hsum⟩⟩
        refine ⟨sourceOwned, ?_⟩
        apply Subtype.ext
        exact hsegment.symm
      · intro sourceEdge _ howner
        have hsum :
            (.inr (definition57ExactClusterOfEdge
                right.molecule sourceEdge) :
              Definition57ExactCluster left.molecule ⊕
                Definition57ExactCluster right.molecule) =
              .inl cluster := by
          apply (definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint).injective
          rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr]
          exact howner
        cases hsum⟩

/-- Exact right-cluster deleted-edge equivalence. -/
def definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule) :
    Definition57ExactClusterDeletedEdge right cluster ≃
      Definition57ExactClusterDeletedEdge
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) :=
  Equiv.ofBijective
    (definition57OneLayerDisjointUnionClusterDeletedEdgeInr
      left right labelsDisjoint cluster) ⟨by
      intro first second heq
      apply Subtype.ext
      have hsegments :
          RawIncidence.disjointUnionMaximalOvSegmentInr
              left.molecule.data.incidence right.molecule.data.incidence
              first.1 =
            RawIncidence.disjointUnionMaximalOvSegmentInr
              left.molecule.data.incidence right.molecule.data.incidence
              second.1 :=
        congrArg Subtype.val heq
      have hsum :
          (.inr first.1 : left.molecule.data.incidence.CSkeletonEdge ⊕
              right.molecule.data.incidence.CSkeletonEdge) =
            .inr second.1 := by
        apply (RawIncidence.disjointUnionCSkeletonEdgeEquiv
          left.molecule.data.incidence
          right.molecule.data.incidence).injective
        simpa using hsegments
      exact Sum.inr.inj hsum, by
      intro targetEdge
      rcases targetEdge.2 with ⟨unionEdge, hmem, howner⟩
      revert howner hmem
      apply RawIncidence.disjointUnion_edge_cases
        left.molecule.data.incidence right.molecule.data.incidence
        (fun unionEdge =>
          unionEdge ∈ targetEdge.1.1 →
          definition57ExactClusterOfEdge
              (definition57OneLayerDisjointUnion
                left right labelsDisjoint).molecule unionEdge =
            definition57OneLayerDisjointUnionExactClusterEquiv
              left right labelsDisjoint (.inr cluster) →
          ∃ sourceEdge,
            definition57OneLayerDisjointUnionClusterDeletedEdgeInr
              left right labelsDisjoint cluster sourceEdge = targetEdge)
      · intro sourceEdge _ howner
        have hsum :
            (.inl (definition57ExactClusterOfEdge
                left.molecule sourceEdge) :
              Definition57ExactCluster left.molecule ⊕
                Definition57ExactCluster right.molecule) =
              .inr cluster := by
          apply (definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint).injective
          rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inl]
          exact howner
        cases hsum
      · intro sourceEdge hmem howner
        have hsegment : targetEdge.1 =
            RawIncidence.disjointUnionMaximalOvSegmentInr
              left.molecule.data.incidence right.molecule.data.incidence
              (right.molecule.data.incidence.maximalOvSegmentOf
                sourceEdge) :=
          (RawIncidence.eq_maximalOvSegmentOf_of_mem
              (definition57OneLayerDisjointUnion
                left right labelsDisjoint).molecule.data.incidence
              targetEdge.1 hmem).trans
            (RawIncidence.disjointUnionMaximalOvSegmentInr_maximalOvSegmentOf
                left.molecule.data.incidence
                right.molecule.data.incidence sourceEdge).symm
        have hsum :
            (.inr (definition57ExactClusterOfEdge
                right.molecule sourceEdge) :
              Definition57ExactCluster left.molecule ⊕
                Definition57ExactCluster right.molecule) =
              .inr cluster := by
          apply (definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint).injective
          rw [definition57OneLayerDisjointUnionExactClusterEquiv_edge_inr]
          exact howner
        let sourceOwned : Definition57ExactClusterDeletedEdge right cluster :=
          ⟨right.molecule.data.incidence.maximalOvSegmentOf sourceEdge,
            ⟨sourceEdge,
              right.molecule.data.incidence.mem_maximalOvSegmentOf sourceEdge,
              Sum.inr.inj hsum⟩⟩
        refine ⟨sourceOwned, ?_⟩
        apply Subtype.ext
        exact hsegment.symm⟩

@[simp]
theorem definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inl_apply
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (edge : Definition57ExactClusterDeletedEdge left cluster) :
    definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inl
        left right labelsDisjoint cluster edge =
      definition57OneLayerDisjointUnionClusterDeletedEdgeInl
        left right labelsDisjoint cluster edge :=
  rfl

@[simp]
theorem definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inr_apply
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (edge : Definition57ExactClusterDeletedEdge right cluster) :
    definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inr
        left right labelsDisjoint cluster edge =
      definition57OneLayerDisjointUnionClusterDeletedEdgeInr
        left right labelsDisjoint cluster edge :=
  rfl

/-! ## Line and endpoint coherence for reconstruction fields -/

/-- Edge-on-line for a left injected segment is exact, including singleton
empty-end segments. -/
theorem definition57OneLayerDisjointUnionDeletedEdgeOnLine_inl_iff
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (segment : left.molecule.data.incidence.CSkeletonEdge)
    (line : left.molecule.data.incidence.Line) :
    Definition57DeletedEdgeOnLine
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data
        (RawIncidence.disjointUnionMaximalOvSegmentInl
          left.molecule.data.incidence right.molecule.data.incidence segment)
        (definition57OneLayerDisjointUnionLineEquiv
          left right labelsDisjoint (.inl line)) ↔
      Definition57DeletedEdgeOnLine left.molecule.data segment line := by
  change (∃ unionEdge ∈
      (RawIncidence.disjointUnionMaximalOvSegmentInl
        left.molecule.data.incidence right.molecule.data.incidence
        segment).1,
      (RawIncidence.disjointUnion left.molecule.data.incidence
        right.molecule.data.incidence).lineOfEdge unionEdge =
        RawIncidence.inlLine left.molecule.data.incidence
          right.molecule.data.incidence line) ↔
    Definition57DeletedEdgeOnLine left.molecule.data segment line
  constructor
  · rintro ⟨unionEdge, hmem, hline⟩
    revert hline hmem
    apply RawIncidence.disjointUnion_edge_cases
      left.molecule.data.incidence right.molecule.data.incidence
      (fun unionEdge =>
        unionEdge ∈ (RawIncidence.disjointUnionMaximalOvSegmentInl
          left.molecule.data.incidence right.molecule.data.incidence
          segment).1 →
        (RawIncidence.disjointUnion left.molecule.data.incidence
          right.molecule.data.incidence).lineOfEdge unionEdge =
          RawIncidence.inlLine left.molecule.data.incidence
            right.molecule.data.incidence line →
          Definition57DeletedEdgeOnLine left.molecule.data segment line)
    · intro sourceEdge hmem hline
      refine ⟨sourceEdge,
        (RawIncidence.mem_disjointUnionMaximalOvSegmentInl_iff
          left.molecule.data.incidence right.molecule.data.incidence
          segment sourceEdge).1 hmem, ?_⟩
      rw [RawIncidence.disjointUnion_lineOfEdge_inl] at hline
      exact (RawIncidence.inlLine left.molecule.data.incidence
        right.molecule.data.incidence).injective hline
    · intro sourceEdge hmem _
      exact False.elim
        (RawIncidence.not_mem_disjointUnionMaximalOvSegmentInl_inr
          left.molecule.data.incidence right.molecule.data.incidence
          segment sourceEdge hmem)
  · rintro ⟨sourceEdge, hmem, hline⟩
    refine ⟨RawIncidence.inlEdge left.molecule.data.incidence
      right.molecule.data.incidence sourceEdge,
      (RawIncidence.mem_disjointUnionMaximalOvSegmentInl_iff
        left.molecule.data.incidence right.molecule.data.incidence
        segment sourceEdge).2 hmem, ?_⟩
    rw [RawIncidence.disjointUnion_lineOfEdge_inl]
    exact congrArg (RawIncidence.inlLine left.molecule.data.incidence
      right.molecule.data.incidence) hline

/-- Edge-on-line for a right injected segment is exact. -/
theorem definition57OneLayerDisjointUnionDeletedEdgeOnLine_inr_iff
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (segment : right.molecule.data.incidence.CSkeletonEdge)
    (line : right.molecule.data.incidence.Line) :
    Definition57DeletedEdgeOnLine
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data
        (RawIncidence.disjointUnionMaximalOvSegmentInr
          left.molecule.data.incidence right.molecule.data.incidence segment)
        (definition57OneLayerDisjointUnionLineEquiv
          left right labelsDisjoint (.inr line)) ↔
      Definition57DeletedEdgeOnLine right.molecule.data segment line := by
  change (∃ unionEdge ∈
      (RawIncidence.disjointUnionMaximalOvSegmentInr
        left.molecule.data.incidence right.molecule.data.incidence
        segment).1,
      (RawIncidence.disjointUnion left.molecule.data.incidence
        right.molecule.data.incidence).lineOfEdge unionEdge =
        RawIncidence.inrLine left.molecule.data.incidence
          right.molecule.data.incidence line) ↔
    Definition57DeletedEdgeOnLine right.molecule.data segment line
  constructor
  · rintro ⟨unionEdge, hmem, hline⟩
    revert hline hmem
    apply RawIncidence.disjointUnion_edge_cases
      left.molecule.data.incidence right.molecule.data.incidence
      (fun unionEdge =>
        unionEdge ∈ (RawIncidence.disjointUnionMaximalOvSegmentInr
          left.molecule.data.incidence right.molecule.data.incidence
          segment).1 →
        (RawIncidence.disjointUnion left.molecule.data.incidence
          right.molecule.data.incidence).lineOfEdge unionEdge =
          RawIncidence.inrLine left.molecule.data.incidence
            right.molecule.data.incidence line →
          Definition57DeletedEdgeOnLine right.molecule.data segment line)
    · intro sourceEdge hmem _
      exact False.elim
        (RawIncidence.not_mem_disjointUnionMaximalOvSegmentInr_inl
          left.molecule.data.incidence right.molecule.data.incidence
          segment sourceEdge hmem)
    · intro sourceEdge hmem hline
      refine ⟨sourceEdge,
        (RawIncidence.mem_disjointUnionMaximalOvSegmentInr_iff
          left.molecule.data.incidence right.molecule.data.incidence
          segment sourceEdge).1 hmem, ?_⟩
      rw [RawIncidence.disjointUnion_lineOfEdge_inr] at hline
      exact (RawIncidence.inrLine left.molecule.data.incidence
        right.molecule.data.incidence).injective hline
  · rintro ⟨sourceEdge, hmem, hline⟩
    refine ⟨RawIncidence.inrEdge left.molecule.data.incidence
      right.molecule.data.incidence sourceEdge,
      (RawIncidence.mem_disjointUnionMaximalOvSegmentInr_iff
        left.molecule.data.incidence right.molecule.data.incidence
        segment sourceEdge).2 hmem, ?_⟩
    rw [RawIncidence.disjointUnion_lineOfEdge_inr]
    exact congrArg (RawIncidence.inrLine left.molecule.data.incidence
      right.molecule.data.incidence) hline

/-- C-atom endpoint incidence is exact for a left injected segment. -/
theorem definition57OneLayerDisjointUnionCAtomIncident_inl_iff
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (atom : left.molecule.data.incidence.CAtom)
    (segment : left.molecule.data.incidence.CSkeletonEdge) :
    Definition57CAtomIncidentToDeletedEdge
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.wellFormed
        (definition57OneLayerDisjointUnionCAtomEquiv
          left right labelsDisjoint (.inl atom))
        (RawIncidence.disjointUnionMaximalOvSegmentInl
          left.molecule.data.incidence right.molecule.data.incidence
          segment) ↔
      Definition57CAtomIncidentToDeletedEdge left.molecule.data
        left.molecule.wellFormed atom segment := by
  unfold Definition57CAtomIncidentToDeletedEdge
  rw [RawIncidence.mem_cSkeletonEndpoints_iff_cSkeletonEdgeIncidentAt,
    RawIncidence.mem_cSkeletonEndpoints_iff_cSkeletonEdgeIncidentAt]
  exact RawIncidence.disjointUnionCSkeletonEdgeIncidentAt_inl_iff
    left.molecule.data.incidence right.molecule.data.incidence segment atom.1

/-- C-atom endpoint incidence is exact for a right injected segment. -/
theorem definition57OneLayerDisjointUnionCAtomIncident_inr_iff
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (atom : right.molecule.data.incidence.CAtom)
    (segment : right.molecule.data.incidence.CSkeletonEdge) :
    Definition57CAtomIncidentToDeletedEdge
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.wellFormed
        (definition57OneLayerDisjointUnionCAtomEquiv
          left right labelsDisjoint (.inr atom))
        (RawIncidence.disjointUnionMaximalOvSegmentInr
          left.molecule.data.incidence right.molecule.data.incidence
          segment) ↔
      Definition57CAtomIncidentToDeletedEdge right.molecule.data
        right.molecule.wellFormed atom segment := by
  unfold Definition57CAtomIncidentToDeletedEdge
  rw [RawIncidence.mem_cSkeletonEndpoints_iff_cSkeletonEdgeIncidentAt,
    RawIncidence.mem_cSkeletonEndpoints_iff_cSkeletonEdgeIncidentAt]
  exact RawIncidence.disjointUnionCSkeletonEdgeIncidentAt_inr_iff
    left.molecule.data.incidence right.molecule.data.incidence segment atom.1

/-- Deleted-edge field of a left reconstruction after embedding its cluster
in the genuine union. -/
def definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inl
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      left cluster reconstructed) :
    reconstructed.data.incidence.CSkeletonEdge ≃
      Definition57ExactClusterDeletedEdge
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)) :=
  realizes.deletedEdgeEquiv.trans
    (definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inl
      left right labelsDisjoint cluster)

/-- Deleted-edge field of a right reconstruction after embedding its cluster
in the genuine union. -/
def definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inr
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      right cluster reconstructed) :
    reconstructed.data.incidence.CSkeletonEdge ≃
      Definition57ExactClusterDeletedEdge
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)) :=
  realizes.deletedEdgeEquiv.trans
    (definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inr
      left right labelsDisjoint cluster)

@[simp]
theorem definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inl_val
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      left cluster reconstructed)
    (edge : reconstructed.data.incidence.CSkeletonEdge) :
    (definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inl
      left right labelsDisjoint cluster reconstructed realizes edge).1 =
      RawIncidence.disjointUnionMaximalOvSegmentInl
        left.molecule.data.incidence right.molecule.data.incidence
        (realizes.deletedEdgeEquiv edge).1 :=
  rfl

@[simp]
theorem definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inr_val
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      right cluster reconstructed)
    (edge : reconstructed.data.incidence.CSkeletonEdge) :
    (definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inr
      left right labelsDisjoint cluster reconstructed realizes edge).1 =
      RawIncidence.disjointUnionMaximalOvSegmentInr
        left.molecule.data.incidence right.molecule.data.incidence
        (realizes.deletedEdgeEquiv edge).1 :=
  rfl

/-- The transported left reconstruction preserves its edge-on-line field. -/
theorem definition57OneLayerDisjointUnionReconstruction_deletedEdgeOnLine_inl_iff
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      left cluster reconstructed)
    (edge : reconstructed.data.incidence.CSkeletonEdge)
    (line : reconstructed.data.incidence.Line) :
    Definition57DeletedEdgeOnLine
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data
        (definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inl
          left right labelsDisjoint cluster reconstructed realizes edge).1
        (definition57OneLayerDisjointUnionReconstructionLineEquiv_inl
          left right labelsDisjoint cluster reconstructed realizes line).1 ↔
      Definition57DeletedEdgeOnLine reconstructed.data edge line := by
  change Definition57DeletedEdgeOnLine
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data
      (RawIncidence.disjointUnionMaximalOvSegmentInl
        left.molecule.data.incidence right.molecule.data.incidence
        (realizes.deletedEdgeEquiv edge).1)
      (definition57OneLayerDisjointUnionLineEquiv
        left right labelsDisjoint (.inl (realizes.lineEquiv line).1)) ↔ _
  exact (definition57OneLayerDisjointUnionDeletedEdgeOnLine_inl_iff
    left right labelsDisjoint (realizes.deletedEdgeEquiv edge).1
      (realizes.lineEquiv line).1).trans
        (realizes.deletedEdgeOnLine_iff edge line).symm

/-- The transported right reconstruction preserves its edge-on-line field. -/
theorem definition57OneLayerDisjointUnionReconstruction_deletedEdgeOnLine_inr_iff
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      right cluster reconstructed)
    (edge : reconstructed.data.incidence.CSkeletonEdge)
    (line : reconstructed.data.incidence.Line) :
    Definition57DeletedEdgeOnLine
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data
        (definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inr
          left right labelsDisjoint cluster reconstructed realizes edge).1
        (definition57OneLayerDisjointUnionReconstructionLineEquiv_inr
          left right labelsDisjoint cluster reconstructed realizes line).1 ↔
      Definition57DeletedEdgeOnLine reconstructed.data edge line := by
  change Definition57DeletedEdgeOnLine
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data
      (RawIncidence.disjointUnionMaximalOvSegmentInr
        left.molecule.data.incidence right.molecule.data.incidence
        (realizes.deletedEdgeEquiv edge).1)
      (definition57OneLayerDisjointUnionLineEquiv
        left right labelsDisjoint (.inr (realizes.lineEquiv line).1)) ↔ _
  exact (definition57OneLayerDisjointUnionDeletedEdgeOnLine_inr_iff
    left right labelsDisjoint (realizes.deletedEdgeEquiv edge).1
      (realizes.lineEquiv line).1).trans
        (realizes.deletedEdgeOnLine_iff edge line).symm

/-- The transported left reconstruction preserves C-atom endpoint
incidence with its deleted edges. -/
theorem definition57OneLayerDisjointUnionReconstruction_cAtomIncident_inl_iff
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster left.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      left cluster reconstructed)
    (atom : reconstructed.data.incidence.CAtom)
    (edge : reconstructed.data.incidence.CSkeletonEdge) :
    Definition57CAtomIncidentToDeletedEdge
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.wellFormed
        (definition57OneLayerDisjointUnionReconstructionCAtomEquiv_inl
          left right labelsDisjoint cluster reconstructed realizes atom).1
        (definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inl
          left right labelsDisjoint cluster reconstructed realizes edge).1 ↔
      Definition57CAtomIncidentToDeletedEdge reconstructed.data
        reconstructed.wellFormed atom edge := by
  change Definition57CAtomIncidentToDeletedEdge
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.wellFormed
      (definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint (.inl (realizes.cAtomEquiv atom).1))
      (RawIncidence.disjointUnionMaximalOvSegmentInl
        left.molecule.data.incidence right.molecule.data.incidence
        (realizes.deletedEdgeEquiv edge).1) ↔ _
  exact (definition57OneLayerDisjointUnionCAtomIncident_inl_iff
    left right labelsDisjoint (realizes.cAtomEquiv atom).1
      (realizes.deletedEdgeEquiv edge).1).trans
        (realizes.cAtomIncident_iff atom edge).symm

/-- The transported right reconstruction preserves C-atom endpoint
incidence with its deleted edges. -/
theorem definition57OneLayerDisjointUnionReconstruction_cAtomIncident_inr_iff
    {N ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (cluster : Definition57ExactCluster right.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell)
    (realizes : Definition57ExactClusterReconstruction
      right cluster reconstructed)
    (atom : reconstructed.data.incidence.CAtom)
    (edge : reconstructed.data.incidence.CSkeletonEdge) :
    Definition57CAtomIncidentToDeletedEdge
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.data
        (definition57OneLayerDisjointUnion
          left right labelsDisjoint).molecule.wellFormed
        (definition57OneLayerDisjointUnionReconstructionCAtomEquiv_inr
          left right labelsDisjoint cluster reconstructed realizes atom).1
        (definition57OneLayerDisjointUnionReconstructionDeletedEdgeEquiv_inr
          left right labelsDisjoint cluster reconstructed realizes edge).1 ↔
      Definition57CAtomIncidentToDeletedEdge reconstructed.data
        reconstructed.wellFormed atom edge := by
  change Definition57CAtomIncidentToDeletedEdge
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.wellFormed
      (definition57OneLayerDisjointUnionCAtomEquiv
        left right labelsDisjoint (.inr (realizes.cAtomEquiv atom).1))
      (RawIncidence.disjointUnionMaximalOvSegmentInr
        left.molecule.data.incidence right.molecule.data.incidence
        (realizes.deletedEdgeEquiv edge).1) ↔ _
  exact (definition57OneLayerDisjointUnionCAtomIncident_inr_iff
    left right labelsDisjoint (realizes.cAtomEquiv atom).1
      (realizes.deletedEdgeEquiv edge).1).trans
        (realizes.cAtomIncident_iff atom edge).symm

/-! ## Source component to the actual all-O-deleted target -/

/-- A left source cluster's deleted edges are exactly the raw edges in the
corresponding cluster of any certified all-O-deleted union target.  The map
first performs the literal segment injection proved above and then the
canonical source-to-target segment transport. -/
def definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (globalDeletion : AllODeletedCMolecule
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data)
    (cluster : Definition57ExactCluster left.molecule) :
    Definition57ExactClusterDeletedEdge left cluster ≃
      Definition57DeletedTargetClusterEdge globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion
          (definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint (.inl cluster))) :=
  (definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inl
    left right labelsDisjoint cluster).trans
      (definition57ExactClusterSourceDeletedEdgeTargetEquiv
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        globalDeletion
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inl cluster)))

/-- Right-source analogue of the component-to-target deleted-edge
equivalence. -/
def definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (globalDeletion : AllODeletedCMolecule
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data)
    (cluster : Definition57ExactCluster right.molecule) :
    Definition57ExactClusterDeletedEdge right cluster ≃
      Definition57DeletedTargetClusterEdge globalDeletion.target
        (definition57AllODeletionCluster globalDeletion.deletion
          (definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint (.inr cluster))) :=
  (definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inr
    left right labelsDisjoint cluster).trans
      (definition57ExactClusterSourceDeletedEdgeTargetEquiv
        (definition57OneLayerDisjointUnion left right labelsDisjoint)
        globalDeletion
        (definition57OneLayerDisjointUnionExactClusterEquiv
          left right labelsDisjoint (.inr cluster)))

/-- In a terminal C-molecule, images of any two representatives of one
source maximal segment are literally the same target raw edge. -/
theorem definition57AllODeletionEdgeMap_eq_of_mem_maximalOvSegment
    {source : MoleculeData}
    (globalDeletion : AllODeletedCMolecule source)
    (segment : source.incidence.CSkeletonEdge)
    {first second : source.incidence.Edge}
    (hfirst : first ∈ segment.1) (hsecond : second ∈ segment.1) :
    definition57AllODeletionEdgeMap globalDeletion.deletion first =
      definition57AllODeletionEdgeMap globalDeletion.deletion second := by
  have hfirstTarget :
      definition57AllODeletionEdgeMap globalDeletion.deletion first ∈
        (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion segment).1 :=
    definition57AllODeletion_mem_cSkeletonEdgeEquiv
      globalDeletion.deletion segment hfirst
  have hsecondTarget :
      definition57AllODeletionEdgeMap globalDeletion.deletion second ∈
        (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion segment).1 :=
    definition57AllODeletion_mem_cSkeletonEdgeEquiv
      globalDeletion.deletion segment hsecond
  have hsame := RawIncidence.sameMaximalOvSegment_of_mem_maximalOvSegment
      globalDeletion.target.incidence
      (AllODeletion.cSkeletonEdgeEquiv globalDeletion.deletion segment)
      hfirstTarget hsecondTarget
  exact (globalDeletion.isCMolecule.sameMaximalOvSegment_iff_eq _ _).mp hsame

/-- Representative formula for the left component-to-target map.  The
chosen representative is chosen from the actual injected union segment,
exactly as required by `Definition57ExactClusterReconstruction`. -/
theorem definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inl_map
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (globalDeletion : AllODeletedCMolecule
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data)
    (cluster : Definition57ExactCluster left.molecule)
    (edge : Definition57ExactClusterDeletedEdge left cluster) :
    (definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inl
      left right labelsDisjoint globalDeletion cluster edge).1 =
      definition57AllODeletionEdgeMap globalDeletion.deletion
        (Classical.choose
          (definition57OneLayerDisjointUnionClusterDeletedEdgeInl
            left right labelsDisjoint cluster edge).1.nonempty) := by
  exact definition57ExactClusterSourceDeletedEdgeTargetEquiv_map
    (definition57OneLayerDisjointUnion left right labelsDisjoint)
    globalDeletion
    (definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint (.inl cluster))
    (definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inl
      left right labelsDisjoint cluster edge)

/-- Representative formula for the right component-to-target map. -/
theorem definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inr_map
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (globalDeletion : AllODeletedCMolecule
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data)
    (cluster : Definition57ExactCluster right.molecule)
    (edge : Definition57ExactClusterDeletedEdge right cluster) :
    (definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inr
      left right labelsDisjoint globalDeletion cluster edge).1 =
      definition57AllODeletionEdgeMap globalDeletion.deletion
        (Classical.choose
          (definition57OneLayerDisjointUnionClusterDeletedEdgeInr
            left right labelsDisjoint cluster edge).1.nonempty) := by
  exact definition57ExactClusterSourceDeletedEdgeTargetEquiv_map
    (definition57OneLayerDisjointUnion left right labelsDisjoint)
    globalDeletion
    (definition57OneLayerDisjointUnionExactClusterEquiv
      left right labelsDisjoint (.inr cluster))
    (definition57OneLayerDisjointUnionClusterDeletedEdgeEquiv_inr
      left right labelsDisjoint cluster edge)

/-- The left component-to-target map can use the literal injected image of
the source component's chosen segment representative. -/
theorem definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inl_map_source
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (globalDeletion : AllODeletedCMolecule
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data)
    (cluster : Definition57ExactCluster left.molecule)
    (edge : Definition57ExactClusterDeletedEdge left cluster) :
    (definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inl
      left right labelsDisjoint globalDeletion cluster edge).1 =
      definition57AllODeletionEdgeMap globalDeletion.deletion
        (RawIncidence.inlEdge left.molecule.data.incidence
          right.molecule.data.incidence
          (Classical.choose edge.1.nonempty)) := by
  rw [definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inl_map]
  apply definition57AllODeletionEdgeMap_eq_of_mem_maximalOvSegment
    globalDeletion
    (definition57OneLayerDisjointUnionClusterDeletedEdgeInl
      left right labelsDisjoint cluster edge).1
  · exact Classical.choose_spec
      (definition57OneLayerDisjointUnionClusterDeletedEdgeInl
        left right labelsDisjoint cluster edge).1.nonempty
  · exact (RawIncidence.mem_disjointUnionMaximalOvSegmentInl_iff
      left.molecule.data.incidence right.molecule.data.incidence edge.1
      (Classical.choose edge.1.nonempty)).2
        (Classical.choose_spec edge.1.nonempty)

/-- The right component-to-target map can use the literal injected image of
the source component's chosen segment representative. -/
theorem definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inr_map_source
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (globalDeletion : AllODeletedCMolecule
      (definition57OneLayerDisjointUnion
        left right labelsDisjoint).molecule.data)
    (cluster : Definition57ExactCluster right.molecule)
    (edge : Definition57ExactClusterDeletedEdge right cluster) :
    (definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inr
      left right labelsDisjoint globalDeletion cluster edge).1 =
      definition57AllODeletionEdgeMap globalDeletion.deletion
        (RawIncidence.inrEdge left.molecule.data.incidence
          right.molecule.data.incidence
          (Classical.choose edge.1.nonempty)) := by
  rw [definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inr_map]
  apply definition57AllODeletionEdgeMap_eq_of_mem_maximalOvSegment
    globalDeletion
    (definition57OneLayerDisjointUnionClusterDeletedEdgeInr
      left right labelsDisjoint cluster edge).1
  · exact Classical.choose_spec
      (definition57OneLayerDisjointUnionClusterDeletedEdgeInr
        left right labelsDisjoint cluster edge).1.nonempty
  · exact (RawIncidence.mem_disjointUnionMaximalOvSegmentInr_iff
      left.molecule.data.incidence right.molecule.data.incidence edge.1
      (Classical.choose edge.1.nonempty)).2
        (Classical.choose_spec edge.1.nonempty)

/-- Instantiate the left component-to-target map with the genuine combined
deletion sequence constructed by the disjoint-union O-deletion module. -/
def definition57OneLayerDisjointUnionCanonicalSourceDeletedEdgeTargetEquiv_inl
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (leftDeletion : AllODeletedCMolecule left.molecule.data)
    (rightDeletion : AllODeletedCMolecule right.molecule.data)
    (cluster : Definition57ExactCluster left.molecule) :
    Definition57ExactClusterDeletedEdge left cluster ≃
      Definition57DeletedTargetClusterEdge
        (definition57OneLayerDisjointUnionGlobalDeletion
          left right labelsDisjoint leftDeletion rightDeletion).target
        (definition57AllODeletionCluster
          (definition57OneLayerDisjointUnionGlobalDeletion
            left right labelsDisjoint leftDeletion rightDeletion).deletion
          (definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint (.inl cluster))) :=
  definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inl
    left right labelsDisjoint
      (definition57OneLayerDisjointUnionGlobalDeletion
        left right labelsDisjoint leftDeletion rightDeletion) cluster

/-- Instantiate the right component-to-target map with the genuine combined
deletion sequence constructed by the disjoint-union O-deletion module. -/
def definition57OneLayerDisjointUnionCanonicalSourceDeletedEdgeTargetEquiv_inr
    {ell : ℕ} (left right : Definition57OneLayerMolecule ell)
    (labelsDisjoint : Disjoint left.molecule.labels.labelSet
      right.molecule.labels.labelSet)
    (leftDeletion : AllODeletedCMolecule left.molecule.data)
    (rightDeletion : AllODeletedCMolecule right.molecule.data)
    (cluster : Definition57ExactCluster right.molecule) :
    Definition57ExactClusterDeletedEdge right cluster ≃
      Definition57DeletedTargetClusterEdge
        (definition57OneLayerDisjointUnionGlobalDeletion
          left right labelsDisjoint leftDeletion rightDeletion).target
        (definition57AllODeletionCluster
          (definition57OneLayerDisjointUnionGlobalDeletion
            left right labelsDisjoint leftDeletion rightDeletion).deletion
          (definition57OneLayerDisjointUnionExactClusterEquiv
            left right labelsDisjoint (.inr cluster))) :=
  definition57OneLayerDisjointUnionClusterSourceDeletedEdgeTargetEquiv_inr
    left right labelsDisjoint
      (definition57OneLayerDisjointUnionGlobalDeletion
        left right labelsDisjoint leftDeletion rightDeletion) cluster

/-!
This closes the maximal-segment, cluster-owned deleted-edge,
edge-on-line, C-atom endpoint, and `sourceDeletedEdgeTargetEquiv` fields at
the component level.  A full
`Definition57ExactClusterReconstructionFamily` still additionally needs
equivalences from the reused standalone component to the concrete terminal
carrier chosen recursively by `AllODeletion.disjointUnionToCMolecule` for
raw atoms, edges, ports, lines, ends, and initial links, together with all
their commuting laws.  The existing terminal normal-form theorem only
identifies C-atoms and C-skeleton edges unconditionally; its full
`MoleculeDataIso` remains conditional on a local diamond criterion.  This
file therefore does not identify those stronger terminal presentations.
-/

end

end Boltzmann.HardSphere
