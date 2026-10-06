module

public import Boltzmann.HardSphere.Definition529ActualComponentCarrierBoundary

/-!
# Actual component cluster transport on the original physical carrier

The complete-component restriction underlying Definition 5.14 identifies its
deleted clusters with the literal fiber of the original retained deleted
clusters. This is the existing edge-quotient equivalence, not a cardinality
replacement. Its exact line reader yields a line equivalence between every
new component reconstruction and the original supplied reconstruction.

Both reconstruction certificates preserve the original particle labels.
Consequently the corresponding reconstructed clusters have exactly the same
particle subsets of the ORIGINAL `[N]`. The construction includes empty
residual slots and does not require that the independently chosen complete
O-deletions commute.

Only the actual line correspondence and physical support equality are
asserted here. No full molecule-data isomorphism, reduction-indicator
comparison, prescribed-flow covariance, certified-order factorization, or
equation-(5.14)/(5.59) identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))

/-- The actual local deleted clusters are exactly the ORIGINAL retained
deleted clusters whose complete-component owners belong to this slot. -/
def retainedActualComponentClusterEquiv :
    Definition57ExactCluster
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part).molecule ≃
      {cluster : Definition57ExactCluster realization.retained.molecule //
        definition57ExactComponentOfCluster realization.retained.molecule cluster ∈
          definition514ActualComponentSet realization.retainedExactFAtRoot Hprev part} :=
  (definition514ActualComponentRestriction
    realization.retainedExactFAtRoot Hprev part).deletedClusterEquivSelectedSource

/-- The cluster equivalence reads the actual original owner of the canonical
local line embedding, including atom-free lines. -/
theorem retainedActualComponentClusterEquiv_clusterOfLine
    (line : (definition514ActualComponentOneLayerMolecule
      realization.retainedExactFAtRoot Hprev part).molecule.data.incidence.Line) :
    (realization.retainedActualComponentClusterEquiv Hprev part
      (definition57ExactClusterOfLine
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part).molecule line)).1 =
      definition57ExactClusterOfLine realization.retained.molecule
        (definition514ComponentLineEmbedding
          realization.retainedExactFAtRoot Hprev part line) := by
  let restriction := definition514ActualComponentRestriction
    realization.retainedExactFAtRoot Hprev part
  have htransport := congrArg
    (fun cluster : ComponentRestrictionDeletedCluster
        realization.retained.molecule.data
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev part) =>
      cluster.1)
    (restriction.deletedClusterEquivSelectedSource_lineEquiv
      (restriction.lineEquiv.symm line))
  rw [restriction.lineEquiv.apply_symm_apply] at htransport
  change (realization.retainedActualComponentClusterEquiv Hprev part
      (definition57ExactClusterOfLine
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part).molecule line)).1 =
    definition57ExactClusterOfLine realization.retained.molecule
      (restriction.lineEquiv.symm line).1 at htransport
  rw [definition514ActualComponentRestriction_line_source] at htransport
  exact htransport

/-- Exact line-fiber transport over the genuine deleted-cluster map. The
forward function is literally the canonical component line embedding. -/
def retainedActualComponentClusterLineEquiv
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule) :
    Definition57ExactClusterLine
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part) cluster ≃
      Definition57ExactClusterLine realization.retained
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1 :=
  Equiv.ofBijective
    (fun line : Definition57ExactClusterLine
        (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part) cluster =>
      ⟨definition514ComponentLineEmbedding
      realization.retainedExactFAtRoot Hprev part line.1, by
        rw [← realization.retainedActualComponentClusterEquiv_clusterOfLine
          Hprev part line.1, line.2]⟩)
    ⟨by
      intro first second heq
      apply Subtype.ext
      exact (definition514ComponentLineEmbedding
        realization.retainedExactFAtRoot Hprev part).injective
          (congrArg (fun line : Definition57ExactClusterLine realization.retained
            (realization.retainedActualComponentClusterEquiv Hprev part cluster).1 =>
              line.1) heq), by
      intro sourceLine
      have howner : definition57ExactComponentOfLine
          realization.retained.molecule sourceLine.1 ∈
            definition514ActualComponentSet
              realization.retainedExactFAtRoot Hprev part := by
        rw [← definition57ExactComponentOfCluster_clusterOfLine, sourceLine.2]
        exact (realization.retainedActualComponentClusterEquiv Hprev part cluster).2
      have hsupport : sourceLine.1 ∈ definition514ComponentLineSupport
          realization.retainedExactFAtRoot Hprev part := by
        apply (definition514ComponentLine_mem_support_iff_retained
          realization.retainedExactFAtRoot Hprev part sourceLine.1).mpr
        exact (realization.retained.molecule.data.mem_linesInMoleculeComponents_iff
          realization.retained.molecule.wellFormed.lineEndWellFormed _ _).mpr howner
      obtain ⟨localLine, hlocalLine⟩ := hsupport
      have hcluster : definition57ExactClusterOfLine
          (definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev part).molecule localLine = cluster := by
        apply (realization.retainedActualComponentClusterEquiv Hprev part).injective
        apply Subtype.ext
        rw [realization.retainedActualComponentClusterEquiv_clusterOfLine,
          hlocalLine]
        exact sourceLine.2
      refine ⟨⟨localLine, hcluster⟩, ?_⟩
      exact Subtype.ext hlocalLine⟩

/-- The line-fiber map retains the exact canonical line decoder. -/
@[simp]
theorem retainedActualComponentClusterLineEquiv_apply_val
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule)
    (line : Definition57ExactClusterLine
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part) cluster) :
    (realization.retainedActualComponentClusterLineEquiv
      Hprev part cluster line).1 =
      definition514ComponentLineEmbedding
        realization.retainedExactFAtRoot Hprev part line.1 :=
  rfl

/-- The two actual reconstruction certificates induce a genuine line
equivalence; the original reconstruction remains entirely arbitrary. -/
def retainedActualComponentReconstructedLineEquiv
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule) :
    ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        cluster).data.incidence.Line ≃
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
          ).data.incidence.Line :=
  ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.realizes
    cluster).lineEquiv.trans
      ((realization.retainedActualComponentClusterLineEquiv Hprev part cluster).trans
        (realization.equation510Boundary.clusters.realizes
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
            ).lineEquiv.symm)

/-- Reconstruction transport commutes with the ORIGINAL retained source
line, not only with a normalized label or a line count. -/
theorem retainedActualComponentReconstructedLineEquiv_source
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule)
    (line : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Line) :
    ((realization.equation510Boundary.clusters.realizes
      (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).lineEquiv
        (realization.retainedActualComponentReconstructedLineEquiv
          Hprev part cluster line)).1 =
      definition514ComponentLineEmbedding
        realization.retainedExactFAtRoot Hprev part
        (((realization.retainedActualComponentCarrierBoundary Hprev part
          ).clusters.realizes cluster).lineEquiv line).1 := by
  change ((realization.equation510Boundary.clusters.realizes
      (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).lineEquiv
    ((realization.equation510Boundary.clusters.realizes
      (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).lineEquiv.symm
        (realization.retainedActualComponentClusterLineEquiv Hprev part cluster
          (((realization.retainedActualComponentCarrierBoundary Hprev part
            ).clusters.realizes cluster).lineEquiv line)))).1 = _
  simp only [Equiv.apply_symm_apply,
    retainedActualComponentClusterLineEquiv_apply_val]

/-- Corresponding reconstructed lines carry the same actual one-based
particle label in `[N]`, derived from both reconstruction certificates. -/
theorem retainedActualComponentReconstructedLineEquiv_particleLabel
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule)
    (line : ((realization.retainedActualComponentCarrierBoundary Hprev part
      ).clusters.molecule cluster).data.incidence.Line) :
    ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        cluster).particleLabel line =
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
          ).particleLabel
        (realization.retainedActualComponentReconstructedLineEquiv
          Hprev part cluster line) := by
  apply Subtype.ext
  calc
    _ = (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).labels
        (((realization.retainedActualComponentCarrierBoundary Hprev part
          ).clusters.realizes cluster).lineEquiv line).1 :=
      ((realization.retainedActualComponentCarrierBoundary Hprev part
        ).clusters.realizes cluster).label_eq line
    _ = realization.retained.molecule.labels
        (definition514ComponentLineEmbedding realization.retainedExactFAtRoot Hprev part
          (((realization.retainedActualComponentCarrierBoundary Hprev part
            ).clusters.realizes cluster).lineEquiv line).1) :=
      (definition514ComponentLineEmbedding_label
        realization.retainedExactFAtRoot Hprev part _).symm
    _ = realization.retained.molecule.labels
        (((realization.equation510Boundary.clusters.realizes
          (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).lineEquiv
            (realization.retainedActualComponentReconstructedLineEquiv
              Hprev part cluster line)).1) :=
      congrArg realization.retained.molecule.labels
        (realization.retainedActualComponentReconstructedLineEquiv_source
          Hprev part cluster line).symm
    _ = _ := (realization.equation510Boundary.clusters.realizes
      (realization.retainedActualComponentClusterEquiv Hprev part cluster).1).label_eq
        (realization.retainedActualComponentReconstructedLineEquiv
          Hprev part cluster line) |>.symm

/-- The independently reconstructed local and original clusters have
literally identical particle supports in the original ambient `[N]`.
This does not assert any stronger molecule-data or dynamics equivalence. -/
theorem retainedActualComponentCluster_particleSet_eq
    (cluster : Definition57ExactCluster
      (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part).molecule) :
    ((realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule
        cluster).particleSet =
      (realization.equation510Boundary.clusters.molecule
        (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
          ).particleSet := by
  let localCluster :=
    (realization.retainedActualComponentCarrierBoundary Hprev part).clusters.molecule cluster
  let sourceCluster := realization.equation510Boundary.clusters.molecule
    (realization.retainedActualComponentClusterEquiv Hprev part cluster).1
  let lineEquiv := realization.retainedActualComponentReconstructedLineEquiv
    Hprev part cluster
  have hlabel (line : localCluster.data.incidence.Line) :
      localCluster.particleLabel line = sourceCluster.particleLabel (lineEquiv line) :=
    realization.retainedActualComponentReconstructedLineEquiv_particleLabel
      Hprev part cluster line
  apply Finset.ext
  intro label
  constructor
  · intro hmem
    let line := localCluster.lineLabelEquiv.symm ⟨label, hmem⟩
    have hlocal : localCluster.particleLabel line = label :=
      congrArg (fun entry : Definition51SubsetLabel localCluster.particleSet => entry.1)
        (localCluster.lineLabelEquiv.apply_symm_apply ⟨label, hmem⟩)
    have hsource : sourceCluster.particleLabel (lineEquiv line) = label :=
      (hlabel line).symm.trans hlocal
    rw [← hsource]
    exact sourceCluster.particleLabel_mem _
  · intro hmem
    let line := sourceCluster.lineLabelEquiv.symm ⟨label, hmem⟩
    have hsource : sourceCluster.particleLabel line = label :=
      congrArg (fun entry : Definition51SubsetLabel sourceCluster.particleSet => entry.1)
        (sourceCluster.lineLabelEquiv.apply_symm_apply ⟨label, hmem⟩)
    have hlocal : localCluster.particleLabel (lineEquiv.symm line) = label := by
      rw [hlabel, lineEquiv.apply_symm_apply]
      exact hsource
    rw [← hlocal]
    exact localCluster.particleLabel_mem _

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
