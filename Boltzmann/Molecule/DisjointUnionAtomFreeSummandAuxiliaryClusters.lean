module

public import Boltzmann.Molecule.DisjointUnionAtomFreeSummandLayerClusters

/-!
# Auxiliary layer-cluster graph under the atom-free coproduct

This file transports deleted O-atoms, serial O-line branches, and the
auxiliary layer-cluster multigraph across the coproduct with one atom-free
line.  The O-atom and layer-O-atom carriers are explicitly equivalent.  Every
target serial passage and O-line branch through a named source atom is proved
source-named, so the universal branch clause in `LayerOAtomJoinsClusters` is
preserved and reflected rather than weakened to two selected branches.

The resulting iff identifies the exact auxiliary-edge subtype.  Its chosen
unordered endpoints are the image of the source endpoints, yielding a
carrier-exact finite multigraph isomorphism and a two-sided forest theorem.
Together with the three numerical equalities from the layer-cluster module,
this constructs all four fields of `AtomFreeSummandPreservesClusterData`
without a strict-layer, representative, or additional cluster hypothesis.

The equivalences below name every implementation carrier explicitly.  They
do not identify the auxiliary cluster graph with the distinct layer
C-skeleton bond graph.  This module does not separately transport the bottom
initial-link graph, construct a Definition-3.20 representative, or assert a
paper-level finiteness or infinitude conclusion.

Paper map: Definition 3.10, printed page 28 (with Figure 6 on printed page
29), defines deletion of O-atoms without breaking particle lines or
ov-segments; Definition 3.11, printed page 29, defines both the clusters and
the auxiliary graph whose edge identities are joining O-atoms; and Definition
3.20(1a) and (1c), printed page 31, use the three numerical cluster bounds and
the auxiliary cluster-graph forest condition.  The subtype edge carriers,
selected `Sym2` endpoints, and finite multigraph isomorphism are explicit
derived Lean representations of those paper objects.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open RawIncidence
open Boltzmann.Combinatorics

variable (M : MoleculeData)

/-! ## The auxiliary layer-cluster graph -/

/-- Exact equivalence of deleted O-atoms. -/
noncomputable def oAtomEquiv_withAtomFreeLine :
    M.incidence.OAtom ≃ M.withAtomFreeLine.incidence.OAtom :=
  Equiv.subtypeEquiv (atomEquiv M) fun atom ↦
    (iff_of_eq (congrArg (fun kind ↦ kind = AtomKind.O)
      (disjointUnion_atomKind_inl M.incidence
        (emptyLineData M.layers.bounds).incidence atom))).symm

@[simp]
theorem oAtomEquiv_withAtomFreeLine_val (atom : M.incidence.OAtom) :
    (oAtomEquiv_withAtomFreeLine M atom).1 = atomEquiv M atom.1 :=
  rfl

/-- Exact equivalence of O-atoms belonging to one layer. -/
noncomputable def layerOAtomEquiv_withAtomFreeLine
    (layer : AtomLayer M.layers.bounds) :
    M.LayerOAtom layer ≃ M.withAtomFreeLine.LayerOAtom layer :=
  Equiv.subtypeEquiv (oAtomEquiv_withAtomFreeLine M) fun atom ↦
    (iff_of_eq (congrArg (fun target ↦ target = layer)
      (disjointUnionLayers_atomLayer_inl M
        (emptyLineData M.layers.bounds) rfl atom.1))).symm

@[simp]
theorem layerOAtomEquiv_withAtomFreeLine_val
    (layer : AtomLayer M.layers.bounds) (atom : M.LayerOAtom layer) :
    (layerOAtomEquiv_withAtomFreeLine M layer atom).1.1 =
      atomEquiv M atom.1.1 :=
  rfl

@[simp]
theorem cSkeletonEdgeMap_withAtomFreeLine_maximalOvSegmentOf
    (edge : M.incidence.Edge) :
    cSkeletonEdgeMap_withAtomFreeLine M
        (M.incidence.maximalOvSegmentOf edge) =
      M.withAtomFreeLine.incidence.maximalOvSegmentOf
        (sourceEdgeMap_withAtomFreeLine M edge) := by
  apply Subtype.ext
  exact (maximalOvSegmentEdges_inl M edge).symm

/-- Reaching a retained layer C-endpoint along a named branch is preserved
and reflected exactly. -/
theorem layerBranchReachesCAtom_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (lower : M.incidence.Edge)
    (segment : M.incidence.CSkeletonEdge) (cAtom : M.LayerCAtom layer) :
    M.withAtomFreeLine.LayerBranchReachesCAtom hunion layer
        (sourceEdgeMap_withAtomFreeLine M lower)
        (cSkeletonEdgeMap_withAtomFreeLine M segment)
        (layerCAtomEquiv M layer cAtom) ↔
      M.LayerBranchReachesCAtom h layer lower segment cAtom := by
  unfold LayerBranchReachesCAtom
  rw [orientedCSkeletonEdge_withAtomFreeLine M h hunion]
  let sourceOriented := M.incidence.orientedCSkeletonEdge
    h.linePathWellFormed segment
  change
    ((M.withAtomFreeLine.incidence.EdgeAtAtomOnSide
          (atomEquiv M cAtom.1.1) .top
          (ovSegmentMap_withAtomFreeLine M sourceOriented).firstEdge ∧
        M.withAtomFreeLine.SameLayerOvSegment layer
          (sourceEdgeMap_withAtomFreeLine M lower)
          (ovSegmentMap_withAtomFreeLine M sourceOriented).firstEdge) ∨
      (M.withAtomFreeLine.incidence.EdgeAtAtomOnSide
          (atomEquiv M cAtom.1.1) .bottom
          (ovSegmentMap_withAtomFreeLine M sourceOriented).lastEdge ∧
        M.withAtomFreeLine.SameLayerOvSegment layer
          (sourceEdgeMap_withAtomFreeLine M lower)
          (ovSegmentMap_withAtomFreeLine M sourceOriented).lastEdge)) ↔
    ((M.incidence.EdgeAtAtomOnSide cAtom.1.1 .top
          sourceOriented.firstEdge ∧
        M.SameLayerOvSegment layer lower sourceOriented.firstEdge) ∨
      (M.incidence.EdgeAtAtomOnSide cAtom.1.1 .bottom
          sourceOriented.lastEdge ∧
        M.SameLayerOvSegment layer lower sourceOriented.lastEdge))
  rw [
    ovSegmentMap_withAtomFreeLine_firstEdge,
    ovSegmentMap_withAtomFreeLine_lastEdge,
    edgeAtAtomOnSide_withAtomFreeLine_iff M cAtom.1.1 .top,
    edgeAtAtomOnSide_withAtomFreeLine_iff M cAtom.1.1 .bottom,
    sameLayerOvSegment_withAtomFreeLine_iff M layer lower,
    sameLayerOvSegment_withAtomFreeLine_iff M layer lower]

/-! ## Serial branches through retained layer O-atoms -/

/-- A serial passage through a retained source atom has uniquely source-named
edges and reflects to a source serial passage. -/
theorem serialAt_withAtomFreeLine_cases
    (atom : M.incidence.Atom)
    (lower upper : M.withAtomFreeLine.incidence.Edge)
    (hserial : M.withAtomFreeLine.incidence.SerialAt
      (atomEquiv M atom) lower upper) :
    ∃ sourceLower sourceUpper : M.incidence.Edge,
      lower = sourceEdgeMap_withAtomFreeLine M sourceLower ∧
        upper = sourceEdgeMap_withAtomFreeLine M sourceUpper ∧
          M.incidence.SerialAt atom sourceLower sourceUpper := by
  obtain ⟨sourceLower, rfl, hsourceLower⟩ :=
    edgeAtAtomOnSide_withAtomFreeLine_cases
      M atom .bottom lower hserial.1
  obtain ⟨sourceUpper, rfl, hsourceUpper⟩ :=
    edgeAtAtomOnSide_withAtomFreeLine_cases
      M atom .top upper hserial.2.1
  refine ⟨sourceLower, sourceUpper, rfl, rfl,
    hsourceLower, hsourceUpper, ?_⟩
  apply sourceLineMap_withAtomFreeLine_injective M
  calc
    sourceLineMap_withAtomFreeLine M (M.incidence.lineOfEdge sourceLower) =
        M.withAtomFreeLine.incidence.lineOfEdge
          (sourceEdgeMap_withAtomFreeLine M sourceLower) :=
      (disjointUnion_lineOfEdge_inl M.incidence
        (emptyLineData M.layers.bounds).incidence sourceLower).symm
    _ = M.withAtomFreeLine.incidence.lineOfEdge
          (sourceEdgeMap_withAtomFreeLine M sourceUpper) := hserial.2.2
    _ = sourceLineMap_withAtomFreeLine M (M.incidence.lineOfEdge sourceUpper) :=
      disjointUnion_lineOfEdge_inl M.incidence
        (emptyLineData M.layers.bounds).incidence sourceUpper

/-- Named serial passages are preserved and reflected exactly. -/
theorem serialAt_withAtomFreeLine_iff
    (atom : M.incidence.Atom) (lower upper : M.incidence.Edge) :
    M.withAtomFreeLine.incidence.SerialAt (atomEquiv M atom)
        (sourceEdgeMap_withAtomFreeLine M lower) (sourceEdgeMap_withAtomFreeLine M upper) ↔
      M.incidence.SerialAt atom lower upper := by
  constructor
  · intro hserial
    obtain ⟨sourceLower, sourceUpper, hlower, hupper, hsource⟩ :=
      serialAt_withAtomFreeLine_cases M atom
        (sourceEdgeMap_withAtomFreeLine M lower) (sourceEdgeMap_withAtomFreeLine M upper) hserial
    have hlower' : lower = sourceLower :=
      sourceEdgeMap_withAtomFreeLine_injective M hlower
    have hupper' : upper = sourceUpper :=
      sourceEdgeMap_withAtomFreeLine_injective M hupper
    rwa [hlower', hupper']
  · exact disjointUnion_serialAt_inl M.incidence
      (emptyLineData M.layers.bounds).incidence

/-- Every branch through a retained layer O-atom is source-named; the added
atom-free line cannot be such a branch. -/
theorem oLineBranch_withAtomFreeLine_cases
    (layer : AtomLayer M.layers.bounds) (atom : M.LayerOAtom layer)
    (targetLine : M.withAtomFreeLine.incidence.Line)
    (hbranch : M.withAtomFreeLine.incidence.OLineBranch
      (layerOAtomEquiv_withAtomFreeLine M layer atom).1 targetLine) :
    ∃ sourceLine : M.incidence.Line,
      targetLine = sourceLineMap_withAtomFreeLine M sourceLine ∧
        M.incidence.OLineBranch atom.1 sourceLine := by
  rcases hbranch with ⟨lower, upper, hserial, hline⟩
  obtain ⟨sourceLower, sourceUpper, rfl, rfl, hsourceSerial⟩ :=
    serialAt_withAtomFreeLine_cases M atom.1.1 lower upper hserial
  refine ⟨M.incidence.lineOfEdge sourceLower, ?_,
    sourceLower, sourceUpper, hsourceSerial, rfl⟩
  calc
    targetLine = M.withAtomFreeLine.incidence.lineOfEdge
        (sourceEdgeMap_withAtomFreeLine M sourceLower) := hline.symm
    _ = sourceLineMap_withAtomFreeLine M (M.incidence.lineOfEdge sourceLower) :=
      disjointUnion_lineOfEdge_inl M.incidence
        (emptyLineData M.layers.bounds).incidence sourceLower

/-- The branch predicate is exact on a named source line. -/
theorem oLineBranch_withAtomFreeLine_iff
    (layer : AtomLayer M.layers.bounds) (atom : M.LayerOAtom layer)
    (line : M.incidence.Line) :
    M.withAtomFreeLine.incidence.OLineBranch
        (layerOAtomEquiv_withAtomFreeLine M layer atom).1
        (sourceLineMap_withAtomFreeLine M line) ↔
      M.incidence.OLineBranch atom.1 line := by
  constructor
  · intro hbranch
    obtain ⟨sourceLine, hline, hsource⟩ :=
      oLineBranch_withAtomFreeLine_cases M layer atom
        (sourceLineMap_withAtomFreeLine M line) hbranch
    have : line = sourceLine :=
      sourceLineMap_withAtomFreeLine_injective M hline
    rwa [this]
  · rintro ⟨lower, upper, hserial, hline⟩
    refine ⟨sourceEdgeMap_withAtomFreeLine M lower, sourceEdgeMap_withAtomFreeLine M upper,
      (serialAt_withAtomFreeLine_iff M atom.1.1 lower upper).mpr hserial,
      ?_⟩
    calc
      M.withAtomFreeLine.incidence.lineOfEdge (sourceEdgeMap_withAtomFreeLine M lower) =
          sourceLineMap_withAtomFreeLine M (M.incidence.lineOfEdge lower) :=
        disjointUnion_lineOfEdge_inl M.incidence
          (emptyLineData M.layers.bounds).incidence lower
      _ = sourceLineMap_withAtomFreeLine M line := congrArg (sourceLineMap_withAtomFreeLine M) hline

/-- Meeting a corresponding layer cluster along a named serial branch is
preserved and reflected exactly. -/
theorem layerOLineBranchMeetsCluster_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (atom : M.LayerOAtom layer)
    (line : M.incidence.Line) (cluster : M.LayerCluster h layer) :
    M.withAtomFreeLine.LayerOLineBranchMeetsCluster hunion layer
        (layerOAtomEquiv_withAtomFreeLine M layer atom)
        (sourceLineMap_withAtomFreeLine M line)
        (layerClusterEquiv_withAtomFreeLine M h hunion layer cluster) ↔
      M.LayerOLineBranchMeetsCluster h layer atom line cluster := by
  constructor
  · rintro ⟨targetLower, targetUpper, htargetSerial, htargetLine,
      targetCAtom, htargetCluster, htargetReach⟩
    obtain ⟨sourceLower, sourceUpper, rfl, rfl, hsourceSerial⟩ :=
      serialAt_withAtomFreeLine_cases M atom.1.1
        targetLower targetUpper htargetSerial
    let sourceCAtom := (layerCAtomEquiv M layer).symm targetCAtom
    have hCAtom : layerCAtomEquiv M layer sourceCAtom = targetCAtom :=
      (layerCAtomEquiv M layer).apply_symm_apply targetCAtom
    have hsourceLine : M.incidence.lineOfEdge sourceLower = line := by
      apply sourceLineMap_withAtomFreeLine_injective M
      calc
        sourceLineMap_withAtomFreeLine M (M.incidence.lineOfEdge sourceLower) =
            M.withAtomFreeLine.incidence.lineOfEdge
              (sourceEdgeMap_withAtomFreeLine M sourceLower) :=
          (disjointUnion_lineOfEdge_inl M.incidence
            (emptyLineData M.layers.bounds).incidence sourceLower).symm
        _ = sourceLineMap_withAtomFreeLine M line := htargetLine
    have hsourceCluster : M.layerClusterOf h layer sourceCAtom = cluster := by
      apply (layerClusterEquiv_withAtomFreeLine M h hunion layer).injective
      calc
        layerClusterEquiv_withAtomFreeLine M h hunion layer
            (M.layerClusterOf h layer sourceCAtom) =
            M.withAtomFreeLine.layerClusterOf hunion layer
              (layerCAtomEquiv M layer sourceCAtom) :=
          layerClusterEquiv_withAtomFreeLine_layerClusterOf
            M h hunion layer sourceCAtom
        _ = M.withAtomFreeLine.layerClusterOf hunion layer targetCAtom :=
          congrArg (M.withAtomFreeLine.layerClusterOf hunion layer) hCAtom
        _ = layerClusterEquiv_withAtomFreeLine M h hunion layer cluster :=
          htargetCluster
    have htargetReach' :
        M.withAtomFreeLine.LayerBranchReachesCAtom hunion layer
          (sourceEdgeMap_withAtomFreeLine M sourceLower)
          (cSkeletonEdgeMap_withAtomFreeLine M
            (M.incidence.maximalOvSegmentOf sourceLower))
          (layerCAtomEquiv M layer sourceCAtom) := by
      rw [cSkeletonEdgeMap_withAtomFreeLine_maximalOvSegmentOf, hCAtom]
      exact htargetReach
    refine ⟨sourceLower, sourceUpper, hsourceSerial, hsourceLine,
      sourceCAtom, hsourceCluster, ?_⟩
    exact (layerBranchReachesCAtom_withAtomFreeLine_iff
      M h hunion layer sourceLower
        (M.incidence.maximalOvSegmentOf sourceLower) sourceCAtom).mp
          htargetReach'
  · rintro ⟨sourceLower, sourceUpper, hsourceSerial, hsourceLine,
      sourceCAtom, hsourceCluster, hsourceReach⟩
    refine ⟨sourceEdgeMap_withAtomFreeLine M sourceLower, sourceEdgeMap_withAtomFreeLine M sourceUpper,
      (serialAt_withAtomFreeLine_iff M atom.1.1
        sourceLower sourceUpper).mpr hsourceSerial, ?_,
      layerCAtomEquiv M layer sourceCAtom, ?_, ?_⟩
    · calc
        M.withAtomFreeLine.incidence.lineOfEdge
            (sourceEdgeMap_withAtomFreeLine M sourceLower) =
            sourceLineMap_withAtomFreeLine M (M.incidence.lineOfEdge sourceLower) :=
          disjointUnion_lineOfEdge_inl M.incidence
            (emptyLineData M.layers.bounds).incidence sourceLower
        _ = sourceLineMap_withAtomFreeLine M line := congrArg (sourceLineMap_withAtomFreeLine M) hsourceLine
    · calc
        M.withAtomFreeLine.layerClusterOf hunion layer
            (layerCAtomEquiv M layer sourceCAtom) =
            layerClusterEquiv_withAtomFreeLine M h hunion layer
              (M.layerClusterOf h layer sourceCAtom) :=
          (layerClusterEquiv_withAtomFreeLine_layerClusterOf
            M h hunion layer sourceCAtom).symm
        _ = layerClusterEquiv_withAtomFreeLine M h hunion layer cluster :=
          congrArg (layerClusterEquiv_withAtomFreeLine M h hunion layer)
            hsourceCluster
    · rw [← cSkeletonEdgeMap_withAtomFreeLine_maximalOvSegmentOf]
      exact (layerBranchReachesCAtom_withAtomFreeLine_iff
        M h hunion layer sourceLower
          (M.incidence.maximalOvSegmentOf sourceLower) sourceCAtom).mpr
            hsourceReach

/-- A retained layer O-atom joins exactly the corresponding pair of layer
clusters.  The universal branch clause is reflected using the fact that every
target branch through this atom is source-named. -/
theorem layerOAtomJoinsClusters_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (atom : M.LayerOAtom layer)
    (first second : M.LayerCluster h layer) :
    M.withAtomFreeLine.LayerOAtomJoinsClusters hunion layer
        (layerOAtomEquiv_withAtomFreeLine M layer atom)
        (layerClusterEquiv_withAtomFreeLine M h hunion layer first)
        (layerClusterEquiv_withAtomFreeLine M h hunion layer second) ↔
      M.LayerOAtomJoinsClusters h layer atom first second := by
  constructor
  · rintro ⟨targetLine₁, targetLine₂, htargetNe,
      htargetFirst, htargetSecond, htargetAll⟩
    obtain ⟨sourceLine₁, hname₁, _⟩ :=
      oLineBranch_withAtomFreeLine_cases M layer atom targetLine₁
        htargetFirst.toOLineBranch
    obtain ⟨sourceLine₂, hname₂, _⟩ :=
      oLineBranch_withAtomFreeLine_cases M layer atom targetLine₂
        htargetSecond.toOLineBranch
    have hsourceNe : sourceLine₁ ≠ sourceLine₂ := by
      intro heq
      apply htargetNe
      rw [hname₁, hname₂, heq]
    have hsourceFirst : M.LayerOLineBranchMeetsCluster h layer
        atom sourceLine₁ first := by
      apply (layerOLineBranchMeetsCluster_withAtomFreeLine_iff
        M h hunion layer atom sourceLine₁ first).mp
      rwa [← hname₁]
    have hsourceSecond : M.LayerOLineBranchMeetsCluster h layer
        atom sourceLine₂ second := by
      apply (layerOLineBranchMeetsCluster_withAtomFreeLine_iff
        M h hunion layer atom sourceLine₂ second).mp
      rwa [← hname₂]
    refine ⟨sourceLine₁, sourceLine₂, hsourceNe,
      hsourceFirst, hsourceSecond, ?_⟩
    intro sourceLine hsourceBranch
    have htargetBranch : M.withAtomFreeLine.incidence.OLineBranch
        (layerOAtomEquiv_withAtomFreeLine M layer atom).1
        (sourceLineMap_withAtomFreeLine M sourceLine) :=
      (oLineBranch_withAtomFreeLine_iff M layer atom sourceLine).mpr
        hsourceBranch
    rcases htargetAll (sourceLineMap_withAtomFreeLine M sourceLine) htargetBranch with
      hfirst | hsecond
    · apply Or.inl
      apply sourceLineMap_withAtomFreeLine_injective M
      exact hfirst.trans hname₁
    · apply Or.inr
      apply sourceLineMap_withAtomFreeLine_injective M
      exact hsecond.trans hname₂
  · rintro ⟨sourceLine₁, sourceLine₂, hsourceNe,
      hsourceFirst, hsourceSecond, hsourceAll⟩
    refine ⟨sourceLineMap_withAtomFreeLine M sourceLine₁, sourceLineMap_withAtomFreeLine M sourceLine₂,
      ?_,
      (layerOLineBranchMeetsCluster_withAtomFreeLine_iff
        M h hunion layer atom sourceLine₁ first).mpr hsourceFirst,
      (layerOLineBranchMeetsCluster_withAtomFreeLine_iff
        M h hunion layer atom sourceLine₂ second).mpr hsourceSecond, ?_⟩
    · intro hname
      exact hsourceNe (sourceLineMap_withAtomFreeLine_injective M hname)
    · intro targetLine htargetBranch
      obtain ⟨sourceLine, hname, hsourceBranch⟩ :=
        oLineBranch_withAtomFreeLine_cases M layer atom
          targetLine htargetBranch
      rcases hsourceAll sourceLine hsourceBranch with hfirst | hsecond
      · exact Or.inl (hname.trans (congrArg (sourceLineMap_withAtomFreeLine M) hfirst))
      · exact Or.inr (hname.trans (congrArg (sourceLineMap_withAtomFreeLine M) hsecond))

/-- The auxiliary-edge predicate is exact on retained layer O-atoms. -/
theorem isLayerAuxiliaryClusterEdge_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) (atom : M.LayerOAtom layer) :
    M.withAtomFreeLine.IsLayerAuxiliaryClusterEdge hunion layer
        (layerOAtomEquiv_withAtomFreeLine M layer atom) ↔
      M.IsLayerAuxiliaryClusterEdge h layer atom := by
  constructor
  · rintro ⟨targetFirst, targetSecond, htargetJoins⟩
    let sourceFirst :=
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).symm targetFirst
    let sourceSecond :=
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).symm targetSecond
    have hfirst : layerClusterEquiv_withAtomFreeLine M h hunion layer
        sourceFirst = targetFirst :=
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).apply_symm_apply
        targetFirst
    have hsecond : layerClusterEquiv_withAtomFreeLine M h hunion layer
        sourceSecond = targetSecond :=
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).apply_symm_apply
        targetSecond
    refine ⟨sourceFirst, sourceSecond, ?_⟩
    apply (layerOAtomJoinsClusters_withAtomFreeLine_iff
      M h hunion layer atom sourceFirst sourceSecond).mp
    rwa [hfirst, hsecond]
  · rintro ⟨sourceFirst, sourceSecond, hsourceJoins⟩
    exact ⟨layerClusterEquiv_withAtomFreeLine M h hunion layer sourceFirst,
      layerClusterEquiv_withAtomFreeLine M h hunion layer sourceSecond,
      (layerOAtomJoinsClusters_withAtomFreeLine_iff
        M h hunion layer atom sourceFirst sourceSecond).mpr hsourceJoins⟩

/-- Exact equivalence of auxiliary layer-cluster edge identities. -/
noncomputable def layerAuxiliaryClusterEdgeEquiv_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) :
    M.LayerAuxiliaryClusterEdge h layer ≃
      M.withAtomFreeLine.LayerAuxiliaryClusterEdge hunion layer :=
  Equiv.subtypeEquiv (layerOAtomEquiv_withAtomFreeLine M layer) fun atom ↦
    (isLayerAuxiliaryClusterEdge_withAtomFreeLine_iff
      M h hunion layer atom).symm

@[simp]
theorem layerAuxiliaryClusterEdgeEquiv_withAtomFreeLine_val
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (edge : M.LayerAuxiliaryClusterEdge h layer) :
    (layerAuxiliaryClusterEdgeEquiv_withAtomFreeLine
      M h hunion layer edge).1 =
        layerOAtomEquiv_withAtomFreeLine M layer edge.1 :=
  rfl

/-- The selected unordered endpoints of a corresponding auxiliary edge are
the exact image of the source endpoints. -/
theorem layerAuxiliaryClusterEndpoints_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds)
    (edge : M.LayerAuxiliaryClusterEdge h layer) :
    M.withAtomFreeLine.layerAuxiliaryClusterEndpoints hunion layer
        (layerAuxiliaryClusterEdgeEquiv_withAtomFreeLine
          M h hunion layer edge) =
      Sym2.map (layerClusterEquiv_withAtomFreeLine M h hunion layer)
        (M.layerAuxiliaryClusterEndpoints h layer edge) := by
  rcases M.layerAuxiliaryClusterEndpoints_spec h layer edge with
    ⟨first, second, hsourceJoins, hsourceEndpoints⟩
  rw [hsourceEndpoints, Sym2.map_mk]
  apply (M.withAtomFreeLine.layerAuxiliaryClusterEndpoints_eq_iff
    hunion layer
      (layerAuxiliaryClusterEdgeEquiv_withAtomFreeLine
        M h hunion layer edge)
      (layerClusterEquiv_withAtomFreeLine M h hunion layer first)
      (layerClusterEquiv_withAtomFreeLine M h hunion layer second)).mpr
  change M.withAtomFreeLine.LayerOAtomJoinsClusters hunion layer
      (layerOAtomEquiv_withAtomFreeLine M layer edge.1)
      (layerClusterEquiv_withAtomFreeLine M h hunion layer first)
      (layerClusterEquiv_withAtomFreeLine M h hunion layer second)
  exact (layerOAtomJoinsClusters_withAtomFreeLine_iff
    M h hunion layer edge.1 first second).mpr hsourceJoins

/-- Carrier-exact isomorphism of the auxiliary layer-cluster multigraphs. -/
noncomputable def layerAuxiliaryClusterMultigraphIso_withAtomFreeLine
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) :
    FiniteUndirectedMultigraphIso
      (M.layerAuxiliaryClusterMultigraph h layer)
      (M.withAtomFreeLine.layerAuxiliaryClusterMultigraph hunion layer) where
  vertexEquiv := layerClusterEquiv_withAtomFreeLine M h hunion layer
  edgeEquiv := layerAuxiliaryClusterEdgeEquiv_withAtomFreeLine
    M h hunion layer
  endpoints_map := layerAuxiliaryClusterEndpoints_withAtomFreeLine
    M h hunion layer

/-- The layer auxiliary cluster graph is a forest on one side exactly when it
is a forest on the other. -/
theorem layerClusterGraphIsForest_withAtomFreeLine_iff
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed)
    (layer : AtomLayer M.layers.bounds) :
    M.withAtomFreeLine.LayerClusterGraphIsForest hunion layer ↔
      M.LayerClusterGraphIsForest h layer := by
  exact (layerAuxiliaryClusterMultigraphIso_withAtomFreeLine
    M h hunion layer).isForest_iff.symm

/-- The formerly assumed four-field cluster-data bridge is constructible from
the exact oriented-segment, layer-skeleton, cluster, and auxiliary-graph
equivalences. -/
theorem atomFreeSummandPreservesClusterData_construct
    (h : M.WellFormed) (hunion : M.withAtomFreeLine.WellFormed) :
    M.AtomFreeSummandPreservesClusterData h hunion where
  componentClusterNumber layer component :=
    layerComponentClusterNumber_withAtomFreeLine
      M h hunion layer component
  clusterParticleNumber layer targetCluster := by
    let sourceCluster :=
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).symm targetCluster
    refine ⟨sourceCluster, ?_⟩
    have hname : layerClusterEquiv_withAtomFreeLine M h hunion layer
        sourceCluster = targetCluster :=
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).apply_symm_apply
        targetCluster
    rw [← hname]
    exact layerClusterParticleNumber_withAtomFreeLine
      M h hunion layer sourceCluster
  clusterRecollisionNumber layer targetCluster := by
    let sourceCluster :=
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).symm targetCluster
    refine ⟨sourceCluster, ?_⟩
    have hname : layerClusterEquiv_withAtomFreeLine M h hunion layer
        sourceCluster = targetCluster :=
      (layerClusterEquiv_withAtomFreeLine M h hunion layer).apply_symm_apply
        targetCluster
    rw [← hname]
    exact layerClusterRecollisionNumber_withAtomFreeLine
      M h hunion layer sourceCluster
  clusterGraphIsForest layer hsource :=
    (layerClusterGraphIsForest_withAtomFreeLine_iff
      M h hunion layer).mpr hsource
end Boltzmann.Molecule.MoleculeData
