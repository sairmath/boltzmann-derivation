module

public import Boltzmann.HardSphere.Section14ActualLeadingCollisionCaps
public import Boltzmann.HardSphere.Section14ActualOriginalOAtomNaturalContactReadback
public import Boltzmann.HardSphere.Section5ActualPairGateMeasurability
public import Boltzmann.Combinatorics.FiniteMultigraphForestReflection

/-!
# Actual old O interactions on the original full-source leading branch

The source is the unchanged full native trace. Its original zero recollision
number and strict particle cutoff are the numerical facts read from the true
fixed-root paper boundary; no fixed-root end is imposed on this full source.
The composed pair is the independent product of its two original C components.
Its strict collision graph therefore uses only their original C atoms. The
true old O tag supplies one additional original O edge. Both physical vertex
blocks and all selected atom identities inject into the SAME original mixed
line graph. Original zero recollision number makes that graph a forest, and
the proved original component caps bound the embedded post-event components.

The resulting guard holds at EVERY query in the closed layer, before any
actual witness is selected. The original bottom law and volume charts pull
that ambient AE statement to the original whole-domain joint source times
its entire untouched complement. Natural old-O contact excludes no-overlap;
the all-query guard excludes truncated-overlap. No absence of cross contacts,
flow matching, supplied graph embedding or target gate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section14ActualFullSourceLeadingOInteraction

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Combinatorics
open Section5ActualAE Section5ActualAE.Topological
open scoped NNReal

noncomputable section

private theorem source_componentCaps
    {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.data.incidence.lineCount < parameters.clusterCap) :
    (M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts).Section4ComponentCaps
      parameters.clusterCap parameters.recollisionCap := by
  let graph := M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts
  have bondRank : (M.data.incidence.atomBondMultigraph M.wellFormed.bondOrientation).circuitRank = 0 := by
    rw [section14_whole_bond_rank_eq_recollisionNumber]
    exact rhoZero
  have bound := M.data.incidence.circuitRank_lineCollision_le_atomBond
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
    M.wellFormed.atomsHaveTwoBottomPorts
  have graphRank : graph.circuitRank = 0 :=
    le_antisymm (bound.trans_eq bondRank) graph.circuitRank_nonneg
  intro vertex
  constructor
  · calc
      Fintype.card (graph.ComponentVertex (graph.componentOf vertex)) ≤
          Fintype.card M.data.incidence.Line :=
        Fintype.card_le_of_injective
          (fun line : graph.ComponentVertex (graph.componentOf vertex) => line.val)
          Subtype.val_injective
      _ = M.data.incidence.lineCount := Identity.card
      _ ≤ parameters.clusterCap := Nat.le_of_lt particleCap
  · change (graph.componentSubgraph (graph.componentOf vertex)).circuitRank ≤
      (parameters.recollisionCap : ℤ)
    have componentRank := graph.circuitRank_componentSubgraph_le (graph.componentOf vertex)
    rw [graphRank] at componentRank
    omega


private theorem embedded_forest_caps
    {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    (source : FiniteUndirectedMultigraph V E) (target : FiniteUndirectedMultigraph W F)
    (vertices : V ↪ W) (edges : E ↪ F)
    (endpoints : ∀ edge, target.endpoints (edges edge) = Sym2.map vertices (source.endpoints edge))
    (forest : target.IsForest) {Lambda Gamma : ℕ}
    (caps : target.Section4ComponentCaps Lambda Gamma) :
    source.Section4ComponentCaps Lambda Gamma := by
  let kept : Finset F := Finset.univ.image edges
  let selected := fun edge : E => (⟨edges edge,
    Finset.mem_image.mpr ⟨edge, Finset.mem_univ edge, rfl⟩⟩ : ↥kept)
  have bijective : Function.Bijective selected := by
    constructor
    · intro first second equal
      exact edges.injective (congrArg Subtype.val equal)
    · intro edge
      obtain ⟨original, _, equal⟩ := Finset.mem_image.mp edge.2
      exact ⟨original, Subtype.ext equal⟩
  let certificate := target.rankedForestCertificateOfForest forest
  have selectedForest : (target.edgeSubgraph kept).IsForest := by
    apply FiniteUndirectedMultigraph.isForest_of_rankedCertificate
    exact {
      rank := certificate.rank
      edgeParent := fun edge => certificate.edgeParent edge.1
      edgeChild := fun edge => certificate.edgeChild edge.1
      connects := fun edge => certificate.connects edge.1
      rank_decreases := fun edge => certificate.rank_decreases edge.1
      edgeChild_injective := fun _ _ equal => Subtype.ext (certificate.edgeChild_injective equal) }
  have sourceForest := FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv_reverse
    source (target.edgeSubgraph kept) vertices (Equiv.ofBijective selected bijective)
    endpoints selectedForest
  have sourceRank : source.circuitRank = 0 := source.circuitRank_eq_zero_iff_isForest.mpr sourceForest
  have connected {first second : V} (same : source.SameComponent first second) :
      target.SameComponent (vertices first) (vertices second) := by
    induction same with
    | rel first second adjacent =>
        obtain ⟨edge, joined⟩ := adjacent
        apply Relation.EqvGen.rel
        refine ⟨edges edge, ?_⟩
        change source.endpoints edge = Sym2.mk first second at joined
        change target.endpoints (edges edge) = Sym2.mk (vertices first) (vertices second)
        rw [endpoints, joined, Sym2.map_mk]
    | refl vertex => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ first second => exact Relation.EqvGen.trans _ _ _ first second
  intro vertex
  obtain ⟨size, rank⟩ := caps (vertices vertex)
  let map : source.ComponentVertex (source.componentOf vertex) →
      target.ComponentVertex (target.componentOf (vertices vertex)) := fun other =>
    ⟨vertices other.1, (target.componentOf_eq_iff _ _).mpr
      (connected ((source.componentOf_eq_iff _ _).mp other.2))⟩
  have injective : Function.Injective map := fun _ _ equal =>
    Subtype.ext (vertices.injective (congrArg Subtype.val equal))
  refine ⟨(Fintype.card_le_of_injective map injective).trans size, ?_⟩
  have sourceBound := source.circuitRank_componentSubgraph_le (source.componentOf vertex)
  rw [sourceRank] at sourceBound
  exact sourceBound.trans ((target.componentSubgraph
    (target.componentOf (vertices vertex))).circuitRank_nonneg.trans rank)

private abbrev Family {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell) :=
  definition55CanonicalIndexedComponentFamily base

private abbrev Component {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) :=
  (Family base).component index

private abbrev restriction {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) :=
  definition55Canonical_componentRestriction base index

private def selectedLine {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
    (particle : Fin (Component base index).data.incidence.lineCount) : base.1.data.incidence.Line :=
  ((restriction base index).lineEquiv.symm (Identity.equivFin.symm particle)).1

private theorem selectedLine_owner {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
    (particle : Fin (Component base index).data.incidence.lineCount) :
    base.1.data.incidence.moleculeComponentOfLine base.1.wellFormed.lineEndWellFormed
      (selectedLine base index particle) = (Family base).componentEquiv index := by
  have member := ((restriction base index).lineEquiv.symm (Identity.equivFin.symm particle)).2
  rw [base.1.data.mem_linesInMoleculeComponents_iff] at member
  exact Finset.mem_singleton.mp member

private def selectedAtom {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
    (atom : (Component base index).data.incidence.Atom) : base.1.data.incidence.Atom :=
  ((restriction base index).atomEquiv.symm atom).1

private theorem selectedAtom_ne {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    {first second : Definition55ComponentLabel (definition55AmbientComponentCount base)}
    (different : first ≠ second)
    (firstAtom : (Component base first).data.incidence.Atom)
    (secondAtom : (Component base second).data.incidence.Atom) :
    selectedAtom base first firstAtom ≠ selectedAtom base second secondAtom := by
  intro equal
  have firstMember := ((restriction base first).atomEquiv.symm firstAtom).2
  have secondMember := ((restriction base second).atomEquiv.symm secondAtom).2
  rw [base.1.data.mem_atomsInMoleculeComponents_iff] at firstMember secondMember
  obtain ⟨firstEdge, firstSide, firstOwned, firstAt⟩ := firstMember
  obtain ⟨secondEdge, secondSide, secondOwned, secondAt⟩ := secondMember
  have joined : base.1.data.incidence.moleculeComponentOfEdge firstEdge =
      base.1.data.incidence.moleculeComponentOfEdge secondEdge := by
    apply (base.1.data.incidence.moleculeComponentOfEdge_eq_iff _ _).mpr
    apply Relation.EqvGen.rel
    refine ⟨selectedAtom base first firstAtom, firstSide, secondSide, firstAt, ?_⟩
    rwa [equal]
  have firstOwner := Finset.mem_singleton.mp firstOwned
  have secondOwner := Finset.mem_singleton.mp secondOwned
  exact different ((Family base).componentEquiv.injective (firstOwner.symm.trans (joined.trans secondOwner)))

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (M : Definition57OneLayerMolecule ell)
  {G : Finset (Definition510PossibleOverlap base)}
  {overlapSchedule : Definition510OverlapSchedule base G}
  (trace : Definition510CreationTrace base G overlapSchedule M.molecule)

private def originalCAtom
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
    (atom : (Component base index).data.incidence.Atom) : M.molecule.data.incidence.CAtom :=
  trace.allODeletion.cAtomEquiv.symm ⟨selectedAtom base index atom, base.1.isCMolecule _⟩

private theorem originalCAtom_injective
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) :
    Function.Injective (originalCAtom base M trace index) := by
  intro first second equal
  have selectedEq := congrArg (fun atom : base.1.data.incidence.CAtom => atom.1)
    (trace.allODeletion.cAtomEquiv.symm.injective equal)
  exact (restriction base index).atomEquiv.symm.injective (Subtype.ext selectedEq)

private theorem originalCAtom_endpoints
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
    (atom : (Component base index).data.incidence.Atom) :
    M.molecule.data.incidence.lineEndpoints M.molecule.wellFormed.atomsHaveTwoBottomPorts
        (originalCAtom base M trace index atom).1 =
      Sym2.map (fun line : (Component base index).data.incidence.Line =>
        trace.allODeletion.lineEquiv.symm ((restriction base index).lineEquiv.symm line).1)
        ((Component base index).data.incidence.lineEndpoints
          (Component base index).wellFormed.atomsHaveTwoBottomPorts atom) := by
  apply Sym2.map.injective trace.allODeletion.lineEquiv.injective
  rw [trace.cAtom_linePair]
  unfold originalCAtom
  rw [Equiv.apply_symm_apply]
  have selected := (restriction base index).lineEndpoints_selectedSource atom
  change base.1.data.incidence.lineEndpoints base.1.wellFormed.atomsHaveTwoBottomPorts
      (selectedAtom base index atom) = _
  unfold selectedAtom
  rw [selected, Sym2.map_map]
  congr 1
  funext line
  exact (trace.allODeletion.lineEquiv.apply_symm_apply _).symm

private abbrev firstIndex (atom : M.molecule.data.incidence.OAtom) :=
  definition510Equation527ComponentIndexOfEdge (Family base)
    (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge

private abbrev secondIndex (atom : M.molecule.data.incidence.OAtom) :=
  definition510Equation527ComponentIndexOfEdge (Family base)
    (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge

private def pairVertices (atom : M.molecule.data.incidence.OAtom) :
    Fin ((Component base (firstIndex base M trace atom)).data.incidence.lineCount +
      (Component base (secondIndex base M trace atom)).data.incidence.lineCount) ↪
        M.molecule.data.incidence.Line := by
  let first := firstIndex base M trace atom
  let second := secondIndex base M trace atom
  let map : Fin ((Component base first).data.incidence.lineCount +
      (Component base second).data.incidence.lineCount) → M.molecule.data.incidence.Line := Fin.addCases
    (fun particle => trace.allODeletion.lineEquiv.symm (selectedLine base first particle))
    (fun particle => trace.allODeletion.lineEquiv.symm (selectedLine base second particle))
  refine ⟨map, ?_⟩
  intro left right
  refine Fin.addCases (fun i => ?_) (fun i => ?_) left <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) right
  · intro equal
    dsimp only [map, first, second] at equal
    simp only [Fin.addCases_left] at equal
    have same := trace.allODeletion.lineEquiv.symm.injective equal
    have lines := (restriction base first).lineEquiv.symm.injective (Subtype.ext same)
    exact congrArg (Fin.castAdd _) (Identity.equivFin.symm.injective lines)
  · intro equal
    dsimp only [map, first, second] at equal
    simp only [Fin.addCases_left, Fin.addCases_right] at equal
    have same := trace.allODeletion.lineEquiv.symm.injective equal
    have owner := congrArg (base.1.data.incidence.moleculeComponentOfLine
      base.1.wellFormed.lineEndWellFormed) same
    rw [selectedLine_owner, selectedLine_owner] at owner
    exact (definition55Canonical_componentIndicesOfOverlap_ne base
      (trace.canonicalTargetOAtomEquivSet atom).1
      ((Family base).componentEquiv.injective owner)).elim
  · intro equal
    dsimp only [map, first, second] at equal
    simp only [Fin.addCases_left, Fin.addCases_right] at equal
    have same := trace.allODeletion.lineEquiv.symm.injective equal
    have owner := congrArg (base.1.data.incidence.moleculeComponentOfLine
      base.1.wellFormed.lineEndWellFormed) same
    rw [selectedLine_owner, selectedLine_owner] at owner
    exact (definition55Canonical_componentIndicesOfOverlap_ne base
      (trace.canonicalTargetOAtomEquivSet atom).1
      ((Family base).componentEquiv.injective owner.symm)).elim
  · intro equal
    dsimp only [map, first, second] at equal
    simp only [Fin.addCases_right] at equal
    have same := trace.allODeletion.lineEquiv.symm.injective equal
    have lines := (restriction base second).lineEquiv.symm.injective (Subtype.ext same)
    exact congrArg (Fin.natAdd _) (Identity.equivFin.symm.injective lines)

private abbrev StrictAtoms
    (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
    (times : (Component base index).data.incidence.Atom → ℝ≥0) (query : ℝ≥0) :=
  {atom : (Component base index).data.incidence.CollisionAtom //
    0 ≤ (times atom.1 : ℝ) ∧ (times atom.1 : ℝ) < (query : ℝ)}

private def pairEdges (atom : M.molecule.data.incidence.OAtom)
    (firstTimes : (Component base (firstIndex base M trace atom)).data.incidence.Atom → ℝ≥0)
    (secondTimes : (Component base (secondIndex base M trace atom)).data.incidence.Atom → ℝ≥0)
    (query : ℝ≥0) :
    Option (StrictAtoms base (firstIndex base M trace atom) firstTimes query ⊕
      StrictAtoms base (secondIndex base M trace atom) secondTimes query) ↪
        M.molecule.data.incidence.Atom := by
  let first := firstIndex base M trace atom
  let second := secondIndex base M trace atom
  let map : Option (StrictAtoms base first firstTimes query ⊕
      StrictAtoms base second secondTimes query) → M.molecule.data.incidence.Atom :=
    fun edge => edge.elim atom.1 (Sum.elim
    (fun event => (originalCAtom base M trace first event.1.1).1)
    (fun event => (originalCAtom base M trace second event.1.1).1))
  refine ⟨map, ?_⟩
  intro left right equal
  cases left with
  | none =>
      cases right with
      | none => rfl
      | some event =>
          cases event with
          | inl event =>
              have kind := congrArg M.molecule.data.incidence.atomKind equal
              simp only [map, Option.elim_none, Option.elim_some, Sum.elim_inl,
                atom.2, (originalCAtom base M trace first event.1.1).2] at kind
              cases kind
          | inr event =>
              have kind := congrArg M.molecule.data.incidence.atomKind equal
              simp only [map, Option.elim_none, Option.elim_some, Sum.elim_inr,
                atom.2, (originalCAtom base M trace second event.1.1).2] at kind
              cases kind
  | some left =>
      cases right with
      | none =>
          cases left with
          | inl event =>
              have kind := congrArg M.molecule.data.incidence.atomKind equal
              simp only [map, Option.elim_none, Option.elim_some, Sum.elim_inl,
                atom.2, (originalCAtom base M trace first event.1.1).2] at kind
              cases kind
          | inr event =>
              have kind := congrArg M.molecule.data.incidence.atomKind equal
              simp only [map, Option.elim_none, Option.elim_some, Sum.elim_inr,
                atom.2, (originalCAtom base M trace second event.1.1).2] at kind
              cases kind
      | some right =>
          cases left with
          | inl left =>
              cases right with
              | inl right =>
                  have atoms := originalCAtom_injective base M trace first (Subtype.ext equal)
                  exact congrArg (fun event => some (Sum.inl event)) (Subtype.ext (Subtype.ext atoms))
              | inr right =>
                  have atoms := trace.allODeletion.cAtomEquiv.symm.injective (Subtype.ext equal)
                  exact (selectedAtom_ne base
                    (definition55Canonical_componentIndicesOfOverlap_ne base
                      (trace.canonicalTargetOAtomEquivSet atom).1)
                    left.1.1 right.1.1 (congrArg Subtype.val atoms)).elim
          | inr left =>
              cases right with
              | inl right =>
                  have atoms := trace.allODeletion.cAtomEquiv.symm.injective (Subtype.ext equal)
                  exact (selectedAtom_ne base
                    (definition55Canonical_componentIndicesOfOverlap_ne base
                      (trace.canonicalTargetOAtomEquivSet atom).1)
                    right.1.1 left.1.1 (congrArg Subtype.val atoms).symm).elim
              | inr right =>
                  have atoms := originalCAtom_injective base M trace second (Subtype.ext equal)
                  exact congrArg (fun event => some (Sum.inr event)) (Subtype.ext (Subtype.ext atoms))

private abbrev pairGraph (atom : M.molecule.data.incidence.OAtom)
    (firstTimes : (Component base (firstIndex base M trace atom)).data.incidence.Atom → ℝ≥0)
    (secondTimes : (Component base (secondIndex base M trace atom)).data.incidence.Atom → ℝ≥0)
    (query : ℝ≥0) :=
  section5AppendPhysicalGraph
    (RawIncidence.definition73StrictCollisionAtomPhysicalGraph Identity.equivFin
      (Component base (firstIndex base M trace atom)).wellFormed.definition73AtomBranchPresentationFamily
      (fun atom => (firstTimes atom : ℝ)) query)
    (RawIncidence.definition73StrictCollisionAtomPhysicalGraph Identity.equivFin
      (Component base (secondIndex base M trace atom)).wellFormed.definition73AtomBranchPresentationFamily
      (fun atom => (secondTimes atom : ℝ)) query)

private def firstParticle (atom : M.molecule.data.incidence.OAtom) :=
  Fin.castAdd (Component base (secondIndex base M trace atom)).data.incidence.lineCount
    (Identity.equivFin ((Component base (firstIndex base M trace atom)).data.incidence.lineOfEdge
      (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)))

private def secondParticle (atom : M.molecule.data.incidence.OAtom) :=
  Fin.natAdd (Component base (firstIndex base M trace atom)).data.incidence.lineCount
    (Identity.equivFin ((Component base (secondIndex base M trace atom)).data.incidence.lineOfEdge
      (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge)))

private theorem selectedLine_edge (edge : base.1.data.incidence.Edge) :
    selectedLine base (definition510Equation527ComponentIndexOfEdge (Family base) edge)
      (Identity.equivFin ((componentMolecule base edge).data.incidence.lineOfEdge (componentEdge base edge))) =
        base.1.data.incidence.lineOfEdge edge := by
  simp only [selectedLine, componentEdge, Equiv.symm_apply_apply,
    (restriction base (definition510Equation527ComponentIndexOfEdge (Family base) edge)).lineOfEdge_map,
    ComponentRestrictionEdge.line]

private theorem pairVertices_left (atom : M.molecule.data.incidence.OAtom)
    (particle : Fin (Component base (firstIndex base M trace atom)).data.incidence.lineCount) :
    pairVertices base M trace atom (Fin.castAdd _ particle) =
      trace.allODeletion.lineEquiv.symm
        (selectedLine base (firstIndex base M trace atom) particle) := by
  change Fin.addCases
      (m := (Component base (firstIndex base M trace atom)).data.incidence.lineCount)
      (n := (Component base (secondIndex base M trace atom)).data.incidence.lineCount)
      (motive := fun _ => M.molecule.data.incidence.Line)
      (fun index => trace.allODeletion.lineEquiv.symm
        (selectedLine base (firstIndex base M trace atom) index))
      (fun index => trace.allODeletion.lineEquiv.symm
        (selectedLine base (secondIndex base M trace atom) index))
      (Fin.castAdd _ particle) = _
  exact Fin.addCases_left particle

private theorem pairVertices_right (atom : M.molecule.data.incidence.OAtom)
    (particle : Fin (Component base (secondIndex base M trace atom)).data.incidence.lineCount) :
    pairVertices base M trace atom (Fin.natAdd _ particle) =
      trace.allODeletion.lineEquiv.symm
        (selectedLine base (secondIndex base M trace atom) particle) := by
  change Fin.addCases
      (m := (Component base (firstIndex base M trace atom)).data.incidence.lineCount)
      (n := (Component base (secondIndex base M trace atom)).data.incidence.lineCount)
      (motive := fun _ => M.molecule.data.incidence.Line)
      (fun index => trace.allODeletion.lineEquiv.symm
        (selectedLine base (firstIndex base M trace atom) index))
      (fun index => trace.allODeletion.lineEquiv.symm
        (selectedLine base (secondIndex base M trace atom) index))
      (Fin.natAdd _ particle) = _
  exact Fin.addCases_right particle

private theorem pairVertices_first (atom : M.molecule.data.incidence.OAtom) :
    pairVertices base M trace atom (firstParticle base M trace atom) =
      trace.allODeletion.lineEquiv.symm
        (base.1.data.incidence.lineOfEdge (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge) := by
  rw [firstParticle, pairVertices_left]
  exact congrArg trace.allODeletion.lineEquiv.symm (selectedLine_edge base
    (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)

private theorem pairVertices_second (atom : M.molecule.data.incidence.OAtom) :
    pairVertices base M trace atom (secondParticle base M trace atom) =
      trace.allODeletion.lineEquiv.symm
        (base.1.data.incidence.lineOfEdge (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge) := by
  rw [secondParticle, pairVertices_right]
  exact congrArg trace.allODeletion.lineEquiv.symm (selectedLine_edge base
    (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge)

private theorem canonical_strictAtom_endpoints {data : MoleculeData} (wf : data.WellFormed)
    (times : data.incidence.Atom → ℝ≥0) (query : ℝ≥0)
    (atom : {atom : data.incidence.CollisionAtom //
      0 ≤ (times atom.1 : ℝ) ∧ (times atom.1 : ℝ) < (query : ℝ)}) :
    (RawIncidence.definition73StrictCollisionAtomPhysicalGraph Identity.equivFin
        wf.definition73AtomBranchPresentationFamily (fun atom => (times atom : ℝ)) query).endpoints atom =
      Sym2.map Identity.equivFin (data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom.1.1) := rfl

private theorem pairEdges_endpoints (atom : M.molecule.data.incidence.OAtom)
    (firstTimes : (Component base (firstIndex base M trace atom)).data.incidence.Atom → ℝ≥0)
    (secondTimes : (Component base (secondIndex base M trace atom)).data.incidence.Atom → ℝ≥0)
    (query : ℝ≥0)
    (edge : Option (StrictAtoms base (firstIndex base M trace atom) firstTimes query ⊕
      StrictAtoms base (secondIndex base M trace atom) secondTimes query)) :
    (M.molecule.data.incidence.lineCollisionGraph M.molecule.wellFormed.atomsHaveTwoBottomPorts).endpoints
        (pairEdges base M trace atom firstTimes secondTimes query edge) =
      Sym2.map (pairVertices base M trace atom)
        (((pairGraph base M trace atom firstTimes secondTimes query).insertEdge
          (firstParticle base M trace atom) (secondParticle base M trace atom)).endpoints edge) := by
  cases edge with
  | none =>
      change M.molecule.data.incidence.lineEndpoints M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1 =
        Sym2.map (pairVertices base M trace atom)
          (Sym2.mk (firstParticle base M trace atom) (secondParticle base M trace atom))
      rw [Sym2.map_mk, pairVertices_first, pairVertices_second]
      have read := congrArg (Sym2.map trace.allODeletion.lineEquiv.symm) (trace.oAtom_linePair atom)
      rw [Sym2.map_map, Equiv.symm_comp_self] at read
      change Sym2.map (id : M.molecule.data.incidence.Line → M.molecule.data.incidence.Line)
          (M.molecule.data.incidence.lineEndpoints M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1) =
        Sym2.map trace.allODeletion.lineEquiv.symm
          (Sym2.mk
            (base.1.data.incidence.lineOfEdge (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
            (base.1.data.incidence.lineOfEdge (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge)) at read
      rw [Sym2.map_id] at read
      simpa only [Sym2.map_mk, id_eq] using read
  | some edge =>
      cases edge with
      | inl event =>
          change M.molecule.data.incidence.lineEndpoints M.molecule.wellFormed.atomsHaveTwoBottomPorts
            (originalCAtom base M trace (firstIndex base M trace atom) event.1.1).1 =
              Sym2.map (pairVertices base M trace atom)
                (Sym2.map (Fin.castAdd _)
                  ((RawIncidence.definition73StrictCollisionAtomPhysicalGraph Identity.equivFin
                    (Component base (firstIndex base M trace atom)).wellFormed.definition73AtomBranchPresentationFamily
                    (fun atom => (firstTimes atom : ℝ)) query).endpoints event))
          rw [canonical_strictAtom_endpoints, Sym2.map_map, Sym2.map_map]
          have block :
              ((⇑(pairVertices base M trace atom) ∘ Fin.castAdd
                (Component base (secondIndex base M trace atom)).data.incidence.lineCount) ∘
                ⇑Identity.equivFin) =
              fun line : (Component base (firstIndex base M trace atom)).data.incidence.Line =>
                trace.allODeletion.lineEquiv.symm
                  ((restriction base (firstIndex base M trace atom)).lineEquiv.symm line).1 := by
            funext line
            simp only [Function.comp_apply, pairVertices_left, selectedLine, Equiv.symm_apply_apply]
          rw [block]
          exact originalCAtom_endpoints base M trace (firstIndex base M trace atom) event.1.1
      | inr event =>
          change M.molecule.data.incidence.lineEndpoints M.molecule.wellFormed.atomsHaveTwoBottomPorts
            (originalCAtom base M trace (secondIndex base M trace atom) event.1.1).1 =
              Sym2.map (pairVertices base M trace atom)
                (Sym2.map (Fin.natAdd _)
                  ((RawIncidence.definition73StrictCollisionAtomPhysicalGraph Identity.equivFin
                    (Component base (secondIndex base M trace atom)).wellFormed.definition73AtomBranchPresentationFamily
                    (fun atom => (secondTimes atom : ℝ)) query).endpoints event))
          rw [canonical_strictAtom_endpoints, Sym2.map_map, Sym2.map_map]
          have block :
              ((⇑(pairVertices base M trace atom) ∘ Fin.natAdd
                (Component base (firstIndex base M trace atom)).data.incidence.lineCount) ∘
                ⇑Identity.equivFin) =
              fun line : (Component base (secondIndex base M trace atom)).data.incidence.Line =>
                trace.allODeletion.lineEquiv.symm
                  ((restriction base (secondIndex base M trace atom)).lineEquiv.symm line).1 := by
            funext line
            simp only [Function.comp_apply, pairVertices_right, selectedLine, Equiv.symm_apply_apply]
          rw [block]
          exact originalCAtom_endpoints base M trace (secondIndex base M trace atom) event.1.1

private theorem native_first (molecules : Definition53DisjointMoleculePair N ell)
    (edge : molecules.first.data.incidence.Edge) :
    (actualPairNativeParticleEquiv molecules).symm (molecules.firstEdgeParticle edge) =
      Fin.castAdd _ (Identity.equivFin (molecules.first.data.incidence.lineOfEdge edge)) := by
  have read := congrArg (actualPairNativeParticleEquiv molecules).symm
    (actualPairNativeParticleEquiv_first molecules
      (Identity.equivFin (molecules.first.data.incidence.lineOfEdge edge)))
  simpa only [Equiv.symm_apply_apply, Definition53DisjointMoleculePair.firstEdgeParticle] using read.symm

private theorem native_second (molecules : Definition53DisjointMoleculePair N ell)
    (edge : molecules.second.data.incidence.Edge) :
    (actualPairNativeParticleEquiv molecules).symm (molecules.secondEdgeParticle edge) =
      Fin.natAdd _ (Identity.equivFin (molecules.second.data.incidence.lineOfEdge edge)) := by
  have read := congrArg (actualPairNativeParticleEquiv molecules).symm
    (actualPairNativeParticleEquiv_second molecules
      (Identity.equivFin (molecules.second.data.incidence.lineOfEdge edge)))
  simpa only [Equiv.symm_apply_apply, Definition53DisjointMoleculePair.secondEdgeParticle] using read.symm

private theorem original_pair_gate {earlier : MoleculeData.Definition320TParameters}
    (rhoZero : M.molecule.data.incidence.recollisionNumber M.molecule.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.molecule.data.incidence.lineCount < earlier.clusterCap)
    (atom : M.molecule.data.incidence.OAtom)
    (firstTimes : (Component base (firstIndex base M trace atom)).data.incidence.Atom → ℝ≥0)
    (secondTimes : (Component base (secondIndex base M trace atom)).data.incidence.Atom → ℝ≥0)
    (query : ℝ≥0) :
    actualPairOriginalAtomGate (possibleOverlapMolecules base (trace.canonicalTargetOAtomEquivSet atom).1)
      firstTimes secondTimes query earlier.clusterCap earlier.recollisionCap
      (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
      (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge) := by
  let target := M.molecule.data.incidence.lineCollisionGraph M.molecule.wellFormed.atomsHaveTwoBottomPorts
  have bondRank : (M.molecule.data.incidence.atomBondMultigraph M.molecule.wellFormed.bondOrientation).circuitRank = 0 := by
    rw [section14_whole_bond_rank_eq_recollisionNumber]
    exact rhoZero
  have bound := M.molecule.data.incidence.circuitRank_lineCollision_le_atomBond
    M.molecule.wellFormed.linePathWellFormed M.molecule.wellFormed.atomsHaveTwoTopPorts
    M.molecule.wellFormed.atomsHaveTwoBottomPorts
  have targetRank : target.circuitRank = 0 :=
    le_antisymm (bound.trans_eq bondRank) target.circuitRank_nonneg
  have targetForest := target.circuitRank_eq_zero_iff_isForest.mp targetRank
  have caps := source_componentCaps (parameters := earlier) rhoZero particleCap
  have after := embedded_forest_caps
    ((pairGraph base M trace atom firstTimes secondTimes query).insertEdge
      (firstParticle base M trace atom) (secondParticle base M trace atom))
    target (pairVertices base M trace atom) (pairEdges base M trace atom firstTimes secondTimes query)
    (pairEdges_endpoints base M trace atom firstTimes secondTimes query) targetForest caps
  have accepted := section4ComponentCaps_gate_of_insert
    (pairGraph base M trace atom firstTimes secondTimes query) earlier.clusterCap earlier.recollisionCap
    (firstParticle base M trace atom) (secondParticle base M trace atom) after
  unfold actualPairOriginalAtomGate
  rw [native_first, native_second]
  exact accepted

private theorem ae_oldO_raw_gate {earlier : MoleculeData.Definition320TParameters} {d : ℕ}
    (rhoZero : M.molecule.data.incidence.recollisionNumber M.molecule.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.molecule.data.incidence.lineCount < earlier.clusterCap)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (atom : M.molecule.data.incidence.OAtom)
        (_context : Section5ActualAE.Topological.EdgeContext
          hd positive earlier.clusterCap earlier.recollisionCap tau.1
          (possibleOverlapMolecules base (trace.canonicalTargetOAtomEquivSet atom).1) initial)
        (query : ℝ≥0), query ≤ tau.1 →
        rawCausalGoverningValue (epsilon := epsilon) earlier.clusterCap earlier.recollisionCap
          (composedUnionTrajectory hd positive earlier.clusterCap earlier.recollisionCap
            (possibleOverlapMolecules base (trace.canonicalTargetOAtomEquivSet atom).1) initial) query
          ((possibleOverlapMolecules base (trace.canonicalTargetOAtomEquivSet atom).1).edgeParticlePair
            (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
            (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge)) = true := by
  have comparisons := ae_all_iff.mpr (fun atom : M.molecule.data.incidence.OAtom =>
    ae_actualPairRawGate_iff_originalAtoms hd positive earlier.clusterCap earlier.recollisionCap tau.1
      (possibleOverlapMolecules base (trace.canonicalTargetOAtomEquivSet atom).1))
  filter_upwards [comparisons] with initial comparison
  intro atom context query bounded
  exact (comparison atom context query bounded _ _).mpr
    (original_pair_gate (earlier := earlier) base M trace rhoZero particleCap atom
      context.firstReduction.reduction.events.eventTime context.secondReduction.reduction.events.eventTime query)

private def originalOrigin (tau : PositiveLayerWidth) : ℝ :=
  ((ell : ℝ) - 1) * (tau.1 : ℝ)

private def originalPhysicalInitial {d : ℕ} (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :
    Configuration d M.molecule.data.incidence.lineCount :=
  definition73BottomEndToNormalizedConfigurationMeasurableEquiv
    M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d
    ((definition73BottomClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)).symm
      (definition73BottomEndPhaseRestriction state.1))

private def originalAmbientInitial {d : ℕ}
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
      Definition51ComplementConfiguration d
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)) :
    Definition51FullConfiguration d N :=
  (canonicalProductCoordinates M bounds d).symm (originalPhysicalInitial M tau input.1, input.2)

private theorem original_bottom_clock_preserving {raw : RawIncidence} {d : ℕ} (origin : ℝ) :
    MeasurePreserving (definition73BottomClockOriginMeasurableEquiv (M := raw) (d := d) origin)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d raw)) volume := by
  have law := measurePreserving_definition73BottomClockOriginMeasurableEquiv
    (M := raw) (d := d) origin
  have same : Fintype.ofFinite raw.BottomEnd = Subtype.fintype raw.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem original_productCoordinates_preserving
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (d : ℕ) :
    MeasurePreserving (canonicalProductCoordinates M bounds d) volume
      ((volume : Measure (Configuration d M.molecule.data.incidence.lineCount)).prod
        (volume : Measure (Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)))) := by
  have law := canonicalProductCoordinates_measurePreserving M bounds d
  have same : canonicalComplementLabelFintype
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) =
      Boltzmann.Combinatorics.FiniteUndirectedMultigraph.keptVertexFintype
        (definition510Equation517LabeledMoleculeParticleSubset N M.molecule) := Subsingleton.elim _ _
  rw [same] at law
  exact law

private theorem originalAmbientInitial_quasiMeasurePreserving {d : ℕ}
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N) (tau : PositiveLayerWidth)
    (schedule : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    MeasureTheory.QuasiMeasurePreserving (originalAmbientInitial M bounds (d := d) tau)
      (((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
        {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume) volume := by
  let domain : Set (Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}
  let joint := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let bottom := fun state : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence =>
    definition73BottomEndPhaseRestriction state.1
  letI : SFinite joint := schedule.sFinite_definition73ScheduledRegularJointMeasure presentations epsilon
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule))) := Measure.pi.sigmaFinite _
  have measurableDomain : MeasurableSet domain :=
    (measurableSet_definition73RealAssociatedTimeDomain M.molecule.data.layers tau).preimage measurable_snd
  have law := schedule.definition73ScheduledRegularJointMeasure_restrict_map_bottom
    M.molecule.wellFormed.linePathWellFormed presentations epsilon domain measurableDomain
  have same : Fintype.ofFinite M.molecule.data.incidence.BottomEnd =
      Subtype.fintype M.molecule.data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at law
  have bottomQMP : MeasureTheory.QuasiMeasurePreserving bottom (joint.restrict domain) volume := by
    refine ⟨measurable_definition73BottomEndPhaseRestriction.comp measurable_fst, ?_⟩
    rw [law]
    exact Measure.absolutelyContinuous_restrict
  let chart := (definition73BottomClockOriginMeasurableEquiv
    (M := M.molecule.data.incidence) (d := d) (originalOrigin (ell := ell) tau)).symm.trans
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        M.molecule.wellFormed.lineEndWellFormed Identity.equivFin d)
  have preserving : MeasurePreserving chart volume volume :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) M.molecule.wellFormed.lineEndWellFormed Identity.equivFin).comp
      ((original_bottom_clock_preserving (raw := M.molecule.data.incidence) (d := d)
        (originalOrigin (ell := ell) tau)).symm
          (definition73BottomClockOriginMeasurableEquiv (originalOrigin (ell := ell) tau)))
  have physicalQMP := preserving.quasiMeasurePreserving.comp bottomQMP
  have productQMP := MeasureTheory.QuasiMeasurePreserving.prodMap physicalQMP (MeasurePreserving.id
    (volume : Measure (Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)))).quasiMeasurePreserving
  exact ((original_productCoordinates_preserving M bounds d).symm
    (canonicalProductCoordinates M bounds d)).quasiMeasurePreserving.comp productQMP

/-- The original leading BODY support supplies every genuine old O
interaction on the SAME original whole-domain joint source and all untouched
complement coordinates. The guard is proved throughout the closed layer,
so no truncated contact at another time can spoil the interaction. Every
same-family contact retains its original absolute clock for the subsequent
ordered-event consumer; the ordering event itself is not asserted here. -/
theorem ae_originalFullSourceLeading_BODY_oldO_interaction
    {N ell d : ℕ} {earlier : MoleculeData.Definition320TParameters}
    (base : Definition55FullOneLayerCMolecule N ell) (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)}
    {overlapSchedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G overlapSchedule M.molecule)
    (rhoZero : M.molecule.data.incidence.recollisionNumber M.molecule.wellFormed.bondOrientation Finset.univ = 0)
    (particleCap : M.molecule.data.incidence.lineCount < earlier.clusterCap)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (linearization : M.molecule.data.incidence.Definition73AtomLinearization)
    (presentations : M.molecule.data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ input : Definition73AllEdgeRealAssociatedVariables d M.molecule.data.incidence ×
        Definition51ComplementConfiguration d
          (definition510Equation517LabeledMoleculeParticleSubset N M.molecule)
        ∂(((linearization.definition73ScheduledRegularJointMeasure presentations epsilon).restrict
          {state | state.2 ∈ definition73RealAssociatedTimeDomain M.molecule.data.layers tau}).prod volume),
      let initial := originalAmbientInitial M (definition510CreationTrace_labelBounds M trace) tau input
      Section5ActualAE.Topological.clusterSupportIndicator
        M (definition510CreationTrace_carrierBoundary M trace)
        hd positive earlier.clusterCap earlier.recollisionCap tau.1 initial ≠ 0 →
      ∃ witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
        Section5ActualAE.Topological.ActualMoleculeWitness
          hd positive earlier.clusterCap earlier.recollisionCap tau.1
          ((definition55CanonicalIndexedComponentFamily base).component index) initial,
      ∀ atom : M.molecule.data.incidence.OAtom,
        ∃ time : ℝ≥0,
          (time : ℝ) + ((ell : ℝ) - 1) * (tau.1 : ℝ) = input.1.2 atom.1 ∧
          Section5ActualAE.Topological.EdgeInteraction
            (canonicalOverlapContext base witnesses (trace.canonicalTargetOAtomEquivSet atom).1)
            (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
            (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge) ∧
          Section5ActualAE.Topological.EdgePrecollisionAt
            (canonicalOverlapContext base witnesses (trace.canonicalTargetOAtomEquivSet atom).1)
            (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.firstEdge)
            (componentEdge base (trace.canonicalTargetOAtomEquivSet atom).1.secondEdge) time := by
  have gates := (originalAmbientInitial_quasiMeasurePreserving M
    (definition510CreationTrace_labelBounds M trace) tau linearization presentations epsilon).ae
      (ae_oldO_raw_gate (earlier := earlier) base M trace rhoZero particleCap hd positive tau)
  filter_upwards [gates, ae_originalRegular_BODY_oldO_naturalContact base M trace
    hd positive earlier.clusterCap earlier.recollisionCap tau linearization presentations]
    with input gate natural
  dsimp only
  intro body
  obtain ⟨witnesses, contacts⟩ := natural body
  refine ⟨witnesses, ?_⟩
  intro atom
  obtain ⟨time, clock, contact⟩ := contacts atom
  refine ⟨time, clock, ?_, contact⟩
  intro noninteraction
  rcases noninteraction with absent | truncated
  · exact absent time contact
  · obtain ⟨query, precollision, disabled⟩ := truncated
    have enabled := gate atom
      (canonicalOverlapContext base witnesses (trace.canonicalTargetOAtomEquivSet atom).1)
      query precollision.1.2
    rw [enabled] at disabled
    cases disabled

end

end Boltzmann.HardSphere.Section14ActualFullSourceLeadingOInteraction
