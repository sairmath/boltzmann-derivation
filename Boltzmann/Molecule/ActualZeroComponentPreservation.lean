module

public import Boltzmann.Molecule.ODeletionExactLayerSeparation
public import Boltzmann.Molecule.ODeletionExactLayerClusterRank
public import Boltzmann.Combinatorics.FiniteMultigraphInsertEdge

/-!
# Actual zero-component fibers survive a layer-refining deletion

Proposition 12.9, proof Part 1(ii), of arXiv:2408.07818v3. The two positive
cluster witnesses separated by the SAME actual O-deletion occupy the two
sides of its erased auxiliary edge. A target component without a positive
cluster cannot meet either side. Consequently its entire original
occurring-line fiber survives, and its original owner also has no positive
cluster. Isolated empty lines remain in the complete line carrier.

No forest, fullness, unaffected-component, target-rank or owner-correspondence
premise is supplied. This is one actual step, not yet prefix composition,
the atom-bearing zero-thin count, root incidence, or full P12.9.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem c2622_erased_trichotomy
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge] [DecidableEq Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (omitted : Edge)
    (u v : Vertex) (endpoints : graph.endpoints omitted = Sym2.mk u v)
    {a b : Vertex} (connected : graph.SameComponent a b) :
    let H := graph.edgeSubgraph (Finset.univ.erase omitted)
    H.SameComponent a b ∨
      (H.SameComponent a u ∧ H.SameComponent v b) ∨
      (H.SameComponent a v ∧ H.SameComponent u b) := by
  let H := graph.edgeSubgraph (Finset.univ.erase omitted)
  have inserted : (H.insertEdge u v).SameComponent a b := by
    induction connected with
    | rel first second adjacent =>
        obtain ⟨edge, joins⟩ := adjacent
        apply Relation.EqvGen.rel _ _
        by_cases same : edge = omitted
        · subst edge
          exact ⟨none, endpoints.symm.trans joins⟩
        · exact ⟨some ⟨edge, by simp [same]⟩, joins⟩
    | refl first => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans first middle second _ _ ihFirst ihSecond =>
        exact Relation.EqvGen.trans _ _ _ ihFirst ihSecond
  exact (H.sameComponent_insertEdge_iff u v a b).mp inserted

private theorem c2622_component_reflect
    {source target : MoleculeData} (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds) (first second : source.ExactLayerLine layer)
    (connected : target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer first) (deletion.exactLayerLineEquiv layer second)) :
    source.ExactSameLayerComponent layer first second := by
  let lines := deletion.exactLayerLineEquiv layer
  have reflects {a b : target.ExactLayerLine (AtomLayer.cast deletion.bounds_eq layer)}
      (path : target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer) a b) :
      source.ExactSameLayerComponent layer (lines.symm a) (lines.symm b) := by
    change Relation.EqvGen (target.ExactLayerAdjacent _) a b at path
    induction path with
    | rel a b adjacent =>
        obtain ⟨targetAtom, inLayer, firstOn, secondOn⟩ := adjacent
        obtain ⟨atom, rfl⟩ := deletion.atomEquiv.surjective targetAtom
        have firstMapped : target.incidence.AtomOnLine (deletion.atomEquiv atom)
            (lines (lines.symm a)).val := by
          simpa only [Equiv.apply_symm_apply] using firstOn
        have secondMapped : target.incidence.AtomOnLine (deletion.atomEquiv atom)
            (lines (lines.symm b)).val := by
          simpa only [Equiv.apply_symm_apply] using secondOn
        have firstRead := (deletion.atomOnExactLayerLine_atomEquiv_iff
          layer atom (lines.symm a)).mp ⟨inLayer, firstMapped⟩
        have secondRead := (deletion.atomOnExactLayerLine_atomEquiv_iff
          layer atom (lines.symm b)).mp ⟨inLayer, secondMapped⟩
        exact Relation.EqvGen.rel _ _ ⟨atom.val, firstRead.1, firstRead.2, secondRead.2⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ firstIH secondIH =>
        exact Relation.EqvGen.trans _ _ _ firstIH secondIH
  have result := reflects connected
  simpa only [lines, Equiv.symm_apply_apply] using result

/-- A target zero-positive-cluster component of a genuine refining step
has the SAME entire occurring-line fiber as its original component, and
that original component is also zero-positive-cluster. The two positive
connected/separated witnesses are the literal witnesses of the step;
neither unaffectedness nor source/target component equality is assumed. -/
theorem exactLayer_zero_component_preserved_of_separating
    {source target : MoleculeData} (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (p q : source.ExactLayerLine layer)
    (pPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer p))
    (qPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer q))
    (connected : source.ExactSameLayerComponent layer p q)
    (separated : ¬ target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer p) (deletion.exactLayerLineEquiv layer q))
    (a : source.ExactLayerLine layer)
    (targetZero : ¬ ∃ cluster ∈ target.exactLayerClustersInComponent
        (AtomLayer.cast deletion.bounds_eq layer)
        (target.exactLayerComponentOfLine (AtomLayer.cast deletion.bounds_eq layer)
          (deletion.exactLayerLineEquiv layer a)),
      0 < target.exactLayerClusterRecollisionNumber deletion.targetWellFormed
        (AtomLayer.cast deletion.bounds_eq layer) cluster) :
    (¬ ∃ cluster ∈ source.exactLayerClustersInComponent layer
        (source.exactLayerComponentOfLine layer a),
      0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer cluster) ∧
    ∀ b : source.ExactLayerLine layer,
      source.ExactSameLayerComponent layer a b ↔
        target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
          (deletion.exactLayerLineEquiv layer a) (deletion.exactLayerLineEquiv layer b) := by
  let finalLayer := AtomLayer.cast deletion.bounds_eq layer
  let lines := deletion.exactLayerLineEquiv layer
  let owner := source.exactLayerClusterOfLine layer
  let omitted : source.LayerOAtom layer :=
    ⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩
  let graph := source.exactLayerAuxiliaryClusterMultigraph deletion.sourceWellFormed layer
  let H := graph.edgeSubgraph (Finset.univ.erase omitted)
  let pair := source.incidence.bottomPortPair
    deletion.sourceWellFormed.atomsHaveTwoBottomPorts deletion.site.atom
  let u := source.exactLayerClusterOfOBottomPort deletion.sourceWellFormed layer omitted
    ⟨pair.first, pair.first_mem⟩
  let v := source.exactLayerClusterOfOBottomPort deletion.sourceWellFormed layer omitted
    ⟨pair.second, pair.second_mem⟩
  have endpoints : graph.endpoints omitted = Sym2.mk u v :=
    source.exactLayerAuxiliaryClusterEndpoints_eq_pair
      deletion.sourceWellFormed layer omitted pair
  have erased (first second : source.ExactLayerLine layer) :
      target.ExactSameLayerComponent finalLayer (lines first) (lines second) ↔
        H.SameComponent (owner first) (owner second) :=
    deletion.exactSameLayerComponent_iff_auxiliary_erase layer siteInLayer first second
  have cannotMeet (b : source.ExactLayerLine layer)
      (positive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed
        layer (owner b))
      (path : target.ExactSameLayerComponent finalLayer (lines a) (lines b)) : False := by
    apply targetZero
    refine ⟨target.exactLayerClusterOfLine finalLayer (lines b), ?_, ?_⟩
    · apply (target.mem_exactLayerClustersInComponent finalLayer _ _).mpr
      rw [target.exactLayerClusterToComponent_clusterOfLine]
      exact (target.exactLayerComponentOfLine_eq_iff finalLayer _ _).mpr
        (Relation.EqvGen.symm _ _ path)
    · rw [← deletion.exactLayerClusterEquiv_clusterOfLine layer b,
        deletion.exactLayerClusterRecollisionNumber_map layer siteInLayer]
      exact positive
  have notP : ¬ H.SameComponent (owner a) (owner p) :=
    fun path => cannotMeet p pPositive ((erased a p).mpr path)
  have notQ : ¬ H.SameComponent (owner a) (owner q) :=
    fun path => cannotMeet q qPositive ((erased a q).mpr path)
  have oldPQ : graph.SameComponent (owner p) (owner q) :=
    source.exactSameLayerComponent_auxiliary_sameComponent
      deletion.sourceWellFormed layer p q connected
  have notErasedPQ : ¬ H.SameComponent (owner p) (owner q) :=
    fun path => separated ((erased p q).mpr path)
  have avoids : ¬ H.SameComponent (owner a) u ∧ ¬ H.SameComponent (owner a) v := by
    rcases c2622_erased_trichotomy graph omitted u v endpoints oldPQ with
      same | direct | reverse
    · exact (notErasedPQ same).elim
    · constructor
      · intro reaches
        exact notP (Relation.EqvGen.trans _ _ _ reaches
          (Relation.EqvGen.symm _ _ direct.1))
      · intro reaches
        exact notQ (Relation.EqvGen.trans _ _ _ reaches direct.2)
    · constructor
      · intro reaches
        exact notQ (Relation.EqvGen.trans _ _ _ reaches reverse.2)
      · intro reaches
        exact notP (Relation.EqvGen.trans _ _ _ reaches
          (Relation.EqvGen.symm _ _ reverse.1))
  have survives (b : source.ExactLayerLine layer)
      (path : source.ExactSameLayerComponent layer a b) :
      target.ExactSameLayerComponent finalLayer (lines a) (lines b) := by
    have oldPath : graph.SameComponent (owner a) (owner b) :=
      source.exactSameLayerComponent_auxiliary_sameComponent
        deletion.sourceWellFormed layer a b path
    apply (erased a b).mpr
    rcases c2622_erased_trichotomy graph omitted u v endpoints oldPath with
      same | direct | reverse
    · exact same
    · exact (avoids.1 direct.1).elim
    · exact (avoids.2 reverse.1).elim
  constructor
  · rintro ⟨cluster, member, positive⟩
    revert member positive
    refine Quotient.inductionOn cluster ?_
    intro b member positive
    have same : source.exactLayerComponentOfLine layer b =
        source.exactLayerComponentOfLine layer a :=
      (source.mem_exactLayerClustersInComponent layer _ _).mp member
    have oldPath : source.ExactSameLayerComponent layer a b :=
      (source.exactLayerComponentOfLine_eq_iff layer a b).mp same.symm
    exact cannotMeet b positive (survives b oldPath)
  · intro b
    exact ⟨survives b, c2622_component_reflect deletion layer a b⟩

end

end Boltzmann.Molecule.ODeletion
