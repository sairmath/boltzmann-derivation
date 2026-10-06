module

public import Boltzmann.Estimates.ActualFiniteLayerRefinement
public import Boltzmann.Molecule.ActualLayerRefinementPrefix
public import Boltzmann.Molecule.ODeletionExactLayerSeparation
public import Boltzmann.Molecule.ODeletionExactLayerComponents
public import Boltzmann.Molecule.ODeletionAtomLineTransport
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Molecule.ActualOperationStaged
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Boltzmann.Estimates.Prop97PerLeafCoreAdapter

/-!
# O-born empty ends: the separating deletions of Definition 12.8 create none

Locked arXiv:2408.07818v3: Definition 3.10(1) / Definition 8.1(1) (deleting an
O-atom; "if some `n_i` is absent ... the bond `(e1, e3)` should be replaced by a
free end at `n1`", printed pp. 28, 67), Proposition 8.13 (p. 72), Definition
12.8(1) and Proposition 12.9, proof part 1 (i) (pp. 137–138).

A certified deletion `ODeletion source target` splices each of the two serial
strands of the deleted O-atom into one replacement edge (`OSpliceEdgeForms`).
The `freeFree` case turns a strand whose two edges are free ends into an EMPTY
end of the target: the deleted atom was the only atom of that particle line.
Such an "O-born" empty end of a leaf target carries the deleted clock through
`restoredObservable` (the contact indicator of `restoredObservable_step_eq_contact_indicator`
couples its coordinate with the other strand), so the restored test does not
factorize in that coordinate.

This module proves that the deletions the paper (and the actual refinement
producer) performs never create such an end. Definition 12.8(1) deletes an
O-atom only when the deletion disconnects two cyclic clusters of one layer
component (`ODeletionPrefix.IsExactLayerRefining`). An O-atom that is the only
atom of a line is a PENDANT edge of the auxiliary cluster multigraph (the
cluster of that line is the singleton of a C-empty line, met by no other
O-atom), so erasing it disconnects no two other clusters, while clusters of
positive recollision number are never that singleton.

## What is proved

* `FiniteUndirectedMultigraph.sameComponent_erase_pendant_edge`: erasing an
  edge which is the only edge meeting a vertex keeps every connection between
  two other vertices.
* `ODeletion.atom_eq_site_of_firstReplacement_emptyEnd` (and `second`): if a
  replacement edge is an empty end, every atom of the source line of that
  strand is the deleted atom.
* `ODeletion.firstReplacement_ne_emptyEnd_of_separates`,
  `ODeletion.secondReplacement_ne_emptyEnd_of_separates`,
  `ODeletion.splicesNoEmptyEnd_of_separates`: **a deletion satisfying the step
  criterion of `IsExactLayerRefining` splices no empty end.**
* `ODeletionPrefix.splicesNoEmptyEnd_of_isExactLayerRefining`,
  `ODeletionPrefix.splicesNoEmptyEnd_append`,
  `ODeletionPrefix.splicesNoEmptyEnd_of_isCompletedOriginalLayerRefinement`,
  `ODeletionPrefix.splicesNoEmptyEnd_done`: the same for the actual refinement
  prefixes (and the identity prefix).
* `ODeletionPrefix.edgeForm_emptyEnd_of_edgeMap`,
  `ODeletionPrefix.exists_emptyEnd_preimage`: under a prefix splicing no empty
  end, every original preimage of a target empty end is an original empty end
  (no deleted O-atom lies on its line), and every target empty end has one;
  `ODeletionPrefix.edgeForm_edgeMap_ne_emptyEnd_of_port`: an original edge with
  a port (e.g. an edge of a deleted O-atom, whose clock the restoration reads)
  never becomes an empty end.
* `NoOBornEmptyEndCore`, `noOBornEmptyEndCore_of_traces`,
  `NoOBornEmptyEndCore.edgeMap_ne_emptyEnd_of_port`: the per-leaf form, the
  hypothesis under which every empty end of every leaf target is an original
  empty end, so that no restored deleted clock couples its coordinate.

## Nonclaims

No integral is bounded. That a Proposition 9.7 Output's word uses only such
traces is a property of the producer (its packets carry
`IsCompletedOriginalLayerRefinement`, or the identity trace), not of an
arbitrary `PerLeafCore`; an arbitrary certified prefix may delete the only atom
of a line.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-! ## Erasing a pendant edge -/

namespace Boltzmann.Combinatorics.FiniteUndirectedMultigraph

variable {Vertex : Type*} {Edge : Type*} [Fintype Vertex] [Fintype Edge]

/-- **Erasing a pendant edge keeps the other connections.** If `omitted` meets
`pendant` and is the only edge meeting it, a connection between two vertices
other than `pendant` survives the erasure of `omitted`. -/
theorem sameComponent_erase_pendant_edge {dec : DecidableEq Edge}
    (G : FiniteUndirectedMultigraph Vertex Edge) (omitted : Edge) (pendant : Vertex)
    (meets : pendant ∈ G.endpoints omitted)
    (only : ∀ edge, pendant ∈ G.endpoints edge → edge = omitted)
    {u v : Vertex} (hu : u ≠ pendant) (hv : v ≠ pendant)
    (same : G.SameComponent u v) :
    (G.edgeSubgraph (@Finset.erase Edge dec Finset.univ omitted)).SameComponent u v := by
  classical
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp meets
  have step : ∀ x y, G.Adjacent x y →
      (G.edgeSubgraph (@Finset.erase Edge dec Finset.univ omitted)).SameComponent
        (if x = pendant then w else x) (if y = pendant then w else y) := by
    rintro x y ⟨edge, hedge⟩
    have ends : G.endpoints edge = Sym2.mk x y := hedge
    by_cases he : edge = omitted
    · rw [he] at ends
      have pair : Sym2.mk x y = Sym2.mk pendant w := ends.symm.trans hw
      rcases Sym2.eq_iff.mp pair with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy, ite_eq_left rfl, ite_self]
        exact Relation.EqvGen.refl _
      · rw [hx, hy, ite_eq_left rfl, ite_self]
        exact Relation.EqvGen.refl _
    · have notMeet : pendant ∉ G.endpoints edge := fun meet => he (only edge meet)
      have hx : x ≠ pendant := by
        intro equal
        apply notMeet
        rw [ends, ← equal]
        exact Sym2.mem_mk_left x y
      have hy : y ≠ pendant := by
        intro equal
        apply notMeet
        rw [ends, ← equal]
        exact Sym2.mem_mk_right x y
      rw [ite_eq_right hx, ite_eq_right hy]
      exact Relation.EqvGen.rel _ _
        ⟨⟨edge, Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩⟩, ends⟩
  have lift : ∀ x y, G.SameComponent x y →
      (G.edgeSubgraph (@Finset.erase Edge dec Finset.univ omitted)).SameComponent
        (if x = pendant then w else x) (if y = pendant then w else y) := by
    intro x y hxy
    induction hxy with
    | rel a b hab => exact step a b hab
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have result := lift u v same
  rw [ite_eq_right hu, ite_eq_right hv] at result
  exact result

end Boltzmann.Combinatorics.FiniteUndirectedMultigraph

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

/-! ## A line through an empty end carries no atom -/

namespace MoleculeData

/-- **A line containing an empty end carries no atom.** -/
theorem not_atomOnLine_of_emptyEnd (data : MoleculeData) (wf : data.WellFormed)
    {e : data.incidence.Edge} (empty : data.incidence.edgeForm e = .emptyEnd)
    (atom : data.incidence.Atom) :
    ¬ data.incidence.AtomOnLine atom (data.incidence.lineOfEdge e) := by
  intro on
  have bottom := wf.linePathWellFormed.lineEnds.bottomEndOf_lineOfEdge
    (⟨e, data.incidence.isBottomEnd_of_emptyEnd empty⟩ : data.incidence.BottomEnd)
  have emptyBottom : data.incidence.edgeForm
      (wf.linePathWellFormed.lineEnds.bottomEndOf (data.incidence.lineOfEdge e)).1 =
        .emptyEnd := by
    rw [bottom]
    exact empty
  have none := data.incidence.atomsOnLine_eq_empty_of_bottom_emptyEnd
    wf.linePathWellFormed (data.incidence.lineOfEdge e) emptyBottom
  have member : atom ∈ data.incidence.atomsOnLine (data.incidence.lineOfEdge e) :=
    (data.incidence.mem_atomsOnLine _ _).mpr on
  rw [none] at member
  exact Finset.notMem_empty _ member

end MoleculeData

/-! ## The line of an empty splice has only the deleted atom -/

namespace ODeletion

variable {source target : MoleculeData}

/-- The deleted atom lies on the line of its first strand. -/
theorem site_atomOnLine_first (deletion : ODeletion source target) :
    source.incidence.AtomOnLine deletion.site.atom
      (source.incidence.lineOfEdge deletion.site.first.lower) :=
  source.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide
    ((deletion.site.bottom_edges deletion.site.first.lower).mpr (Or.inl rfl))

/-- The deleted atom lies on the line of its second strand. -/
theorem site_atomOnLine_second (deletion : ODeletion source target) :
    source.incidence.AtomOnLine deletion.site.atom
      (source.incidence.lineOfEdge deletion.site.second.lower) :=
  source.atomOnLine_lineOfEdge_of_edgeAtAtomOnSide
    ((deletion.site.bottom_edges deletion.site.second.lower).mpr (Or.inr rfl))

/-- A retained atom on a source line whose image line carries no atom is
impossible: the deleted atom is the only atom of such a line. -/
private theorem atom_eq_site_of_image_line_empty (deletion : ODeletion source target)
    (line : source.incidence.Line)
    (noAtom : ∀ atom, ¬ target.incidence.AtomOnLine atom (deletion.lineEquiv line))
    (atom : source.incidence.Atom) (on : source.incidence.AtomOnLine atom line) :
    atom = deletion.site.atom := by
  by_contra different
  exact noAtom _ ((deletion.atomOnLine_atomEquiv_iff ⟨atom, different⟩ line).mpr on)

/-- **An empty first splice: the deleted atom is the only atom of the first
strand's line.** -/
theorem atom_eq_site_of_firstReplacement_emptyEnd (deletion : ODeletion source target)
    (empty : target.incidence.edgeForm deletion.firstReplacement = .emptyEnd)
    (atom : source.incidence.Atom)
    (on : source.incidence.AtomOnLine atom
      (source.incidence.lineOfEdge deletion.site.first.lower)) :
    atom = deletion.site.atom := by
  refine deletion.atom_eq_site_of_image_line_empty _ (fun other => ?_) atom on
  have line : deletion.lineEquiv (source.incidence.lineOfEdge deletion.site.first.lower) =
      target.incidence.lineOfEdge deletion.firstReplacement := by
    rw [← deletion.lineOfEdge_map, deletion.edgeMap_first_lower]
  rw [line]
  exact target.not_atomOnLine_of_emptyEnd deletion.targetWellFormed empty other

/-- **An empty second splice: the deleted atom is the only atom of the second
strand's line.** -/
theorem atom_eq_site_of_secondReplacement_emptyEnd (deletion : ODeletion source target)
    (empty : target.incidence.edgeForm deletion.secondReplacement = .emptyEnd)
    (atom : source.incidence.Atom)
    (on : source.incidence.AtomOnLine atom
      (source.incidence.lineOfEdge deletion.site.second.lower)) :
    atom = deletion.site.atom := by
  refine deletion.atom_eq_site_of_image_line_empty _ (fun other => ?_) atom on
  have line : deletion.lineEquiv (source.incidence.lineOfEdge deletion.site.second.lower) =
      target.incidence.lineOfEdge deletion.secondReplacement := by
    rw [← deletion.lineOfEdge_map, deletion.edgeMap_second_lower]
  rw [line]
  exact target.not_atomOnLine_of_emptyEnd deletion.targetWellFormed empty other

/-! ## A lone O-atom is a pendant edge of the auxiliary cluster multigraph -/

/-- **The separation criterion with a lone-atom strand is impossible.** Let the
deleted O-atom lie in `layer` and let `strandLine` be a line through it whose
only atom is the deleted atom. Then the deletion does not separate two lines of
positive-recollision clusters that are connected in the layer. -/
private theorem not_separates_of_lone_line (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (strandLine : source.incidence.Line)
    (onStrand : source.incidence.AtomOnLine deletion.site.atom strandLine)
    (lone : ∀ atom, source.incidence.AtomOnLine atom strandLine → atom = deletion.site.atom)
    (bottomBranch : strandLine =
        source.incidence.lineOfEdge (source.incidence.portEdge
          (source.incidence.bottomPortPair deletion.sourceWellFormed.atomsHaveTwoBottomPorts
            deletion.site.atom).first) ∨
      strandLine =
        source.incidence.lineOfEdge (source.incidence.portEdge
          (source.incidence.bottomPortPair deletion.sourceWellFormed.atomsHaveTwoBottomPorts
            deletion.site.atom).second))
    (p q : source.ExactLayerLine layer)
    (pPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer p))
    (qPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer q))
    (connected : source.ExactSameLayerComponent layer p q) :
    target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer p) (deletion.exactLayerLineEquiv layer q) := by
  classical
  let wf := deletion.sourceWellFormed
  let G := source.exactLayerAuxiliaryClusterMultigraph wf layer
  let omitted : source.LayerOAtom layer := ⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩
  -- the lone line as a line of the layer, and its singleton cluster
  let lone' : source.ExactLayerLine layer :=
    source.exactLayerLineOfAtomOnLine wf layer deletion.site.atom siteInLayer strandLine onStrand
  have cEmpty : source.ExactLayerCEmptyLine layer lone' := by
    rintro ⟨atom, _, kind, onLine⟩
    have equal := lone atom onLine
    rw [equal, deletion.site.isO] at kind
    cases kind
  let pendant := source.exactLayerClusterOfLine layer lone'
  have pendantRank : source.exactLayerClusterRecollisionNumber wf layer pendant = 0 :=
    source.exactLayerClusterRecollisionNumber_of_cEmpty wf layer lone' cEmpty
  have pNe : source.exactLayerClusterOfLine layer p ≠ pendant := by
    intro equal
    have positive := pPositive
    change 0 < source.exactLayerClusterRecollisionNumber wf layer
      (source.exactLayerClusterOfLine layer p) at positive
    rw [equal, pendantRank] at positive
    exact lt_irrefl 0 positive
  have qNe : source.exactLayerClusterOfLine layer q ≠ pendant := by
    intro equal
    have positive := qPositive
    change 0 < source.exactLayerClusterRecollisionNumber wf layer
      (source.exactLayerClusterOfLine layer q) at positive
    rw [equal, pendantRank] at positive
    exact lt_irrefl 0 positive
  -- a cluster owned by a bottom branch line at an O-atom is the pendant only on the lone line
  have ownerOfPort : ∀ (atom : source.LayerOAtom layer)
      (port : source.ExactLayerOBottomPort layer atom),
      source.exactLayerClusterOfOBottomPort wf layer atom port = pendant →
        atom = omitted := by
    intro atom port equal
    have sameCluster : source.ExactSameLayerCluster layer lone'
        (source.exactLayerLineOfAtomOnLine wf layer atom.1.1 atom.2
          (source.incidence.lineOfEdge (source.incidence.portEdge port.1))
          (source.atomOnLine_lineOfEdge_portEdge port.2)) :=
      (source.exactLayerClusterOfLine_eq_iff layer _ _).mp equal.symm
    have sameLine := sameCluster.eq_of_cEmpty cEmpty
    have lineValue : strandLine =
        source.incidence.lineOfEdge (source.incidence.portEdge port.1) :=
      congrArg Subtype.val sameLine
    have onLone : source.incidence.AtomOnLine atom.1.1 strandLine := by
      rw [lineValue]
      exact source.atomOnLine_lineOfEdge_portEdge port.2
    have atomEq := lone atom.1.1 onLone
    apply Subtype.ext
    apply Subtype.ext
    exact atomEq
  have only : ∀ edge : source.LayerOAtom layer, pendant ∈ G.endpoints edge → edge = omitted := by
    intro edge meet
    change pendant ∈ source.exactLayerAuxiliaryClusterEndpoints wf layer edge at meet
    unfold MoleculeData.exactLayerAuxiliaryClusterEndpoints at meet
    rcases Sym2.mem_iff.mp meet with first | second
    · exact ownerOfPort edge _ first.symm
    · exact ownerOfPort edge _ second.symm
  have meets : pendant ∈ G.endpoints omitted := by
    change pendant ∈ source.exactLayerAuxiliaryClusterEndpoints wf layer omitted
    unfold MoleculeData.exactLayerAuxiliaryClusterEndpoints
    rw [Sym2.mem_iff]
    rcases bottomBranch with first | second
    · left
      change source.exactLayerClusterOfLine layer lone' =
        source.exactLayerClusterOfLine layer _
      congr 1
      exact Subtype.ext first
    · right
      change source.exactLayerClusterOfLine layer lone' =
        source.exactLayerClusterOfLine layer _
      congr 1
      exact Subtype.ext second
  have sourceConnected : G.SameComponent (source.exactLayerClusterOfLine layer p)
      (source.exactLayerClusterOfLine layer q) :=
    source.exactSameLayerComponent_auxiliary_sameComponent wf layer p q connected
  refine (deletion.exactSameLayerComponent_iff_auxiliary_erase layer siteInLayer p q).mpr ?_
  exact FiniteUndirectedMultigraph.sameComponent_erase_pendant_edge G omitted pendant meets only
    pNe qNe sourceConnected

/-- **A separating deletion has a nonempty first splice.** The step criterion
of `IsExactLayerRefining` (Definition 12.8(1)) excludes deleting the only atom
of the first strand's line. -/
theorem firstReplacement_ne_emptyEnd_of_separates (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (p q : source.ExactLayerLine layer)
    (pPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer p))
    (qPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer q))
    (connected : source.ExactSameLayerComponent layer p q)
    (separated : ¬ target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer p) (deletion.exactLayerLineEquiv layer q)) :
    target.incidence.edgeForm deletion.firstReplacement ≠ .emptyEnd := by
  intro empty
  apply separated
  exact deletion.not_separates_of_lone_line layer siteInLayer
    (source.incidence.lineOfEdge deletion.site.first.lower) deletion.site_atomOnLine_first
    (deletion.atom_eq_site_of_firstReplacement_emptyEnd empty)
    ((source.incidence.bottomPortPair deletion.sourceWellFormed.atomsHaveTwoBottomPorts
      deletion.site.atom).serialBranch_line_eq_first_or_second deletion.site.first.serial)
    p q pPositive qPositive connected

/-- **A separating deletion has a nonempty second splice.** -/
theorem secondReplacement_ne_emptyEnd_of_separates (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (p q : source.ExactLayerLine layer)
    (pPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer p))
    (qPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer q))
    (connected : source.ExactSameLayerComponent layer p q)
    (separated : ¬ target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer p) (deletion.exactLayerLineEquiv layer q)) :
    target.incidence.edgeForm deletion.secondReplacement ≠ .emptyEnd := by
  intro empty
  apply separated
  exact deletion.not_separates_of_lone_line layer siteInLayer
    (source.incidence.lineOfEdge deletion.site.second.lower) deletion.site_atomOnLine_second
    (deletion.atom_eq_site_of_secondReplacement_emptyEnd empty)
    ((source.incidence.bottomPortPair deletion.sourceWellFormed.atomsHaveTwoBottomPorts
      deletion.site.atom).serialBranch_line_eq_first_or_second deletion.site.second.serial)
    p q pPositive qPositive connected

/-- **A deletion splices no empty end**: neither replacement edge is an empty
end (no `OSpliceEdgeForms.freeFree` splice). -/
def SplicesNoEmptyEnd (deletion : ODeletion source target) : Prop :=
  target.incidence.edgeForm deletion.firstReplacement ≠ .emptyEnd ∧
    target.incidence.edgeForm deletion.secondReplacement ≠ .emptyEnd

/-- **A separating deletion (Definition 12.8(1)) splices no empty end.** -/
theorem splicesNoEmptyEnd_of_separates (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (p q : source.ExactLayerLine layer)
    (pPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer p))
    (qPositive : 0 < source.exactLayerClusterRecollisionNumber deletion.sourceWellFormed layer
      (source.exactLayerClusterOfLine layer q))
    (connected : source.ExactSameLayerComponent layer p q)
    (separated : ¬ target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
      (deletion.exactLayerLineEquiv layer p) (deletion.exactLayerLineEquiv layer q)) :
    deletion.SplicesNoEmptyEnd :=
  ⟨deletion.firstReplacement_ne_emptyEnd_of_separates layer siteInLayer p q pPositive qPositive
      connected separated,
    deletion.secondReplacement_ne_emptyEnd_of_separates layer siteInLayer p q pPositive qPositive
      connected separated⟩

/-- Under a deletion splicing no empty end, an original edge whose image is an
empty end is itself an original empty end. -/
theorem edgeForm_emptyEnd_of_edgeMap (deletion : ODeletion source target)
    (no : deletion.SplicesNoEmptyEnd) (edge : source.incidence.Edge)
    (empty : target.incidence.edgeForm (deletion.edgeMap edge) = .emptyEnd) :
    source.incidence.edgeForm edge = .emptyEnd := by
  by_cases removed : edge ∈ deletion.site.removedEdges
  · exfalso
    have cases : edge = deletion.site.first.lower ∨ edge = deletion.site.first.upper ∨
        edge = deletion.site.second.lower ∨ edge = deletion.site.second.upper := by
      simpa [ODeletionSite.removedEdges] using removed
    rcases cases with h | h | h | h
    · rw [h, deletion.edgeMap_first_lower] at empty
      exact no.1 empty
    · rw [h, deletion.edgeMap_first_upper] at empty
      exact no.1 empty
    · rw [h, deletion.edgeMap_second_lower] at empty
      exact no.2 empty
    · rw [h, deletion.edgeMap_second_upper] at empty
      exact no.2 empty
  · have form := deletion.survivingEdgeForm_map ⟨edge, removed⟩
    rw [← form]
    exact empty

end ODeletion

/-! ## Deletion prefixes -/

namespace ODeletionPrefix

/-- **No step of the prefix splices an empty end.** -/
def SplicesNoEmptyEnd : {source target : MoleculeData} → ODeletionPrefix source target → Prop
  | _, _, .done _ _ => True
  | _, _, .step first rest => first.SplicesNoEmptyEnd ∧ SplicesNoEmptyEnd rest

theorem splicesNoEmptyEnd_done (data : MoleculeData) (wellFormed : data.WellFormed) :
    (ODeletionPrefix.done data wellFormed).SplicesNoEmptyEnd :=
  trivial

/-- **The separating prefixes of Definition 12.8(1) splice no empty end.** -/
theorem splicesNoEmptyEnd_of_isExactLayerRefining :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target)
      (layer : AtomLayer source.layers.bounds),
      trace.IsExactLayerRefining layer → trace.SplicesNoEmptyEnd
  | _, _, .done _ _, _, _ => trivial
  | _, _, .step first rest, layer, refining => by
      obtain ⟨siteInLayer, ⟨p, q, pPositive, qPositive, _distinct, connected, separated⟩,
        restRefining⟩ := refining
      exact ⟨first.splicesNoEmptyEnd_of_separates layer siteInLayer p q pPositive qPositive
          connected separated,
        splicesNoEmptyEnd_of_isExactLayerRefining rest _ restRefining⟩

/-- Concatenation splices no empty end when both parts splice none. -/
theorem splicesNoEmptyEnd_append :
    ∀ {source middle target : MoleculeData} (first : ODeletionPrefix source middle)
      (second : ODeletionPrefix middle target),
      first.SplicesNoEmptyEnd → second.SplicesNoEmptyEnd →
        (ActualProfileCutTree.P818.ODeletionPrefixAppend.append first second).SplicesNoEmptyEnd
  | _, _, _, .done _ _, _, _, hsecond => hsecond
  | _, _, _, .step _ tail, second, hfirst, hsecond =>
      ⟨hfirst.1, splicesNoEmptyEnd_append tail second hfirst.2 hsecond⟩

/-- An empty prefix splices nothing. -/
theorem splicesNoEmptyEnd_of_stepCount_eq_zero :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target),
      trace.stepCount = 0 → trace.SplicesNoEmptyEnd
  | _, _, .done _ _, _ => trivial
  | _, _, .step _ rest, zero => by
      change rest.stepCount + 1 = 0 at zero
      omega

/-- **The completed original-layer refinements (Definition 12.8 and
Proposition 12.9) splice no empty end.** -/
theorem splicesNoEmptyEnd_of_isCompletedOriginalLayerRefinement {bounds : LayerBounds} :
    ∀ (layers : List (AtomLayer bounds)) {source target : MoleculeData}
      (trace : ODeletionPrefix source target) (boundsEq : bounds = source.layers.bounds),
      trace.IsCompletedOriginalLayerRefinement boundsEq layers → trace.SplicesNoEmptyEnd
  | [], _, _, trace, _, completed => trace.splicesNoEmptyEnd_of_stepCount_eq_zero completed
  | layer :: layers, _, _, trace, boundsEq, completed => by
      obtain ⟨middle, block, rest, rfl, refining, _terminal, restCompleted⟩ := completed
      exact splicesNoEmptyEnd_append block rest
        (block.splicesNoEmptyEnd_of_isExactLayerRefining _ refining)
        (splicesNoEmptyEnd_of_isCompletedOriginalLayerRefinement layers rest _ restCompleted)

/-- **Under a prefix splicing no empty end, every original preimage of a target
empty end is an original empty end**: no deleted O-atom lies on its line, so no
deleted clock reads its coordinate. -/
theorem edgeForm_emptyEnd_of_edgeMap :
    ∀ {source target : MoleculeData} (trace : ODeletionPrefix source target),
      trace.SplicesNoEmptyEnd → ∀ edge : source.incidence.Edge,
        target.incidence.edgeForm (trace.edgeMap edge) = .emptyEnd →
          source.incidence.edgeForm edge = .emptyEnd
  | _, _, .done _ _, _, _, empty => empty
  | _, _, .step first rest, no, edge, empty => by
      have middle := edgeForm_emptyEnd_of_edgeMap rest no.2 (first.edgeMap edge) empty
      exact first.edgeForm_emptyEnd_of_edgeMap no.1 edge middle

/-- Every empty end of the target of a prefix splicing no empty end is the
image of an original empty end. -/
theorem exists_emptyEnd_preimage {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (no : trace.SplicesNoEmptyEnd)
    (edge : target.incidence.Edge) (empty : target.incidence.edgeForm edge = .emptyEnd) :
    ∃ original : source.incidence.Edge, trace.edgeMap original = edge ∧
      source.incidence.edgeForm original = .emptyEnd := by
  obtain ⟨original, rfl⟩ := trace.edgeMap_surjective edge
  exact ⟨original, rfl, trace.edgeForm_emptyEnd_of_edgeMap no original empty⟩

/-- **An original edge with a port never becomes an empty end** under a prefix
splicing no empty end. In particular the edges of every deleted O-atom, which
carry the incoming pair read by its restored clock, are never empty ends of the
target. -/
theorem edgeForm_edgeMap_ne_emptyEnd_of_port {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (no : trace.SplicesNoEmptyEnd)
    (port : source.incidence.Port) :
    target.incidence.edgeForm (trace.edgeMap (source.incidence.portEdge port)) ≠ .emptyEnd := by
  intro empty
  exact source.incidence.portEdge_ne_emptyEnd trace.source_wellFormed.linePathWellFormed port
    (trace.edgeForm_emptyEnd_of_edgeMap no _ empty)

end ODeletionPrefix

end

end Boltzmann.Molecule

/-! ## The per-leaf form -/

namespace Boltzmann.Estimates.Section92ActualOBornEmptyEnds

open Boltzmann.Molecule Boltzmann.HardSphere.Proposition97Qualified

variable {source : InitialGainMolecule} {family : Family} {d : ℕ}
  {epsilon : ℝ} {constants : Constants}
  {input : QualifiedSourceInput source family d epsilon}

/-- **No O-born empty end in any leaf**: the deletion prefix of every leaf
splices no empty end. Every empty end of every leaf target is then an original
empty end (`ODeletionPrefix.exists_emptyEnd_preimage`). -/
def NoOBornEmptyEndCore (output : PerLeafCore constants input) : Prop :=
  ∀ leaf : Leaf output.word, (output.word.trace leaf.1).SplicesNoEmptyEnd

/-- A word whose every deletion prefix splices no empty end (e.g. completed
refinements, `ODeletionPrefix.splicesNoEmptyEnd_of_isCompletedOriginalLayerRefinement`,
or the identity) has no O-born empty end. -/
theorem noOBornEmptyEndCore_of_traces (output : PerLeafCore constants input)
    (traces : ∀ β, (output.word.trace β).SplicesNoEmptyEnd) :
    NoOBornEmptyEndCore output :=
  fun leaf => traces leaf.1

/-- Under `NoOBornEmptyEndCore`, an original edge with a port (for instance an
edge of a deleted O-atom) is never read on an empty end of a leaf target. -/
theorem NoOBornEmptyEndCore.edgeMap_ne_emptyEnd_of_port {output : PerLeafCore constants input}
    (no : NoOBornEmptyEndCore output) (leaf : Leaf output.word)
    (port : source.molecule.data.incidence.Port) :
    (output.word.target leaf.1).incidence.edgeForm
        ((output.word.trace leaf.1).edgeMap (source.molecule.data.incidence.portEdge port)) ≠
      .emptyEnd :=
  (output.word.trace leaf.1).edgeForm_edgeMap_ne_emptyEnd_of_port (no leaf) port

/-- Under `NoOBornEmptyEndCore`, every empty end of a leaf target is the image of
an original empty end. -/
theorem NoOBornEmptyEndCore.exists_emptyEnd_preimage {output : PerLeafCore constants input}
    (no : NoOBornEmptyEndCore output) (leaf : Leaf output.word)
    (edge : (output.word.target leaf.1).incidence.Edge)
    (empty : (output.word.target leaf.1).incidence.edgeForm edge = .emptyEnd) :
    ∃ original : source.molecule.data.incidence.Edge,
      (output.word.trace leaf.1).edgeMap original = edge ∧
        source.molecule.data.incidence.edgeForm original = .emptyEnd :=
  (output.word.trace leaf.1).exists_emptyEnd_preimage (no leaf) edge empty

end Boltzmann.Estimates.Section92ActualOBornEmptyEnds
