module

public import Boltzmann.Combinatorics.FiniteMultigraphIso
public import Boltzmann.Combinatorics.FiniteMultigraphInsertEdge
public import Boltzmann.Molecule.DeletedClusterGraph
public import Boltzmann.Molecule.OCreationDeletedClusters

/-!
# The auxiliary-cluster endpoint law for one O-creation

This file combines the exact all-O-deleted cluster transport with the
intrinsic auxiliary cluster multigraph.  The new O-atom introduced by a
certified creation becomes precisely the graph edge joining the deleted
clusters owned by the two selected source edges.  The statement allows a
loop when those source owners coincide; no distinct-cluster premise is
silently added.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace OCreation

noncomputable section

/-- The O-atom identity inserted by one certified creation. -/
def insertedOAtom {source target : MoleculeData}
    (creation : OCreation source target) : target.incidence.OAtom :=
  ⟨creation.site.atom, creation.site.isO⟩

@[simp]
theorem insertedOAtom_val {source target : MoleculeData}
    (creation : OCreation source target) :
    creation.insertedOAtom.1 = creation.site.atom :=
  rfl

/-- Classify a target O-atom as the newly inserted atom or as the retained
copy of one source O-atom. -/
def oAtomToOption {source target : MoleculeData}
    (creation : OCreation source target) :
    target.incidence.OAtom → Option source.incidence.OAtom :=
  fun atom =>
    if hInserted : atom.1 = creation.site.atom then
      none
    else
      some ⟨creation.atomEquiv ⟨atom.1, hInserted⟩,
        (creation.atomKind_map ⟨atom.1, hInserted⟩).trans atom.2⟩

/-- Reinsert the distinguished O-atom, or transport a source O-atom into
the expanded target. -/
def optionToOAtom {source target : MoleculeData}
    (creation : OCreation source target) :
    Option source.incidence.OAtom → target.incidence.OAtom
  | none => creation.insertedOAtom
  | some atom =>
      ⟨(creation.atomEquiv.symm atom.1).1,
        (creation.atomKind_retained atom.1).trans atom.2⟩

@[simp]
theorem oAtomToOption_insertedOAtom {source target : MoleculeData}
    (creation : OCreation source target) :
    creation.oAtomToOption creation.insertedOAtom = none := by
  simp [oAtomToOption, insertedOAtom]

@[simp]
theorem optionToOAtom_none {source target : MoleculeData}
    (creation : OCreation source target) :
    creation.optionToOAtom none = creation.insertedOAtom :=
  rfl

@[simp]
theorem optionToOAtom_some_val {source target : MoleculeData}
    (creation : OCreation source target)
    (atom : source.incidence.OAtom) :
    (creation.optionToOAtom (some atom)).1 =
      (creation.atomEquiv.symm atom.1).1 :=
  rfl

/-- One creation adds exactly one O-atom identity. -/
def oAtomEquivOption {source target : MoleculeData}
    (creation : OCreation source target) :
    target.incidence.OAtom ≃ Option source.incidence.OAtom where
  toFun := creation.oAtomToOption
  invFun := creation.optionToOAtom
  left_inv := by
    intro atom
    by_cases hInserted : atom.1 = creation.site.atom
    · apply Subtype.ext
      simp [oAtomToOption, optionToOAtom, insertedOAtom, hInserted]
    · apply Subtype.ext
      simp [oAtomToOption, optionToOAtom, hInserted]
  right_inv := by
    intro atom
    cases atom with
    | none => simp
    | some atom =>
        have hRetained :
            (creation.atomEquiv.symm atom.1).1 ≠ creation.site.atom :=
          (creation.atomEquiv.symm atom.1).2
        simp [oAtomToOption, optionToOAtom, hRetained]

@[simp]
theorem oAtomEquivOption_insertedOAtom {source target : MoleculeData}
    (creation : OCreation source target) :
    creation.oAtomEquivOption creation.insertedOAtom = none :=
  creation.oAtomToOption_insertedOAtom

@[simp]
theorem oAtomEquivOption_symm_none {source target : MoleculeData}
    (creation : OCreation source target) :
    creation.oAtomEquivOption.symm none = creation.insertedOAtom :=
  rfl

/-- A certified O-creation increases the number of O-atom identities by
exactly one. -/
theorem card_oAtom_eq {source target : MoleculeData}
    (creation : OCreation source target) :
    Fintype.card target.incidence.OAtom =
      Fintype.card source.incidence.OAtom + 1 := by
  rw [Fintype.card_congr creation.oAtomEquivOption]
  exact Fintype.card_option

/-- The auxiliary-graph endpoint pair of a retained O-atom is transported
exactly by the deleted-cluster equivalence. -/
theorem map_deletedClusterEndpoints_retainedOAtom
    {source target : MoleculeData}
    (creation : OCreation source target)
    (atom : source.incidence.OAtom) :
    Sym2.map creation.deletedClusterEquiv.symm
        (target.incidence.deletedClusterEndpoints
          creation.target_wellFormed.atomsHaveTwoBottomPorts
          (creation.optionToOAtom (some atom))) =
      source.incidence.deletedClusterEndpoints
        creation.source_wellFormed.atomsHaveTwoBottomPorts atom := by
  let targetAtom : target.incidence.OAtom :=
    creation.optionToOAtom (some atom)
  let pair := target.incidence.bottomPortPair
    creation.target_wellFormed.atomsHaveTwoBottomPorts targetAtom.1
  obtain ⟨firstUpper, hfirstSerial⟩ :=
    creation.target_wellFormed.linePathWellFormed.exists_serialAt_portEdge
      pair.first_mem
  obtain ⟨secondUpper, hsecondSerial⟩ :=
    creation.target_wellFormed.linePathWellFormed.exists_serialAt_portEdge
      pair.second_mem
  have hfirstSource : source.incidence.SerialAt atom.1
      (creation.edgeMap (target.incidence.portEdge pair.first))
      (creation.edgeMap firstUpper) := by
    simpa [targetAtom, optionToOAtom] using
      creation.serialAt_map
        (creation.atomEquiv.symm atom.1).1
        (creation.atomEquiv.symm atom.1).2 hfirstSerial
  have hsecondSource : source.incidence.SerialAt atom.1
      (creation.edgeMap (target.incidence.portEdge pair.second))
      (creation.edgeMap secondUpper) := by
    simpa [targetAtom, optionToOAtom] using
      creation.serialAt_map
        (creation.atomEquiv.symm atom.1).1
        (creation.atomEquiv.symm atom.1).2 hsecondSerial
  have hsourceLines :
      source.incidence.lineOfEdge
          (creation.edgeMap (target.incidence.portEdge pair.first)) ≠
        source.incidence.lineOfEdge
          (creation.edgeMap (target.incidence.portEdge pair.second)) := by
    intro hlines
    apply pair.lineOfPortEdge_ne
      creation.target_wellFormed.linePathWellFormed
    apply creation.lineEquiv.injective
    exact (creation.lineOfEdge_map _).symm.trans
      (hlines.trans (creation.lineOfEdge_map _))
  have hsourceEndpoints :
      source.incidence.deletedClusterEndpoints
          creation.source_wellFormed.atomsHaveTwoBottomPorts atom =
        Sym2.mk
          (source.incidence.deletedClusterOfEdge
            (creation.edgeMap (target.incidence.portEdge pair.first)))
          (source.incidence.deletedClusterOfEdge
            (creation.edgeMap (target.incidence.portEdge pair.second))) := by
    apply (source.incidence.deletedClusterEndpoints_eq_iff
      creation.source_wellFormed.linePathWellFormed
      creation.source_wellFormed.atomsHaveTwoBottomPorts atom _ _).2
    exact ⟨creation.edgeMap (target.incidence.portEdge pair.first),
      creation.edgeMap firstUpper,
      creation.edgeMap (target.incidence.portEdge pair.second),
      creation.edgeMap secondUpper,
      hfirstSource, hsecondSource, hsourceLines, rfl, rfl⟩
  rw [target.incidence.deletedClusterEndpoints_eq_pair
    creation.target_wellFormed.atomsHaveTwoBottomPorts targetAtom pair]
  simp only [RawIncidence.deletedClusterOfBottomPort,
    creation.deletedClusterEquiv_symm_deletedClusterOfEdge, Sym2.map_mk]
  exact hsourceEndpoints.symm

/-- The intrinsic auxiliary-graph endpoint pair of the inserted O-atom is
the transported pair of deleted-cluster owners of the selected source
edges. -/
theorem deletedClusterEndpoints_insertedOAtom
    {source target : MoleculeData}
    (creation : OCreation source target) :
    target.incidence.deletedClusterEndpoints
        creation.target_wellFormed.atomsHaveTwoBottomPorts
        creation.insertedOAtom =
      Sym2.mk
        (creation.deletedClusterEquiv
          (source.incidence.deletedClusterOfEdge
            creation.firstReplacement))
        (creation.deletedClusterEquiv
          (source.incidence.deletedClusterOfEdge
            creation.secondReplacement)) := by
  apply (target.incidence.deletedClusterEndpoints_eq_iff
    creation.target_wellFormed.linePathWellFormed
    creation.target_wellFormed.atomsHaveTwoBottomPorts
    creation.insertedOAtom _ _).2
  exact ⟨creation.site.first.lower, creation.site.first.upper,
    creation.site.second.lower, creation.site.second.upper,
    creation.site.first.serial, creation.site.second.serial,
    creation.site.distinct_lines,
    creation.deletedClusterEquiv_first_lower.symm,
    creation.deletedClusterEquiv_second_lower.symm⟩

/-- Graph-level form of the exact inserted-edge endpoint law. -/
theorem deletedClusterGraph_connects_insertedOAtom
    {source target : MoleculeData}
    (creation : OCreation source target) :
    (target.incidence.deletedClusterGraph
      creation.target_wellFormed.atomsHaveTwoBottomPorts).Connects
        creation.insertedOAtom
        (creation.deletedClusterEquiv
          (source.incidence.deletedClusterOfEdge
            creation.firstReplacement))
        (creation.deletedClusterEquiv
          (source.incidence.deletedClusterOfEdge
            creation.secondReplacement)) := by
  exact creation.deletedClusterEndpoints_insertedOAtom

/-- After transporting the endpoint pair back to the source cluster
carrier, the inserted auxiliary edge has exactly the two selected source
owners as endpoints. -/
theorem map_deletedClusterEndpoints_insertedOAtom
    {source target : MoleculeData}
    (creation : OCreation source target) :
    Sym2.map creation.deletedClusterEquiv.symm
        (target.incidence.deletedClusterEndpoints
          creation.target_wellFormed.atomsHaveTwoBottomPorts
          creation.insertedOAtom) =
      Sym2.mk
        (source.incidence.deletedClusterOfEdge creation.firstReplacement)
        (source.incidence.deletedClusterOfEdge creation.secondReplacement) := by
  rw [creation.deletedClusterEndpoints_insertedOAtom]
  simp

/-- The source auxiliary graph with one literal extra edge at the two
selected deleted-cluster owners.  Existing edge identities are retained as
`some`; `none` is the newly inserted edge. -/
def deletedClusterGraphWithInsertedEdge
    {source target : MoleculeData}
    (creation : OCreation source target) :
    FiniteUndirectedMultigraph source.incidence.DeletedCluster
      (Option source.incidence.OAtom) :=
  (source.incidence.deletedClusterGraph
      creation.source_wellFormed.atomsHaveTwoBottomPorts).insertEdge
    (source.incidence.deletedClusterOfEdge creation.firstReplacement)
    (source.incidence.deletedClusterOfEdge creation.secondReplacement)

/-- One certified creation identifies the target auxiliary multigraph with
the source auxiliary multigraph plus exactly one edge at the selected
deleted-cluster owners.  This is a literal multigraph isomorphism, so loops
and parallel edges are preserved. -/
def deletedClusterGraphIsoWithInsertedEdge
    {source target : MoleculeData}
    (creation : OCreation source target) :
    FiniteUndirectedMultigraphIso
      (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts)
      creation.deletedClusterGraphWithInsertedEdge where
  vertexEquiv := creation.deletedClusterEquiv.symm
  edgeEquiv := creation.oAtomEquivOption
  endpoints_map := by
    intro atom
    cases hoption : creation.oAtomEquivOption atom with
    | none =>
        have hatom : atom = creation.insertedOAtom := by
          apply creation.oAtomEquivOption.injective
          exact hoption.trans
            creation.oAtomEquivOption_insertedOAtom.symm
        change Sym2.mk
            (source.incidence.deletedClusterOfEdge
              creation.firstReplacement)
            (source.incidence.deletedClusterOfEdge
              creation.secondReplacement) =
          Sym2.map creation.deletedClusterEquiv.symm
            (target.incidence.deletedClusterEndpoints
              creation.target_wellFormed.atomsHaveTwoBottomPorts atom)
        rw [hatom]
        exact creation.map_deletedClusterEndpoints_insertedOAtom.symm
    | some sourceAtom =>
        have hatom : atom =
            creation.optionToOAtom (some sourceAtom) := by
          apply creation.oAtomEquivOption.injective
          exact hoption.trans
            (creation.oAtomEquivOption.apply_symm_apply
              (some sourceAtom)).symm
        change source.incidence.deletedClusterEndpoints
            creation.source_wellFormed.atomsHaveTwoBottomPorts sourceAtom =
          Sym2.map creation.deletedClusterEquiv.symm
            (target.incidence.deletedClusterEndpoints
              creation.target_wellFormed.atomsHaveTwoBottomPorts atom)
        rw [hatom]
        exact creation.map_deletedClusterEndpoints_retainedOAtom sourceAtom |>.symm

/-- Foresthood of the target auxiliary multigraph is exactly foresthood of
the source graph with the one selected edge adjoined. -/
theorem deletedClusterGraph_isForest_iff_insertedEdge
    {source target : MoleculeData}
    (creation : OCreation source target) :
    (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts).IsForest ↔
      creation.deletedClusterGraphWithInsertedEdge.IsForest :=
  creation.deletedClusterGraphIsoWithInsertedEdge.isForest_iff

/-- Exact one-step forest criterion: creation preserves foresthood precisely
when its new O-edge joins two previously disconnected deleted-cluster graph
components. -/
theorem deletedClusterGraph_isForest_iff
    {source target : MoleculeData}
    (creation : OCreation source target) :
    (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts).IsForest ↔
      (source.incidence.deletedClusterGraph
          creation.source_wellFormed.atomsHaveTwoBottomPorts).IsForest ∧
        ¬ (source.incidence.deletedClusterGraph
          creation.source_wellFormed.atomsHaveTwoBottomPorts).SameComponent
            (source.incidence.deletedClusterOfEdge
              creation.firstReplacement)
            (source.incidence.deletedClusterOfEdge
              creation.secondReplacement) := by
  calc
    (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts).IsForest ↔
        creation.deletedClusterGraphWithInsertedEdge.IsForest :=
      creation.deletedClusterGraph_isForest_iff_insertedEdge
    _ ↔ (source.incidence.deletedClusterGraph
          creation.source_wellFormed.atomsHaveTwoBottomPorts).IsForest ∧
        ¬ (source.incidence.deletedClusterGraph
          creation.source_wellFormed.atomsHaveTwoBottomPorts).SameComponent
            (source.incidence.deletedClusterOfEdge
              creation.firstReplacement)
            (source.incidence.deletedClusterOfEdge
              creation.secondReplacement) :=
      FiniteUndirectedMultigraph.isForest_insertEdge_iff
        (source.incidence.deletedClusterGraph
          creation.source_wellFormed.atomsHaveTwoBottomPorts) _ _

/-- Circuit rank is transported exactly to the source graph with its one
new literal edge. -/
theorem deletedClusterGraph_circuitRank_eq_insertedEdge
    {source target : MoleculeData}
    (creation : OCreation source target) :
    (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts).circuitRank =
      creation.deletedClusterGraphWithInsertedEdge.circuitRank :=
  creation.deletedClusterGraphIsoWithInsertedEdge.circuitRank_eq

/-- A creation whose selected owners were already connected adds exactly
one to the auxiliary-graph circuit rank. -/
theorem deletedClusterGraph_circuitRank_eq_add_one_of_selectedSameComponent
    {source target : MoleculeData}
    (creation : OCreation source target)
    (hsame :
      (source.incidence.deletedClusterGraph
        creation.source_wellFormed.atomsHaveTwoBottomPorts).SameComponent
          (source.incidence.deletedClusterOfEdge creation.firstReplacement)
          (source.incidence.deletedClusterOfEdge
            creation.secondReplacement)) :
    (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts).circuitRank =
      (source.incidence.deletedClusterGraph
        creation.source_wellFormed.atomsHaveTwoBottomPorts).circuitRank + 1 := by
  calc
    (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts).circuitRank =
        creation.deletedClusterGraphWithInsertedEdge.circuitRank :=
      creation.deletedClusterGraph_circuitRank_eq_insertedEdge
    _ = (source.incidence.deletedClusterGraph
          creation.source_wellFormed.atomsHaveTwoBottomPorts).circuitRank + 1 :=
      FiniteUndirectedMultigraph.circuitRank_insertEdge_eq_add_one_of_sameComponent
        _ hsame

/-- A creation joining two previously disconnected owners preserves the
auxiliary-graph circuit rank. -/
theorem deletedClusterGraph_circuitRank_eq_of_selectedNotSameComponent
    {source target : MoleculeData}
    (creation : OCreation source target)
    (hnotSame :
      ¬ (source.incidence.deletedClusterGraph
        creation.source_wellFormed.atomsHaveTwoBottomPorts).SameComponent
          (source.incidence.deletedClusterOfEdge creation.firstReplacement)
          (source.incidence.deletedClusterOfEdge
            creation.secondReplacement)) :
    (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts).circuitRank =
      (source.incidence.deletedClusterGraph
        creation.source_wellFormed.atomsHaveTwoBottomPorts).circuitRank := by
  calc
    (target.incidence.deletedClusterGraph
        creation.target_wellFormed.atomsHaveTwoBottomPorts).circuitRank =
        creation.deletedClusterGraphWithInsertedEdge.circuitRank :=
      creation.deletedClusterGraph_circuitRank_eq_insertedEdge
    _ = (source.incidence.deletedClusterGraph
          creation.source_wellFormed.atomsHaveTwoBottomPorts).circuitRank :=
      FiniteUndirectedMultigraph.circuitRank_insertEdge_eq_of_not_sameComponent
        _ hnotSame

/-- If the two selected source clusters are already connected in the source
auxiliary graph, the created target auxiliary graph cannot be a forest. -/
theorem not_deletedClusterGraph_isForest_of_selectedSameComponent
    {source target : MoleculeData}
    (creation : OCreation source target)
    (hsame :
      (source.incidence.deletedClusterGraph
        creation.source_wellFormed.atomsHaveTwoBottomPorts).SameComponent
          (source.incidence.deletedClusterOfEdge creation.firstReplacement)
          (source.incidence.deletedClusterOfEdge
            creation.secondReplacement)) :
    ¬ (target.incidence.deletedClusterGraph
      creation.target_wellFormed.atomsHaveTwoBottomPorts).IsForest := by
  intro hforest
  have hextended :=
    creation.deletedClusterGraph_isForest_iff_insertedEdge.mp hforest
  let graph := source.incidence.deletedClusterGraph
    creation.source_wellFormed.atomsHaveTwoBottomPorts
  exact (graph.not_isForest_insertEdge_of_sameComponent hsame) hextended

/-- Consequently, foresthood of the target forces the selected source
clusters to lie in different source auxiliary-graph components. -/
theorem selectedClusters_not_sameComponent_of_deletedClusterGraph_isForest
    {source target : MoleculeData}
    (creation : OCreation source target)
    (hforest : (target.incidence.deletedClusterGraph
      creation.target_wellFormed.atomsHaveTwoBottomPorts).IsForest) :
    ¬ (source.incidence.deletedClusterGraph
      creation.source_wellFormed.atomsHaveTwoBottomPorts).SameComponent
        (source.incidence.deletedClusterOfEdge creation.firstReplacement)
        (source.incidence.deletedClusterOfEdge
          creation.secondReplacement) := by
  intro hsame
  exact creation.not_deletedClusterGraph_isForest_of_selectedSameComponent
    hsame hforest

end

end OCreation

end Boltzmann.Molecule
