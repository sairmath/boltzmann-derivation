module

public import Boltzmann.Molecule.ODeletionExactLayerComponents
public import Boltzmann.Molecule.Cutting.FiniteMultigraphForestSeparatingEdge
public import Boltzmann.Molecule.ODeletionAutomaticNormalization
public import Boltzmann.Molecule.ODeletionAtSiteCanonicalConstruction

/-!
# An actual canonical separating O-deletion from original layer data

Original layer connectivity first supplies connectivity of the SAME exact
cluster owners in the original auxiliary multigraph. A source forest then
supplies a literal separating O-edge. Fullness supplies splice admissibility,
so its canonical deletion is constructed, and the actual erased-edge
correspondence proves separation of the SAME original particle lines.

No source graph path, chosen O-site, target molecule, target correspondence
or target separation is a caller input. Empty lines and literal O-identities
remain. Cyclicity is not needed for this one-step separation theorem; its
cyclic-cluster use, repeated refinement and recollision counts are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem c2603_lineAtAtom_branch (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (line : data.incidence.Line)
    (touch : data.incidence.AtomOnLine atom line) :
    let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
    line = data.incidence.lineOfEdge (data.incidence.portEdge pair.first) ∨
      line = data.incidence.lineOfEdge (data.incidence.portEdge pair.second) := by
  obtain ⟨port, hp, hl⟩ := touch
  have incidence : data.incidence.EdgeAtAtomOnSide atom (data.incidence.portSide port)
      (data.incidence.portEdge port) :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hp, rfl, rfl⟩
  obtain ⟨lower, upper, serial, whereEdge⟩ :=
    wf.linePathWellFormed.exists_serialAt_of_incidence incidence
  have owner : data.incidence.lineOfEdge lower = line := by
    rcases whereEdge with whereEdge | whereEdge
    · exact whereEdge ▸ hl
    · exact serial.2.2.trans (whereEdge ▸ hl)
  exact owner ▸
    (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom).serialBranch_line_eq_first_or_second serial

private theorem c2603_layerAtom_connects (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer)
    (adjacent : data.ExactLayerAdjacent layer first second) :
    (data.exactLayerAuxiliaryClusterMultigraph wf layer).SameComponent
      (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second) := by
  obtain ⟨atom, inLayer, firstOn, secondOn⟩ := adjacent
  cases kind : data.incidence.atomKind atom with
  | C =>
      have same : data.exactLayerClusterOfLine layer first =
          data.exactLayerClusterOfLine layer second := by
        rw [data.exactLayerClusterOfLine_eq_iff]
        exact Relation.EqvGen.rel _ _ ⟨atom, inLayer, kind, firstOn, secondOn⟩
      rw [same]
      exact Relation.EqvGen.refl _
  | O =>
      let actual : data.LayerOAtom layer := ⟨⟨atom, kind⟩, inLayer⟩
      let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
      let f := data.exactLayerClusterOfOBottomPort wf layer actual ⟨pair.first, pair.first_mem⟩
      let s := data.exactLayerClusterOfOBottomPort wf layer actual ⟨pair.second, pair.second_mem⟩
      have joined : (data.exactLayerAuxiliaryClusterMultigraph wf layer).SameComponent f s :=
        Relation.EqvGen.rel _ _ ⟨actual,
          data.exactLayerAuxiliaryClusterEndpoints_eq_pair wf layer actual pair⟩
      have owner_eq (a b : data.ExactLayerLine layer) (same : a.val = b.val) :
          data.exactLayerClusterOfLine layer a = data.exactLayerClusterOfLine layer b :=
        congrArg (data.exactLayerClusterOfLine layer) (Subtype.ext same)
      have firstOwner : data.exactLayerClusterOfLine layer first = f ∨
          data.exactLayerClusterOfLine layer first = s := by
        rcases c2603_lineAtAtom_branch data wf atom first.val firstOn with same | same
        · exact Or.inl (owner_eq _ _ same)
        · exact Or.inr (owner_eq _ _ same)
      have secondOwner : data.exactLayerClusterOfLine layer second = f ∨
          data.exactLayerClusterOfLine layer second = s := by
        rcases c2603_lineAtAtom_branch data wf atom second.val secondOn with same | same
        · exact Or.inl (owner_eq _ _ same)
        · exact Or.inr (owner_eq _ _ same)
      rcases firstOwner with hf | hf <;> rcases secondOwner with hs | hs
      · rw [hf, hs]; exact Relation.EqvGen.refl _
      · rw [hf, hs]; exact joined
      · rw [hf, hs]; exact Relation.EqvGen.symm _ _ joined
      · rw [hf, hs]; exact Relation.EqvGen.refl _

/-- Original complete layer connectivity produces connectivity of the SAME
exact cluster owners in the actual source auxiliary multigraph. No graph
connection, forest, source fullness or path is supplied separately. -/
theorem exactSameLayerComponent_auxiliary_sameComponent
    (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)
    (first second : data.ExactLayerLine layer)
    (connected : data.ExactSameLayerComponent layer first second) :
    (data.exactLayerAuxiliaryClusterMultigraph wf layer).SameComponent
      (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second) := by
  change Relation.EqvGen (data.ExactLayerAdjacent layer) first second at connected
  induction connected with
  | rel a b adjacent => exact c2603_layerAtom_connects data wf layer a b adjacent
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ firstIH secondIH =>
      exact Relation.EqvGen.trans _ _ _ firstIH secondIH

/-- Two distinct exact cluster owners in one original layer component of
a full source with a layer auxiliary forest admit an ACTUAL canonical
O-deletion separating their SAME original lines. The original layer O-atom,
its site, admissibility and replacement-bond target are produced internally.
The statement names that canonical result, not an arbitrary chosen target. -/
theorem exists_canonicalODeletion_separating_exactLayerLines
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (layer : AtomLayer data.layers.bounds)
    (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (first second : data.ExactLayerLine layer)
    (distinct : data.exactLayerClusterOfLine layer first ≠
      data.exactLayerClusterOfLine layer second)
    (connected : data.ExactSameLayerComponent layer first second) :
    ∃ omitted : data.LayerOAtom layer,
      let site := oDeletionSiteOfOAtom data wf omitted.val
      let result := canonicalODeletionAtSiteResult data site wf
        (oDeletionSiteOfOAtom_spliceAdmissible_of_full data wf full omitted.val)
      result.deletion.site.atom = omitted.val.val ∧
        ¬ result.target.ExactSameLayerComponent (AtomLayer.cast result.deletion.bounds_eq layer)
          (result.deletion.exactLayerLineEquiv layer first)
          (result.deletion.exactLayerLineEquiv layer second) := by
  let G := data.exactLayerAuxiliaryClusterMultigraph wf layer
  have graphConnected : G.SameComponent (data.exactLayerClusterOfLine layer first)
      (data.exactLayerClusterOfLine layer second) :=
    data.exactSameLayerComponent_auxiliary_sameComponent wf layer first second connected
  obtain ⟨omitted, separates⟩ :=
    G.exists_edge_erase_not_sameComponent_of_isForest forest distinct graphConnected
  let site := oDeletionSiteOfOAtom data wf omitted.val
  let result := canonicalODeletionAtSiteResult data site wf
    (oDeletionSiteOfOAtom_spliceAdmissible_of_full data wf full omitted.val)
  have siteAtom : result.deletion.site.atom = omitted.val.val := by
    rw [result.deletion_site]
    rfl
  have siteInLayer : data.layers.atomLayer result.deletion.site.atom = layer := by
    rw [siteAtom]
    exact omitted.property
  refine ⟨omitted, siteAtom, ?_⟩
  intro targetConnected
  have erased := (result.deletion.exactSameLayerComponent_iff_auxiliary_erase
    layer siteInLayer first second).mp targetConnected
  have sameO :
      (⟨⟨result.deletion.site.atom, result.deletion.site.isO⟩, siteInLayer⟩ :
        data.LayerOAtom layer) = omitted :=
    Subtype.ext (Subtype.ext siteAtom)
  change (G.edgeSubgraph (Finset.univ.erase
    (⟨⟨result.deletion.site.atom, result.deletion.site.isO⟩, siteInLayer⟩ :
      data.LayerOAtom layer))).SameComponent
      (data.exactLayerClusterOfLine layer first)
      (data.exactLayerClusterOfLine layer second) at erased
  rw [sameO] at erased
  exact separates erased

end

end Boltzmann.Molecule.MoleculeData
