module

public import Boltzmann.Molecule.ODeletionExactLayerReaders
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction
public import Boltzmann.Molecule.DeletedClusterGraphComponents

/-!
# Actual O-deletion components and the exact erased layer O-edge

For a certified deletion whose site lies in the selected physical layer,
complete target-layer connectivity of the SAME mapped lines is exactly
connectivity of their original exact cluster owners after erasing that SAME
O-atom edge from the original auxiliary multigraph. Retained target atoms
give the forward direction; the actual cluster map followed by the target
component-owner map gives the reverse direction.

No forest, full-source, chosen-site, target-connectivity or rank premise is
assumed. Loops, parallel O identities and reflexive empty-line cases remain.
This is a source bridge, not a refinement algorithm or a counting theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem c2601_lineAtAtom_branch (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (line : data.incidence.Line)
    (touch : data.incidence.AtomOnLine atom line) :
    let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
    line = data.incidence.lineOfEdge (data.incidence.portEdge pair.first) ∨
      line = data.incidence.lineOfEdge (data.incidence.portEdge pair.second) := by
  obtain ⟨port, hp, hl⟩ := touch
  have hi : data.incidence.EdgeAtAtomOnSide atom (data.incidence.portSide port)
      (data.incidence.portEdge port) :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hp, rfl, rfl⟩
  obtain ⟨lower, upper, serial, whereEdge⟩ :=
    wf.linePathWellFormed.exists_serialAt_of_incidence hi
  have owner : data.incidence.lineOfEdge lower = line := by
    rcases whereEdge with whereEdge | whereEdge
    · exact whereEdge ▸ hl
    · exact serial.2.2.trans (whereEdge ▸ hl)
  exact owner ▸
    (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom).serialBranch_line_eq_first_or_second serial

private theorem c2601_clusterOwner_eq (data : MoleculeData)
    (layer : AtomLayer data.layers.bounds) (first second : data.ExactLayerLine layer)
    (same : first.val = second.val) :
    data.exactLayerClusterOfLine layer first = data.exactLayerClusterOfLine layer second :=
  congrArg (data.exactLayerClusterOfLine layer) (Subtype.ext same)

-- Adapted from the source-local argument in Section10/ExactLayerCyclePaths;
-- no compiled private declaration from that module is referenced.
private theorem c2601_retained_atom_connects (data : MoleculeData) (wf : data.WellFormed)
    (layer : AtomLayer data.layers.bounds) (omitted : data.LayerOAtom layer)
    (atom : data.incidence.Atom) (inLayer : data.layers.atomLayer atom = layer)
    (different : atom ≠ omitted.val.val) (first second : data.ExactLayerLine layer)
    (firstOn : data.incidence.AtomOnLine atom first.val)
    (secondOn : data.incidence.AtomOnLine atom second.val) :
    ((data.exactLayerAuxiliaryClusterMultigraph wf layer).edgeSubgraph
      (Finset.univ.erase omitted)).SameComponent
      (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second) := by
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
      have notOmitted : actual ≠ omitted := by
        intro equal
        exact different (congrArg (fun a : data.LayerOAtom layer => a.val.val) equal)
      let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
      let f := data.exactLayerClusterOfOBottomPort wf layer actual ⟨pair.first, pair.first_mem⟩
      let s := data.exactLayerClusterOfOBottomPort wf layer actual ⟨pair.second, pair.second_mem⟩
      have joined : ((data.exactLayerAuxiliaryClusterMultigraph wf layer).edgeSubgraph
          (Finset.univ.erase omitted)).SameComponent f s := by
        apply Relation.EqvGen.rel _ _
        exact ⟨⟨actual, by simp [notOmitted]⟩,
          data.exactLayerAuxiliaryClusterEndpoints_eq_pair wf layer actual pair⟩
      have firstCases := c2601_lineAtAtom_branch data wf atom first.val firstOn
      have secondCases := c2601_lineAtAtom_branch data wf atom second.val secondOn
      have firstOwner : data.exactLayerClusterOfLine layer first = f ∨
          data.exactLayerClusterOfLine layer first = s := by
        rcases firstCases with same | same
        · exact Or.inl (c2601_clusterOwner_eq data layer _ _ same)
        · exact Or.inr (c2601_clusterOwner_eq data layer _ _ same)
      have secondOwner : data.exactLayerClusterOfLine layer second = f ∨
          data.exactLayerClusterOfLine layer second = s := by
        rcases secondCases with same | same
        · exact Or.inl (c2601_clusterOwner_eq data layer _ _ same)
        · exact Or.inr (c2601_clusterOwner_eq data layer _ _ same)
      rcases firstOwner with hf | hf <;> rcases secondOwner with hs | hs
      · rw [hf, hs]; exact Relation.EqvGen.refl _
      · rw [hf, hs]; exact joined
      · rw [hf, hs]; exact Relation.EqvGen.symm _ _ joined
      · rw [hf, hs]; exact Relation.EqvGen.refl _

/-- Actual target-layer connectivity is precisely original auxiliary-cluster
connectivity with the SAME deleted O-edge erased. Only the actual deletion
and its physical site membership are needed; the original edge carrier is
not simplified and no target correspondence is assumed. -/
theorem exactSameLayerComponent_iff_auxiliary_erase
    {source target : MoleculeData} (deletion : ODeletion source target)
    (layer : AtomLayer source.layers.bounds)
    (siteInLayer : source.layers.atomLayer deletion.site.atom = layer)
    (first second : source.ExactLayerLine layer) :
    let omitted : source.LayerOAtom layer :=
      ⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩
    target.ExactSameLayerComponent (AtomLayer.cast deletion.bounds_eq layer)
        (deletion.exactLayerLineEquiv layer first)
        (deletion.exactLayerLineEquiv layer second) ↔
      ((source.exactLayerAuxiliaryClusterMultigraph deletion.sourceWellFormed layer).edgeSubgraph
        (Finset.univ.erase omitted)).SameComponent
        (source.exactLayerClusterOfLine layer first)
        (source.exactLayerClusterOfLine layer second) := by
  let omitted : source.LayerOAtom layer :=
    ⟨⟨deletion.site.atom, deletion.site.isO⟩, siteInLayer⟩
  let targetLayer := AtomLayer.cast deletion.bounds_eq layer
  let lines := deletion.exactLayerLineEquiv layer
  let G := source.exactLayerAuxiliaryClusterMultigraph deletion.sourceWellFormed layer
  let H := G.edgeSubgraph (Finset.univ.erase omitted)
  change target.ExactSameLayerComponent targetLayer (lines first) (lines second) ↔
    H.SameComponent (source.exactLayerClusterOfLine layer first)
      (source.exactLayerClusterOfLine layer second)
  constructor
  · intro connected
    have forward {a b : target.ExactLayerLine targetLayer}
        (path : target.ExactSameLayerComponent targetLayer a b) :
        H.SameComponent (source.exactLayerClusterOfLine layer (lines.symm a))
          (source.exactLayerClusterOfLine layer (lines.symm b)) := by
      change Relation.EqvGen (target.ExactLayerAdjacent targetLayer) a b at path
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
          exact c2601_retained_atom_connects source deletion.sourceWellFormed layer omitted
            atom.val firstRead.1 atom.property (lines.symm a) (lines.symm b)
            firstRead.2 secondRead.2
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ firstIH secondIH =>
          exact Relation.EqvGen.trans _ _ _ firstIH secondIH
    have result := forward (a := lines first) (b := lines second) connected
    simpa only [Equiv.symm_apply_apply] using result
  · intro connected
    let owner : source.ExactLayerCluster layer → target.ExactLayerComponent targetLayer :=
      fun cluster => target.exactLayerClusterToComponent targetLayer
        (deletion.exactLayerClusterEquiv layer cluster)
    have owner_line (line : source.ExactLayerLine layer) :
        owner (source.exactLayerClusterOfLine layer line) =
          target.exactLayerComponentOfLine targetLayer (lines line) := by
      change target.exactLayerClusterToComponent targetLayer
          (deletion.exactLayerClusterEquiv layer (source.exactLayerClusterOfLine layer line)) = _
      rw [deletion.exactLayerClusterEquiv_clusterOfLine,
        target.exactLayerClusterToComponent_clusterOfLine]
    have adjacent_owner {a b : source.ExactLayerCluster layer}
        (adjacent : H.Adjacent a b) : owner a = owner b := by
      obtain ⟨edge, endpoints⟩ := adjacent
      let atom : source.LayerOAtom layer := edge.val
      have notOmitted : atom ≠ omitted := (Finset.mem_erase.mp edge.property).1
      have different : atom.val.val ≠ deletion.site.atom := by
        intro equal
        apply notOmitted
        apply Subtype.ext
        exact Subtype.ext equal
      let retained : RetainedODeletionAtom deletion.site := ⟨atom.val.val, different⟩
      have connects : G.Connects atom a b := endpoints
      obtain ⟨pair, presentations⟩ :=
        (source.exactLayerAuxiliaryClusterMultigraph_connects_iff
          deletion.sourceWellFormed layer atom a b).mp connects
      let f := source.exactLayerLineOfAtomOnLine deletion.sourceWellFormed layer
        atom.val.val atom.property (source.incidence.lineOfEdge (source.incidence.portEdge pair.first))
        (source.atomOnLine_lineOfEdge_portEdge pair.first_mem)
      let s := source.exactLayerLineOfAtomOnLine deletion.sourceWellFormed layer
        atom.val.val atom.property (source.incidence.lineOfEdge (source.incidence.portEdge pair.second))
        (source.atomOnLine_lineOfEdge_portEdge pair.second_mem)
      have firstRead := (deletion.atomOnExactLayerLine_atomEquiv_iff layer retained f).mpr
        ⟨atom.property, source.atomOnLine_lineOfEdge_portEdge pair.first_mem⟩
      have secondRead := (deletion.atomOnExactLayerLine_atomEquiv_iff layer retained s).mpr
        ⟨atom.property, source.atomOnLine_lineOfEdge_portEdge pair.second_mem⟩
      have targetPath : target.ExactSameLayerComponent targetLayer (lines f) (lines s) :=
        Relation.EqvGen.rel _ _ ⟨deletion.atomEquiv retained, firstRead.1,
          firstRead.2, secondRead.2⟩
      have same : owner (source.exactLayerClusterOfLine layer f) =
          owner (source.exactLayerClusterOfLine layer s) := by
        rw [owner_line, owner_line]
        exact (target.exactLayerComponentOfLine_eq_iff targetLayer (lines f) (lines s)).mpr
          targetPath
      have branches :
          owner (source.exactLayerClusterOfOBottomPort deletion.sourceWellFormed layer atom
            ⟨pair.first, pair.first_mem⟩) =
          owner (source.exactLayerClusterOfOBottomPort deletion.sourceWellFormed layer atom
            ⟨pair.second, pair.second_mem⟩) := same
      rcases presentations with ⟨firstOwner, secondOwner⟩ | ⟨firstOwner, secondOwner⟩
      · rw [firstOwner, secondOwner] at branches
        exact branches
      · rw [firstOwner, secondOwner] at branches
        exact branches.symm
    have owners {a b : source.ExactLayerCluster layer} (path : H.SameComponent a b) :
        owner a = owner b := by
      induction path with
      | rel a b adjacent => exact adjacent_owner adjacent
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ firstIH secondIH => exact firstIH.trans secondIH
    apply (target.exactLayerComponentOfLine_eq_iff targetLayer (lines first) (lines second)).mp
    have equal := owners connected
    rw [owner_line, owner_line] at equal
    exact equal

end

end Boltzmann.Molecule.ODeletion
