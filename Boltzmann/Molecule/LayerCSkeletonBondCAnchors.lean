module

public import Boltzmann.Molecule.Definition320
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Canonical layer C-skeleton bonds from their C-atom anchors

Source: the ordered ov-segments and C-skeleton of Definitions 3.5--3.8,
printed pages 26--28, and the induced-layer construction of Definition 3.18,
printed pages 30--31, of the locked arXiv:2408.07818v3 paper.

Actual top/bottom incidences at C-atoms, together with layer-restricted
O-serial reachability, determine a literal layer skeleton bond. The existing
ordered maximal segment is retained: C-blocking proves that its canonical
first and last edges are exactly the supplied edges. The two endpoint
slots are counted separately; their atom identities need not be distinct.
Layer reachability is used to infer ambient reachability only in that
direction, never conversely. No new orientation certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace MoleculeData

noncomputable section

theorem sameMaximalOvSegment_of_sameLayerOvSegment
    (data : MoleculeData) (layer : AtomLayer data.layers.bounds)
    {first last : data.incidence.Edge}
    (hsame : data.SameLayerOvSegment layer first last) :
    data.incidence.SameMaximalOvSegment first last := by
  induction hsame with
  | rel first last adjacent =>
      rcases adjacent with ⟨atom, _layerEqual, atomKind, serial | serial⟩
      · exact data.incidence.sameMaximalOvSegment_of_oSerialNext
          ⟨atom, atomKind, serial⟩
      · exact data.incidence.sameMaximalOvSegment_symm
          (data.incidence.sameMaximalOvSegment_of_oSerialNext
            ⟨atom, atomKind, serial⟩)
  | refl edge => exact data.incidence.sameMaximalOvSegment_refl edge
  | symm first last _ ih => exact data.incidence.sameMaximalOvSegment_symm ih
  | trans first middle last _ _ ihFirst ihSecond =>
      exact data.incidence.sameMaximalOvSegment_trans ihFirst ihSecond

theorem cAnchor_firstEdge
    (data : MoleculeData) (h : data.WellFormed)
    (lower : data.incidence.CAtom) (first : data.incidence.Edge)
    (hfirst : data.incidence.EdgeAtAtomOnSide lower.1 .top first) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf first)).firstEdge = first := by
  obtain ⟨previous, serial⟩ := h.linePathWellFormed.exists_serialAt_of_top_incidence hfirst
  have hmem : first ∈ (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf first)).edges := by
    rw [← List.mem_toFinset, data.incidence.orientedCSkeletonEdge_toFinset]
    exact data.incidence.mem_maximalOvSegmentOf first
  exact (data.incidence.eq_firstEdge_of_cAtom_below h.linePathWellFormed
    lower.2 serial hmem).symm

theorem cAnchor_lastEdge
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (upper : data.incidence.CAtom) (first last : data.incidence.Edge)
    (hlast : data.incidence.EdgeAtAtomOnSide upper.1 .bottom last)
    (hsame : data.SameLayerOvSegment layer first last) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf first)).lastEdge = last := by
  obtain ⟨port, portAtom, portSide, portEdge⟩ :=
    (data.incidence.edgeAtAtomOnSide_iff upper.1 .bottom last).mp hlast
  obtain ⟨next, serial⟩ := h.linePathWellFormed.exists_serialAt_portEdge
    ((data.incidence.mem_bottomPortsAt upper.1 port).mpr ⟨portAtom, portSide⟩)
  rw [portEdge] at serial
  have hmem : last ∈ (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (data.incidence.maximalOvSegmentOf first)).edges := by
    rw [← List.mem_toFinset, data.incidence.orientedCSkeletonEdge_toFinset]
    change last ∈ data.incidence.maximalOvSegmentEdges first
    rw [data.incidence.mem_maximalOvSegmentEdges]
    exact sameMaximalOvSegment_of_sameLayerOvSegment data layer hsame
  exact (data.incidence.eq_lastEdge_of_cAtom_above h.linePathWellFormed
    upper.2 serial hmem).symm

def layerCSkeletonBondOfCAnchors
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lower upper : data.LayerCAtom layer) (first last : data.incidence.Edge)
    (hfirst : data.incidence.EdgeAtAtomOnSide lower.1.1 .top first)
    (hlast : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom last)
    (hsame : data.SameLayerOvSegment layer first last) :
    data.LayerCSkeletonBond h layer := by
  classical
  have firstName := cAnchor_firstEdge data h lower.1 first hfirst
  have lastName := cAnchor_lastEdge data h layer upper.1 first last hlast hsame
  have firstCard : (data.incidence.cAtomsAtEdgeSide first .top).card = 1 := by
    apply le_antisymm (data.incidence.card_cAtomsAtEdgeSide_le_one h.linePathWellFormed _ _)
    exact Finset.card_pos.mpr ⟨lower.1,
      (data.incidence.mem_cAtomsAtEdgeSide first .top lower.1).mpr hfirst⟩
  have lastCard : (data.incidence.cAtomsAtEdgeSide last .bottom).card = 1 := by
    apply le_antisymm (data.incidence.card_cAtomsAtEdgeSide_le_one h.linePathWellFormed _ _)
    exact Finset.card_pos.mpr ⟨upper.1,
      (data.incidence.mem_cAtomsAtEdgeSide last .bottom upper.1).mpr hlast⟩
  refine ⟨⟨data.incidence.maximalOvSegmentOf first, ?_⟩, ?_⟩
  · apply (data.incidence.cSkeletonEdgeForm_eq_bond_iff h.linePathWellFormed _).mpr
    change (data.incidence.cAtomsAtEdgeSide
        (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
          (data.incidence.maximalOvSegmentOf first)).firstEdge .top).card +
      (data.incidence.cAtomsAtEdgeSide
        (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
          (data.incidence.maximalOvSegmentOf first)).lastEdge .bottom).card = 2
    rw [firstName, lastName, firstCard, lastCard]
  · change data.IsLayerCSkeletonEdge h layer (data.incidence.maximalOvSegmentOf first)
    constructor
    · intro atom hatom
      rw [data.incidence.mem_cSkeletonEndpoints, firstName, lastName] at hatom
      rcases hatom with hatom | hatom
      · have atomEqual : atom = lower.1 := Subtype.ext
          (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hatom hfirst)
        rw [atomEqual]
        exact lower.2
      · have atomEqual : atom = upper.1 := Subtype.ext
          (h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hatom hlast)
        rw [atomEqual]
        exact upper.2
    · rwa [firstName, lastName]

@[simp] theorem layerCSkeletonBondOfCAnchors_segment
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lower upper : data.LayerCAtom layer) (first last : data.incidence.Edge)
    (hfirst : data.incidence.EdgeAtAtomOnSide lower.1.1 .top first)
    (hlast : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom last)
    (hsame : data.SameLayerOvSegment layer first last) :
    (layerCSkeletonBondOfCAnchors data h layer lower upper first last
      hfirst hlast hsame).1.1 = data.incidence.maximalOvSegmentOf first := rfl

@[simp] theorem layerCSkeletonBondOfCAnchors_firstEdge
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lower upper : data.LayerCAtom layer) (first last : data.incidence.Edge)
    (hfirst : data.incidence.EdgeAtAtomOnSide lower.1.1 .top first)
    (hlast : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom last)
    (hsame : data.SameLayerOvSegment layer first last) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (layerCSkeletonBondOfCAnchors data h layer lower upper first last
        hfirst hlast hsame).1.1).firstEdge = first :=
  cAnchor_firstEdge data h lower.1 first hfirst

@[simp] theorem layerCSkeletonBondOfCAnchors_lastEdge
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lower upper : data.LayerCAtom layer) (first last : data.incidence.Edge)
    (hfirst : data.incidence.EdgeAtAtomOnSide lower.1.1 .top first)
    (hlast : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom last)
    (hsame : data.SameLayerOvSegment layer first last) :
    (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      (layerCSkeletonBondOfCAnchors data h layer lower upper first last
        hfirst hlast hsame).1.1).lastEdge = last :=
  cAnchor_lastEdge data h layer upper.1 first last hlast hsame

@[simp] theorem layerCSkeletonBondOfCAnchors_lowerEndpoint
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lower upper : data.LayerCAtom layer) (first last : data.incidence.Edge)
    (hfirst : data.incidence.EdgeAtAtomOnSide lower.1.1 .top first)
    (hlast : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom last)
    (hsame : data.SameLayerOvSegment layer first last) :
    data.layerCSkeletonBondLowerEndpoint h layer
      (layerCSkeletonBondOfCAnchors data h layer lower upper first last
        hfirst hlast hsame) = lower := by
  apply Subtype.ext
  apply Subtype.ext
  have hmem := data.layerCSkeletonBondLowerCAtom_mem h layer
    (layerCSkeletonBondOfCAnchors data h layer lower upper first last
      hfirst hlast hsame)
  simp only [layerCSkeletonBondOfCAnchors_firstEdge,
    data.incidence.mem_cAtomsAtEdgeSide] at hmem
  exact h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hmem hfirst

@[simp] theorem layerCSkeletonBondOfCAnchors_upperEndpoint
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (lower upper : data.LayerCAtom layer) (first last : data.incidence.Edge)
    (hfirst : data.incidence.EdgeAtAtomOnSide lower.1.1 .top first)
    (hlast : data.incidence.EdgeAtAtomOnSide upper.1.1 .bottom last)
    (hsame : data.SameLayerOvSegment layer first last) :
    data.layerCSkeletonBondUpperEndpoint h layer
      (layerCSkeletonBondOfCAnchors data h layer lower upper first last
        hfirst hlast hsame) = upper := by
  apply Subtype.ext
  apply Subtype.ext
  have hmem := data.layerCSkeletonBondUpperCAtom_mem h layer
    (layerCSkeletonBondOfCAnchors data h layer lower upper first last
      hfirst hlast hsame)
  simp only [layerCSkeletonBondOfCAnchors_lastEdge,
    data.incidence.mem_cAtomsAtEdgeSide] at hmem
  exact h.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide hmem hlast

theorem layerCSkeletonBond_eq_of_firstEdge_eq
    (data : MoleculeData) (h : data.WellFormed)
    (layer : AtomLayer data.layers.bounds)
    (first second : data.LayerCSkeletonBond h layer)
    (hfirst : (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
        first.1.1).firstEdge =
      (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
        second.1.1).firstEdge) : first = second := by
  have firstMem : (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      first.1.1).firstEdge ∈ first.1.1.1 := by
    rw [← data.incidence.orientedCSkeletonEdge_toFinset h.linePathWellFormed first.1.1,
      List.mem_toFinset]
    exact (data.incidence.orientedCSkeletonEdge h.linePathWellFormed first.1.1).firstEdge_mem
  have secondMem : (data.incidence.orientedCSkeletonEdge h.linePathWellFormed
      first.1.1).firstEdge ∈ second.1.1.1 := by
    rw [hfirst, ← data.incidence.orientedCSkeletonEdge_toFinset h.linePathWellFormed second.1.1,
      List.mem_toFinset]
    exact (data.incidence.orientedCSkeletonEdge h.linePathWellFormed second.1.1).firstEdge_mem
  apply Subtype.ext
  apply Subtype.ext
  exact (data.incidence.existsUnique_maximalOvSegment _).unique firstMem secondMem

end

end MoleculeData

end Boltzmann.Molecule
