module

public import Boltzmann.Molecule.Definition83GeneralCutInheritedEnds
public import Boltzmann.Molecule.Cutting.ToyCutLayerData

/-!
# Actual endpoint layers of the general cut

Locked source: Definition 3.1(2),(5c), printed pages 25--26, and Definition
8.3 with Figure 13, printed pages 68--70. Atom layers and bounds are retained.
The paper does not uniquely prescribe numerical layers at newly created ends;
we use the valid endpoint convention of the incident atom's physical layer.
Every inherited end keeps its literal original endpoint value, including
empty ends and original root sentinels. A new top end is always physical.

The inherited/new test is membership in the actual proved endpoint embedding,
not an invented source-edge inverse on newly created target edges. Every
target empty edge is proved inherited before a new end's port is chosen.
Layer well-formedness follows from original layers and actual new-parent to
original nonempty-ancestor reflection. No output layer certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutLayers

open GeneralCutRaw GeneralCutArity GeneralCutParent GeneralCutLinePath GeneralCutInheritedEnds

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- The general cut creates no new empty edge. Each target empty edge is
the same explicitly retained original empty edge. -/
theorem generalCut_emptyEnd_inherited
    (edge : (generalCutIncidence hpath hacyclic selection).Edge)
    (empty : (generalCutIncidence hpath hacyclic selection).edgeForm edge = .emptyEnd) :
    ∃ (original : M.Edge) (originalEmpty : M.edgeForm original = .emptyEnd),
      generalCutRetainedEnd hpath hacyclic selection
        ⟨original, (M.mem_endEdges original).mpr (Or.inr (Or.inr originalEmpty))⟩ = edge := by
  obtain ⟨untouched | ⟨edgeClass, localEdge⟩, rfl⟩ :=
    (generalCutEdgeNaming hpath hacyclic selection).surjective edge
  · have originalEmpty : M.edgeForm untouched.val = .emptyEnd :=
      (generalCutRaw_untouched_edgeForm hpath hacyclic selection untouched).symm.trans empty
    exact ⟨untouched.val, originalEmpty, rfl⟩
  · exact False.elim
      (generalCutRaw_affected_not_empty hpath hacyclic selection edgeClass localEdge empty)

private theorem new_bottom_has_port
    (edge : (generalCutIncidence hpath hacyclic selection).BottomEnd)
    (newEnd : ¬ ∃ original : M.BottomEnd,
      generalCutBottomEndEmbedding hpath hacyclic selection original = edge) :
    ∃ port : M.Port,
      (generalCutIncidence hpath hacyclic selection).portEdge port = edge.val ∧
        M.portSide port = .bottom := by
  rcases ((generalCutIncidence hpath hacyclic selection).isBottomEnd_iff edge.val).mp
      edge.property with ⟨_, empty | ⟨port, member, side⟩⟩
  · obtain ⟨original, originalEmpty, retained⟩ :=
      generalCut_emptyEnd_inherited hpath hacyclic selection edge.val empty
    apply False.elim
    apply newEnd
    refine ⟨⟨original, M.isBottomEnd_of_emptyEnd originalEmpty⟩, ?_⟩
    apply Subtype.ext
    exact retained
  · exact ⟨port, ((generalCutIncidence hpath hacyclic selection).mem_portsOfEdge _ port).mp
      member, side⟩

private theorem new_top_has_port
    (edge : (generalCutIncidence hpath hacyclic selection).TopEnd)
    (newEnd : ¬ ∃ original : M.TopEnd,
      generalCutTopEndEmbedding hpath hacyclic selection original = edge) :
    ∃ port : M.Port,
      (generalCutIncidence hpath hacyclic selection).portEdge port = edge.val ∧
        M.portSide port = .top := by
  rcases ((generalCutIncidence hpath hacyclic selection).isTopEnd_iff edge.val).mp
      edge.property with ⟨_, empty | ⟨port, member, side⟩⟩
  · obtain ⟨original, originalEmpty, retained⟩ :=
      generalCut_emptyEnd_inherited hpath hacyclic selection edge.val empty
    apply False.elim
    apply newEnd
    refine ⟨⟨original, M.isTopEnd_of_emptyEnd originalEmpty⟩, ?_⟩
    apply Subtype.ext
    exact retained
  · exact ⟨port, ((generalCutIncidence hpath hacyclic selection).mem_portsOfEdge _ port).mp
      member, side⟩

private theorem actual_end_port_atom_eq
    (edge : (generalCutIncidence hpath hacyclic selection).Edge)
    (isEnd : edge ∈ (generalCutIncidence hpath hacyclic selection).endEdges)
    (atom : M.Atom) (side : Side)
    (incident : (generalCutIncidence hpath hacyclic selection).EdgeAtAtomOnSide atom side edge)
    (port : M.Port)
    (portEdge : (generalCutIncidence hpath hacyclic selection).portEdge port = edge) :
    M.portAtom port = atom := by
  let N := generalCutIncidence hpath hacyclic selection
  obtain ⟨other, atomEq, _, edgeEq⟩ := (N.edgeAtAtomOnSide_iff atom side edge).mp incident
  have same : port = other := Finset.card_le_one.mp
    (N.card_portsOfEdge_le_one_of_mem_endEdges
      (generalCutIncidence_linePathWellFormed hpath hacyclic selection) isEnd)
    port ((N.mem_portsOfEdge edge port).mpr portEdge)
    other ((N.mem_portsOfEdge edge other).mpr edgeEq)
  exact (congrArg M.portAtom same).trans atomEq

variable (sourceLayers : LayerData M)

/-- Keep an inherited original start; otherwise take the actual unique
incident atom layer. No original empty end enters the new-end branch. -/
def generalCutBottomLayer
    (edge : (generalCutIncidence hpath hacyclic selection).BottomEnd) :
    AtomLayer sourceLayers.bounds :=
  if inherited : ∃ original : M.BottomEnd,
      generalCutBottomEndEmbedding hpath hacyclic selection original = edge then
    sourceLayers.startLayerOfBottomEnd inherited.choose
  else sourceLayers.atomLayer (M.portAtom
    (new_bottom_has_port hpath hacyclic selection edge inherited).choose)

/-- Keep an inherited finish, including its root sentinel; a genuinely new
top end gets the physical layer of its unique actual incident atom. -/
def generalCutTopLayer
    (edge : (generalCutIncidence hpath hacyclic selection).TopEnd) :
    FinishLayer sourceLayers.bounds :=
  if inherited : ∃ original : M.TopEnd,
      generalCutTopEndEmbedding hpath hacyclic selection original = edge then
    sourceLayers.finishLayerOfTopEnd inherited.choose
  else .physical (sourceLayers.atomLayer (M.portAtom
    (new_top_has_port hpath hacyclic selection edge inherited).choose))

/-- The inherited branch recovers exactly the original bottom-end layer. -/
theorem generalCutBottomLayer_retained (original : M.BottomEnd) :
    generalCutBottomLayer hpath hacyclic selection sourceLayers
      (generalCutBottomEndEmbedding hpath hacyclic selection original) =
        sourceLayers.startLayerOfBottomEnd original := by
  have inherited : ∃ old : M.BottomEnd,
      generalCutBottomEndEmbedding hpath hacyclic selection old =
        generalCutBottomEndEmbedding hpath hacyclic selection original := ⟨original, rfl⟩
  rw [generalCutBottomLayer, dite_eq_left inherited]
  exact congrArg sourceLayers.startLayerOfBottomEnd
    ((generalCutBottomEndEmbedding hpath hacyclic selection).injective inherited.choose_spec)

/-- Inherited root/nonroot status is kept through exact finish equality. -/
theorem generalCutTopLayer_retained (original : M.TopEnd) :
    generalCutTopLayer hpath hacyclic selection sourceLayers
      (generalCutTopEndEmbedding hpath hacyclic selection original) =
        sourceLayers.finishLayerOfTopEnd original := by
  have inherited : ∃ old : M.TopEnd,
      generalCutTopEndEmbedding hpath hacyclic selection old =
        generalCutTopEndEmbedding hpath hacyclic selection original := ⟨original, rfl⟩
  rw [generalCutTopLayer, dite_eq_left inherited]
  exact congrArg sourceLayers.finishLayerOfTopEnd
    ((generalCutTopEndEmbedding hpath hacyclic selection).injective inherited.choose_spec)

/-- Any genuine incidence of a new bottom end reads its assigned physical layer. -/
theorem generalCutBottomLayer_new
    (edge : (generalCutIncidence hpath hacyclic selection).BottomEnd)
    (newEnd : ¬ ∃ original : M.BottomEnd,
      generalCutBottomEndEmbedding hpath hacyclic selection original = edge)
    (atom : M.Atom)
    (incident : (generalCutIncidence hpath hacyclic selection).EdgeAtAtomOnSide atom .bottom edge.val) :
    generalCutBottomLayer hpath hacyclic selection sourceLayers edge = sourceLayers.atomLayer atom := by
  rw [generalCutBottomLayer, dite_eq_right newEnd]
  apply congrArg sourceLayers.atomLayer
  exact actual_end_port_atom_eq hpath hacyclic selection edge.val
    (((generalCutIncidence hpath hacyclic selection).isBottomEnd_iff edge.val).mp edge.property).1
    atom .bottom incident _ (new_bottom_has_port hpath hacyclic selection edge newEnd).choose_spec.1

/-- A new top end has the physical layer of every actual incident atom;
the unique-port proof prevents a choice-dependent endpoint value. -/
theorem generalCutTopLayer_new
    (edge : (generalCutIncidence hpath hacyclic selection).TopEnd)
    (newEnd : ¬ ∃ original : M.TopEnd,
      generalCutTopEndEmbedding hpath hacyclic selection original = edge)
    (atom : M.Atom)
    (incident : (generalCutIncidence hpath hacyclic selection).EdgeAtAtomOnSide atom .top edge.val) :
    generalCutTopLayer hpath hacyclic selection sourceLayers edge =
      .physical (sourceLayers.atomLayer atom) := by
  rw [generalCutTopLayer, dite_eq_right newEnd]
  apply congrArg FinishLayer.physical
  apply congrArg sourceLayers.atomLayer
  exact actual_end_port_atom_eq hpath hacyclic selection edge.val
    (((generalCutIncidence hpath hacyclic selection).isTopEnd_iff edge.val).mp edge.property).1
    atom .top incident _ (new_top_has_port hpath hacyclic selection edge newEnd).choose_spec.1

/-- Actual layer data on the newly constructed serial-component particle lines. -/
def generalCutLayers : LayerData (generalCutIncidence hpath hacyclic selection) :=
  (generalCutIncidence hpath hacyclic selection).toyCutEndpointLayers
    (generalCutIncidence_linePathWellFormed hpath hacyclic selection).lineEnds
    sourceLayers.bounds sourceLayers.atomLayer
    (generalCutBottomLayer hpath hacyclic selection sourceLayers)
    (generalCutTopLayer hpath hacyclic selection sourceLayers)

theorem generalCutLayers_bounds :
    (generalCutLayers hpath hacyclic selection sourceLayers).bounds = sourceLayers.bounds := rfl

/-- Every original atom keeps its exact original physical layer. -/
theorem generalCutLayers_atomLayer (atom : M.Atom) :
    (generalCutLayers hpath hacyclic selection sourceLayers).atomLayer atom =
      sourceLayers.atomLayer atom := rfl

/-- The actual cut layer certificate follows from the original certificate;
new bonds use genuine original ancestor paths, not false one-step reflection. -/
theorem generalCutLayers_wellFormed (sourceWellFormed : sourceLayers.WellFormed) :
    (generalCutLayers hpath hacyclic selection sourceLayers).WellFormed := by
  apply RawIncidence.toyCutEndpointLayers_wellFormed _
    (generalCutIncidence_linePathWellFormed hpath hacyclic selection)
    sourceLayers.bounds sourceLayers.atomLayer
    (generalCutBottomLayer hpath hacyclic selection sourceLayers)
    (generalCutTopLayer hpath hacyclic selection sourceLayers)
  · intro parent child related
    exact sourceWellFormed.atomLayer_le_of_precedes
      (generalCutRaw_parent_original_transGen hpath hacyclic selection parent child related)
  · intro edge atom incident
    by_cases inherited : ∃ original : M.BottomEnd,
        generalCutBottomEndEmbedding hpath hacyclic selection original = edge
    · obtain ⟨original, rfl⟩ := inherited
      rw [generalCutBottomLayer_retained]
      have originalIncident := (generalCutBottomEndEmbedding_incidence_iff
        hpath hacyclic selection original atom .bottom).mp incident
      obtain ⟨port, atomEq, _, edgeEq⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp originalIncident
      exact (sourceWellFormed.atomsWithinLifespans
        ⟨port, atomEq, congrArg M.lineOfEdge edgeEq⟩).1
    · rw [generalCutBottomLayer_new hpath hacyclic selection sourceLayers edge inherited atom incident]
  · intro edge atom incident
    by_cases inherited : ∃ original : M.TopEnd,
        generalCutTopEndEmbedding hpath hacyclic selection original = edge
    · obtain ⟨original, rfl⟩ := inherited
      rw [generalCutTopLayer_retained]
      have originalIncident := (generalCutTopEndEmbedding_incidence_iff
        hpath hacyclic selection original atom .top).mp incident
      obtain ⟨port, atomEq, _, edgeEq⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp originalIncident
      exact (sourceWellFormed.atomsWithinLifespans
        ⟨port, atomEq, congrArg M.lineOfEdge edgeEq⟩).2
    · rw [generalCutTopLayer_new hpath hacyclic selection sourceLayers edge inherited atom incident]
      exact le_rfl

/-- Start values at inherited bottom ends, including empty ends, are exact. -/
theorem generalCutLayers_start_retained (original : M.BottomEnd) :
    (generalCutLayers hpath hacyclic selection sourceLayers).startLayerOfBottomEnd
      (generalCutBottomEndEmbedding hpath hacyclic selection original) =
        sourceLayers.startLayerOfBottomEnd original := by
  unfold generalCutLayers
  rw [RawIncidence.toyCutEndpointLayers_startLayerOfBottomEnd]
  exact generalCutBottomLayer_retained hpath hacyclic selection sourceLayers original

/-- Inherited finish values are exact, including every original root sentinel. -/
theorem generalCutLayers_finish_retained (original : M.TopEnd) :
    (generalCutLayers hpath hacyclic selection sourceLayers).finishLayerOfTopEnd
      (generalCutTopEndEmbedding hpath hacyclic selection original) =
        sourceLayers.finishLayerOfTopEnd original := by
  unfold generalCutLayers
  rw [RawIncidence.toyCutEndpointLayers_finishLayerOfTopEnd]
  exact generalCutTopLayer_retained hpath hacyclic selection sourceLayers original

/-- A new bottom end's assigned start is its literal incident atom layer. -/
theorem generalCutLayers_start_new
    (edge : (generalCutIncidence hpath hacyclic selection).BottomEnd)
    (newEnd : ¬ ∃ original : M.BottomEnd,
      generalCutBottomEndEmbedding hpath hacyclic selection original = edge)
    (atom : M.Atom)
    (incident : (generalCutIncidence hpath hacyclic selection).EdgeAtAtomOnSide atom .bottom edge.val) :
    (generalCutLayers hpath hacyclic selection sourceLayers).startLayerOfBottomEnd edge =
      sourceLayers.atomLayer atom := by
  unfold generalCutLayers
  rw [RawIncidence.toyCutEndpointLayers_startLayerOfBottomEnd]
  exact generalCutBottomLayer_new hpath hacyclic selection sourceLayers edge newEnd atom incident

/-- A new top finish is physical, never an additional root sentinel. -/
theorem generalCutLayers_finish_new
    (edge : (generalCutIncidence hpath hacyclic selection).TopEnd)
    (newEnd : ¬ ∃ original : M.TopEnd,
      generalCutTopEndEmbedding hpath hacyclic selection original = edge)
    (atom : M.Atom)
    (incident : (generalCutIncidence hpath hacyclic selection).EdgeAtAtomOnSide atom .top edge.val) :
    (generalCutLayers hpath hacyclic selection sourceLayers).finishLayerOfTopEnd edge =
      .physical (sourceLayers.atomLayer atom) := by
  unfold generalCutLayers
  rw [RawIncidence.toyCutEndpointLayers_finishLayerOfTopEnd]
  exact generalCutTopLayer_new hpath hacyclic selection sourceLayers edge newEnd atom incident

theorem generalCutLayers_new_finish_ne_rootSentinel
    (edge : (generalCutIncidence hpath hacyclic selection).TopEnd)
    (newEnd : ¬ ∃ original : M.TopEnd,
      generalCutTopEndEmbedding hpath hacyclic selection original = edge) :
    (generalCutLayers hpath hacyclic selection sourceLayers).finishLayerOfTopEnd edge ≠
      .rootSentinel := by
  unfold generalCutLayers
  rw [RawIncidence.toyCutEndpointLayers_finishLayerOfTopEnd, generalCutTopLayer, dite_eq_right newEnd]
  intro impossible
  cases impossible

end

end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutLayers
