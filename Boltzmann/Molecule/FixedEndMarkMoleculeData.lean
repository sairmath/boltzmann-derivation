module

public import Boltzmann.Molecule.FixedEndMarkEndpoints
public import Boltzmann.Molecule.Core

/-!
# The actual molecule after fixing selected free ends

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed page 83:
fix the selected endpoint phases, then integrate the remaining variables
as in the {33A} calculation. The original molecule data are required by
the actual source providers. This construction changes only the supplied
free nonempty-end decorations. It proves, rather than assumes, the new
line paths, layers, initial-link conditions and full well-formedness.

All identity carriers, signed atom kinds, port incidence, layers and line
lifespans remain literal. Empty edges and actual unordered initial-link
pairs are retained. This is not an end-status-preserving incidence
isomorphism, a measure disintegration, or an associated-operator identity.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FixedEndMarkMoleculeData

open Classical

noncomputable section

private theorem marked_bond {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) (edge : M.Edge) :
    (M.withFixedEndMarks marks).edgeForm edge = .bond ↔ M.edgeForm edge = .bond := by
  by_cases member : edge ∈ marks
  · simp only [RawIncidence.withFixedEndMarks, ite_eq_left member, free edge member,
      reduceCtorEq]
  · simp only [RawIncidence.withFixedEndMarks, ite_eq_right member]

private theorem marked_empty {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) (edge : M.Edge) :
    (M.withFixedEndMarks marks).edgeForm edge = .emptyEnd ↔
      M.edgeForm edge = .emptyEnd := by
  by_cases member : edge ∈ marks
  · simp only [RawIncidence.withFixedEndMarks, ite_eq_left member, free edge member,
      reduceCtorEq]
  · simp only [RawIncidence.withFixedEndMarks, ite_eq_right member]

private theorem marked_parentVia {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (edge : M.Edge) (parent child : M.Atom) :
    (M.withFixedEndMarks marks).ParentVia edge parent child ↔
      M.ParentVia edge parent child := by
  change ((M.withFixedEndMarks marks).edgeForm edge = .bond ∧
    M.EdgeAtAtomOnSide parent .bottom edge ∧ M.EdgeAtAtomOnSide child .top edge) ↔ _
  exact and_congr (marked_bond marks free edge) Iff.rfl

private theorem marked_parent {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) :
    (M.withFixedEndMarks marks).Parent = M.Parent := by
  funext parent child
  apply propext
  constructor <;> rintro ⟨edge, hedge⟩
  · exact ⟨edge, (marked_parentVia marks free edge parent child).mp hedge⟩
  · exact ⟨edge, (marked_parentVia marks free edge parent child).mpr hedge⟩

private theorem marked_traversal {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    {incoming top : M.Edge} {atom : M.Atom} (walk : M.LineTraversal incoming atom top) :
    ∃ transported : (M.withFixedEndMarks marks).LineTraversal incoming atom top,
      transported.edges = walk.edges ∧ transported.atoms = walk.atoms := by
  induction walk with
  | finish serial => exact ⟨.finish serial, rfl, rfl⟩
  | @step incoming bond top child parent serial hparent rest ih =>
      rcases ih with ⟨transported, hedges, hatoms⟩
      refine ⟨.step serial ((marked_parentVia marks free bond parent child).mpr hparent)
        transported, ?_, ?_⟩
      · exact congrArg (List.cons incoming) hedges
      · exact congrArg (List.cons child) hatoms

private theorem marked_sideEdges {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free) (side : Side) :
    (M.withFixedEndMarks marks).endEdgesOnSide side = M.endEdgesOnSide side := by
  apply Finset.ext
  intro edge
  exact M.withFixedEndMarks_isEndOnSide_iff marks free side edge

private theorem marked_lineEnds {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (ends : M.LineEndWellFormed) : (M.withFixedEndMarks marks).LineEndWellFormed where
  bottomEnd_card line := by
    change (((M.withFixedEndMarks marks).endEdgesOnSide .bottom).filter
      (fun edge ↦ M.lineOfEdge edge = line)).card = 1
    rw [marked_sideEdges marks free]
    exact ends.bottomEnd_card line
  topEnd_card line := by
    change (((M.withFixedEndMarks marks).endEdgesOnSide .top).filter
      (fun edge ↦ M.lineOfEdge edge = line)).card = 1
    rw [marked_sideEdges marks free]
    exact ends.topEnd_card line

private theorem marked_endReaders {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (ends : M.LineEndWellFormed) (line : M.Line) :
    ((marked_lineEnds marks free ends).bottomEndOf line).1 = (ends.bottomEndOf line).1 ∧
      ((marked_lineEnds marks free ends).topEndOf line).1 = (ends.topEndOf line).1 := by
  constructor
  · apply (ends.existsUnique_bottomEnd line).unique
    · exact ⟨(M.withFixedEndMarks_isEndOnSide_iff marks free .bottom _).mp
        ((marked_lineEnds marks free ends).bottomEndOf line).2,
        (marked_lineEnds marks free ends).lineOfEdge_bottomEndOf line⟩
    · exact ⟨(ends.bottomEndOf line).2, ends.lineOfEdge_bottomEndOf line⟩
  · apply (ends.existsUnique_topEnd line).unique
    · exact ⟨(M.withFixedEndMarks_isEndOnSide_iff marks free .top _).mp
        ((marked_lineEnds marks free ends).topEndOf line).2,
        (marked_lineEnds marks free ends).lineOfEdge_topEndOf line⟩
    · exact ⟨(ends.topEndOf line).2, ends.lineOfEdge_topEndOf line⟩

/-- The same nodup oriented line paths, including every empty line,
certify the marked raw incidence. -/
theorem markedLinePath {M : RawIncidence} (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (h : M.LinePathWellFormed) : (M.withFixedEndMarks marks).LinePathWellFormed := by
  let ends := marked_lineEnds marks free h.lineEnds
  refine
    { bondOrientation :=
        { bottomPort_card := fun edge hedge ↦
            h.bondOrientation.bottomPort_card edge ((marked_bond marks free edge).mp hedge)
          topPort_card := fun edge hedge ↦
            h.bondOrientation.topPort_card edge ((marked_bond marks free edge).mp hedge) }
      nonemptyEndArity := ?_
      emptyEndArity := fun edge hedge ↦ h.emptyEndArity edge ((marked_empty marks free edge).mp hedge)
      lineEnds := ends
      formsPath := ?_ }
  · intro edge status hedge
    by_cases member : edge ∈ marks
    · exact h.nonemptyEndArity edge .free (free edge member)
    · apply h.nonemptyEndArity edge status
      change (if edge ∈ marks then EdgeForm.nonemptyEnd .fixed else M.edgeForm edge) =
        .nonemptyEnd status at hedge
      rw [ite_eq_right member] at hedge
      exact hedge
  · intro line
    have hpath := h.formsPath line
    have hreaders := marked_endReaders marks free h.lineEnds line
    unfold RawIncidence.FormsOrientedLinePath at hpath ⊢
    rw [hreaders.1, hreaders.2]
    rcases hpath with hempty | ⟨hbottom, htop, start, walk, hedges, hatoms, hfiber⟩
    · exact Or.inl ⟨(marked_empty marks free _).mpr hempty.1, hempty.2⟩
    · rcases marked_traversal marks free walk with ⟨transported, hedgeList, hatomList⟩
      refine Or.inr ⟨fun hempty ↦ hbottom ((marked_empty marks free _).mp hempty),
        fun hempty ↦ htop ((marked_empty marks free _).mp hempty),
        start, transported, ?_, ?_, ?_⟩
      · rwa [hedgeList]
      · rwa [hatomList]
      · rw [hedgeList]
        exact hfiber

/-- Retain all physical layer assignments and both lifespan endpoints. -/
def markedLayers {M : RawIncidence} (layers : LayerData M) (marks : Finset M.Edge) :
    LayerData (M.withFixedEndMarks marks) where
  bounds := layers.bounds
  atomLayer := layers.atomLayer
  startLayer := layers.startLayer
  finishLayer := layers.finishLayer

private theorem marked_layers_wellFormed {M : RawIncidence} (layers : LayerData M)
    (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (h : layers.WellFormed) : (markedLayers layers marks).WellFormed := by
  constructor
  · intro parent child hparent
    apply h.parentLayersMonotone
    change (M.withFixedEndMarks marks).Parent parent child at hparent
    rw [marked_parent marks free] at hparent
    exact hparent
  · intro atom line hatom
    exact h.atomsWithinLifespans hatom

private theorem marked_links_wellFormed {M : RawIncidence}
    (links : InitialLinkData M) (layers : LayerData M) (marks : Finset M.Edge)
    (free : ∀ edge ∈ marks, M.edgeForm edge = .nonemptyEnd .free)
    (h : links.WellFormed layers) :
    (links.withFixedEndMarks marks free).WellFormed (markedLayers layers marks) := by
  refine
    { linkEnds_injective := ?_
      ellLo_eq_one := h.ellLo_eq_one
      endpoints_start_at_one := ?_ }
  · intro first second heq
    apply h.linkEnds_injective
    exact (Sym2.map.injective (M.withFixedEndMarksBottomEndEquiv marks free).injective) heq
  · intro link endEdge hend
    rcases (M.withFixedEndMarksBottomEndEquiv marks free).surjective endEdge with
      ⟨originalEnd, rfl⟩
    apply h.endpoints_start_at_one link originalEnd
    change M.withFixedEndMarksBottomEndEquiv marks free originalEnd ∈
      Sym2.map (M.withFixedEndMarksBottomEndEquiv marks free) (links.linkEnds link) at hend
    rw [Sym2.mem_map] at hend
    obtain ⟨other, member, heq⟩ := hend
    exact (M.withFixedEndMarksBottomEndEquiv marks free).injective heq ▸ member

/-- The actual marked molecule, not a certificate assumed from the caller. -/
def markedData (data : MoleculeData) (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free) :
    MoleculeData where
  incidence := data.incidence.withFixedEndMarks marks
  layers := markedLayers data.layers marks
  links := data.links.withFixedEndMarks marks free

/-- All original well-formedness fields are proved after fixing the selected
free ends. No fullness, absence of empty lines or link restriction is added. -/
theorem markedData_wellFormed (data : MoleculeData) (marks : Finset data.incidence.Edge)
    (free : ∀ edge ∈ marks, data.incidence.edgeForm edge = .nonemptyEnd .free)
    (h : data.WellFormed) : (markedData data marks free).WellFormed := by
  refine
    { linePathWellFormed := markedLinePath marks free h.linePathWellFormed
      atomsHaveTwoTopPorts := h.atomsHaveTwoTopPorts
      atomsHaveTwoBottomPorts := h.atomsHaveTwoBottomPorts
      parentAcyclic := ?_
      layerWellFormed := marked_layers_wellFormed data.layers marks free h.layerWellFormed
      initialLinkWellFormed := marked_links_wellFormed data.links data.layers marks free
        h.initialLinkWellFormed }
  change ∀ atom : data.incidence.Atom,
    ¬ Relation.TransGen (data.incidence.withFixedEndMarks marks).Parent atom atom
  rw [marked_parent marks free]
  exact h.parentAcyclic

end

end Boltzmann.Molecule.FixedEndMarkMoleculeData
