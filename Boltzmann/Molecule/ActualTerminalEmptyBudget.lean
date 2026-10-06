module

public import Boltzmann.Molecule.Definition818ActualTerminalStarNonempty
public import Boltzmann.Molecule.ActualEmptyComponentGeometry

/-!
# Original empty inputs are counted by unselected actual terminals

Locked arXiv:2408.07818v3, printed94--95, Proposition9.9, with the
empty-end convention of Definition3.6. Every original empty edge is an
original star edge. The proved actual cut-tree star equivalence sends it
to a literal terminal edge, and the empty-form equivalence shows that
this edge is still empty.

A complete terminal containing an empty edge has only that edge and no
atoms. This is proved from the canonical leaf restriction and the existing
original-empty-component theorem, then inherited through the actual tree.
Thus distinct original empty edges land in distinct terminal COMPONENTS,
not merely in distinct sigma-indexed edges. None of those components can
belong to a selected family whose actual atom counts are positive.

The resulting finite injection bounds the original empty-end count by
the exact number K of unselected complete terminals. No original input
is erased, no terminal is indexed by an atom, and no atom-conservation or
prescribed edge-count law is assumed. The subsequent F/G coordinate count
and covering estimate of Proposition9.9 are separate consumers.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalEmptyBudget

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalStarNonempty

noncomputable section

private theorem canonical_empty_edge_geometry
    (source : MoleculeData) (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)
    (edge : (componentRestrictionData source wellFormed {component}).incidence.Edge)
    (empty : (componentRestrictionData source wellFormed {component}).incidence.edgeForm edge =
      .emptyEnd) :
    (∀ other : (componentRestrictionData source wellFormed {component}).incidence.Edge,
      other = edge) ∧
      (componentRestrictionData source wellFormed {component}).incidence.atomCount = 0 := by
  let realization := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    wellFormed {component}
  let original := realization.edgeEquiv.symm edge
  have owner : source.incidence.moleculeComponentOfEdge original.1 = component := by
    have member := (source.mem_edgesInMoleculeComponents_iff {component} original.1).mp
      original.2
    change source.incidence.moleculeComponentOfEdge original.1 ∈ {component} at member
    exact Finset.mem_singleton.mp member
  have form : (componentRestrictionData source wellFormed {component}).incidence.edgeForm edge =
      source.incidence.edgeForm original.1 := by
    simpa only [original, Equiv.apply_symm_apply] using realization.edgeForm_map original
  have geometry := ActualEmptyComponentGeometry.exists_original_empty_edge_zero_atoms_and_full
    source wellFormed original.1 (form.symm.trans empty)
  dsimp only at geometry
  rw [owner] at geometry
  obtain ⟨anchor, _readback, only, _empty, zero, _full⟩ := geometry
  exact ⟨fun other => (only other).trans (only edge).symm, zero⟩

theorem terminal_empty_edge_geometry
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    ∀ (terminal : TerminalComponent tree)
      (edge : (terminalData tree terminal).incidence.Edge),
      (terminalData tree terminal).incidence.edgeForm edge = .emptyEnd →
        (∀ other : (terminalData tree terminal).incidence.Edge, other = edge) ∧
          (terminalData tree terminal).incidence.atomCount = 0 := by
  induction tree with
  | leaf source wellFormed =>
      intro component edge empty
      exact canonical_empty_edge_geometry source wellFormed component edge empty
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      intro terminal
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

theorem empty_sigma_eq_of_same_terminal
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed)
    (first second : Σ terminal : TerminalComponent tree,
      Definition73StarEdge (terminalData tree terminal).incidence)
    (empty : (terminalData tree first.1).incidence.edgeForm first.2.1 = .emptyEnd)
    (same : first.1 = second.1) : first = second := by
  rcases first with ⟨firstTerminal, firstEdge⟩
  rcases second with ⟨secondTerminal, secondEdge⟩
  dsimp only at same empty ⊢
  cases same
  apply congrArg (Sigma.mk firstTerminal)
  apply Subtype.ext
  exact ((terminal_empty_edge_geometry tree firstTerminal firstEdge.1 empty).1
    secondEdge.1).symm

/-- Every original empty edge occupies a distinct actual terminal outside
any family selected with positive atom counts. All empty inputs are kept. -/
theorem original_emptyEndEdges_card_le_unselected_terminals
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (selectedPositive : ∀ terminal ∈ selected,
      0 < (terminalData tree terminal).incidence.atomCount) :
    data.incidence.emptyEndEdges.card ≤
      (((Finset.univ : Finset (TerminalComponent tree)) \ selected).card) := by
  let originalStar (edge : ↥data.incidence.emptyEndEdges) :
      Definition73StarEdge data.incidence :=
    ⟨edge.1, (data.incidence.mem_starEdges edge.1).mpr
      (Or.inr (Or.inr ((data.incidence.mem_emptyEndEdges edge.1).mp edge.2)))⟩
  let located (edge : ↥data.incidence.emptyEndEdges) :=
    (terminalStarSigmaEquiv tree).symm (originalStar edge)
  have readback (edge : ↥data.incidence.emptyEndEdges) :
      terminalStarSigmaEquiv tree (located edge) = originalStar edge :=
    (terminalStarSigmaEquiv tree).apply_symm_apply (originalStar edge)
  have locatedEmpty (edge : ↥data.incidence.emptyEndEdges) :
      (terminalData tree (located edge).1).incidence.edgeForm (located edge).2.1 = .emptyEnd := by
    apply (terminalStarSigmaEquiv_emptyEnd_iff tree (located edge).1 (located edge).2).mpr
    change data.incidence.edgeForm (terminalStarSigmaEquiv tree (located edge)).1 = .emptyEnd
    rw [readback edge]
    exact (data.incidence.mem_emptyEndEdges edge.1).mp edge.2
  have notSelected (edge : ↥data.incidence.emptyEndEdges) : (located edge).1 ∉ selected := by
    intro member
    have zero := (terminal_empty_edge_geometry tree (located edge).1 (located edge).2.1
      (locatedEmpty edge)).2
    have positive := selectedPositive (located edge).1 member
    omega
  let assigned : ↥data.incidence.emptyEndEdges →
      ↥((Finset.univ : Finset (TerminalComponent tree)) \ selected) := fun edge =>
    ⟨(located edge).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, notSelected edge⟩⟩
  have injective : Function.Injective assigned := by
    intro first second equal
    have same : (located first).1 = (located second).1 := congrArg Subtype.val equal
    have sameLocated := empty_sigma_eq_of_same_terminal tree (located first) (located second)
      (locatedEmpty first) same
    have sameOriginal := congrArg (terminalStarSigmaEquiv tree) sameLocated
    rw [readback first, readback second] at sameOriginal
    exact Subtype.ext (congrArg
      (fun edge : Definition73StarEdge data.incidence => edge.val) sameOriginal)
  have count := Fintype.card_le_of_injective assigned injective
  simpa only [Fintype.card_coe] using count

end

end Boltzmann.Molecule.ActualTerminalEmptyBudget
