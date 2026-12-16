module

public import Boltzmann.Molecule.InitialGainIsomorphismQuotient
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Section 15 count, step S2: isolated empty top roots carry exchangeable labels

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1. For `M ∈ F^{trc.err}_{Λ_ℓ}` with `r(M) = [s]` the
paper defines `κ` as "the number of root particle lines that have an atom in
`M_ℓ` (the other root particle lines occur as empty ends in `M_ℓ`)", and
counts the top layer as "`s − κ` empty ends (with fixed labels) plus a graph".
The same page removes "a particle line `p ∈ r(M_ℓ) = [s]` [which] is an empty
end in `M` and `p ∉ r(M_{ℓ−1})`".

This module proves the Definition 3.3 content of "with fixed labels" for the
lines that page removes. A root line which is an induced empty end of the top
layer, is born in the top layer and lies outside the corrected initial support
`H₀` (no initial link and no initial gain mark, author correction C1729)
meets no atom at all, so it owns exactly one empty edge. Every permutation of
such lines among themselves is therefore induced by a genuine
gain-preserving data automorphism, which fixes all atoms, ports, links,
layers, all other lines and edges, and every gain end. Composing the root
labels with such a permutation stays in the same gain-preserving
Definition 3.3 class.

Proved here: `IsIsolatedTopRootLine` and its structural consequences,
`relabelLines`, the explicit isomorphism `relabelLinesIso` and the class
statement `relabelLines_equivalent`.

Nonclaims: this is not a counting statement, not Proposition 7.2,
Proposition 6.3 or equation (3.20), and it neither uses nor asserts FRONT's
positive-layer truncation carrier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeCount

open Classical Boltzmann.Molecule

noncomputable section

/-- Printed page 178: a root line which is an induced empty end of the top
layer `M_ℓ`, is born in `M_ℓ` (so it does not cross from `M_{ℓ−1}`), and is
outside the corrected initial support (no initial link, no gain mark). -/
def IsIsolatedTopRootLine (source : InitialGainMolecule)
    (line : source.molecule.data.incidence.Line) : Prop :=
  source.molecule.data.layers.IsRootLine line ∧
    source.molecule.data.IsInducedEmptyLineAt source.molecule.data.layers.bounds.top line ∧
    (source.molecule.data.layers.startLayer line).1 = source.molecule.data.layers.bounds.ellHi ∧
    ¬ source.gain.LineHasInitialSupport source.molecule.wellFormed line

namespace IsIsolatedTopRootLine

variable {source : InitialGainMolecule} {line : source.molecule.data.incidence.Line}

/-- An isolated top root carries no atom of any layer: every incident atom
would lie in its one-layer lifespan, hence in the top layer. -/
theorem atomsOnLine_eq_empty (isolated : IsIsolatedTopRootLine source line) :
    source.molecule.data.incidence.atomsOnLine line = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro atom member
  have onLine := (source.molecule.data.incidence.mem_atomsOnLine line atom).mp member
  have span := source.molecule.wellFormed.layerWellFormed.atomsWithinLifespans onLine
  have upper := AtomLayer.le_upper (source.molecule.data.layers.atomLayer atom)
  have born := isolated.2.2.1
  have atTop : source.molecule.data.layers.atomLayer atom =
      source.molecule.data.layers.bounds.top := by
    apply Subtype.ext
    change (source.molecule.data.layers.atomLayer atom).1 =
      source.molecule.data.layers.bounds.ellHi
    have lower := span.1
    omega
  exact isolated.2.1.2
    ⟨atom, (source.molecule.data.layers.mem_atomsAt _ atom).mpr atTop, onLine⟩

/-- Its unique bottom end is an empty end. -/
theorem bottom_emptyEnd (isolated : IsIsolatedTopRootLine source line) :
    source.molecule.data.incidence.edgeForm
      (source.molecule.wellFormed.lineEndWellFormed.bottomEndOf line).1 = .emptyEnd :=
  source.molecule.data.incidence.bottom_emptyEnd_of_atomsOnLine_eq_empty
    source.molecule.wellFormed.linePathWellFormed line isolated.atomsOnLine_eq_empty

/-- Every edge owned by an isolated top root is its single empty edge. -/
theorem edge_eq (isolated : IsIsolatedTopRootLine source line)
    (edge : source.molecule.data.incidence.Edge)
    (owner : source.molecule.data.incidence.lineOfEdge edge = line) :
    edge = (source.molecule.wellFormed.lineEndWellFormed.bottomEndOf line).1 := by
  have single :=
    source.molecule.wellFormed.linePathWellFormed.edgesOfLine_eq_singleton_of_bottom_emptyEnd
      line isolated.bottom_emptyEnd
  have member : edge ∈ source.molecule.data.incidence.edgesOfLine line :=
    (source.molecule.data.incidence.mem_edgesOfLine line edge).mpr owner
  rw [single] at member
  exact Finset.mem_singleton.mp member

/-- A line through an atom is never an isolated top root. -/
theorem not_of_atomOnLine {atom : source.molecule.data.incidence.Atom}
    (onLine : source.molecule.data.incidence.AtomOnLine atom line) :
    ¬ IsIsolatedTopRootLine source line := by
  intro isolated
  have member : atom ∈ source.molecule.data.incidence.atomsOnLine line :=
    (source.molecule.data.incidence.mem_atomsOnLine line atom).mpr onLine
  rw [isolated.atomsOnLine_eq_empty] at member
  exact Finset.notMem_empty atom member

/-- A line in the corrected initial support is never an isolated top root. -/
theorem not_of_support
    (supported : source.gain.LineHasInitialSupport source.molecule.wellFormed line) :
    ¬ IsIsolatedTopRootLine source line :=
  fun isolated => isolated.2.2.2 supported

end IsIsolatedTopRootLine

section Permutation

variable (source : InitialGainMolecule)

/-- Move the unique empty edge of an isolated top root along `σ`, and fix
every other edge. -/
def isolatedEdgeMap (σ : Equiv.Perm source.molecule.data.incidence.Line)
    (edge : source.molecule.data.incidence.Edge) : source.molecule.data.incidence.Edge :=
  if IsIsolatedTopRootLine source (source.molecule.data.incidence.lineOfEdge edge) then
    (source.molecule.wellFormed.lineEndWellFormed.bottomEndOf
      (σ (source.molecule.data.incidence.lineOfEdge edge))).1
  else edge

theorem isolatedEdgeMap_of_not_isolated (σ : Equiv.Perm source.molecule.data.incidence.Line)
    {edge : source.molecule.data.incidence.Edge}
    (notIsolated : ¬ IsIsolatedTopRootLine source
      (source.molecule.data.incidence.lineOfEdge edge)) :
    isolatedEdgeMap source σ edge = edge :=
  ite_eq_right notIsolated

private theorem isolatedEdgeMap_cancel (σ τ : Equiv.Perm source.molecule.data.incidence.Line)
    (preserve : ∀ line, IsIsolatedTopRootLine source line →
      IsIsolatedTopRootLine source (σ line))
    (cancel : ∀ line, τ (σ line) = line) (edge : source.molecule.data.incidence.Edge) :
    isolatedEdgeMap source τ (isolatedEdgeMap source σ edge) = edge := by
  by_cases isolated : IsIsolatedTopRootLine source
      (source.molecule.data.incidence.lineOfEdge edge)
  · have first : isolatedEdgeMap source σ edge =
        (source.molecule.wellFormed.lineEndWellFormed.bottomEndOf
          (σ (source.molecule.data.incidence.lineOfEdge edge))).1 := ite_eq_left isolated
    rw [first]
    have owner := source.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf
      (σ (source.molecule.data.incidence.lineOfEdge edge))
    unfold isolatedEdgeMap
    rw [owner, ite_eq_left (preserve _ isolated), cancel]
    exact (isolated.edge_eq edge rfl).symm
  · rw [isolatedEdgeMap_of_not_isolated source σ isolated]
    exact isolatedEdgeMap_of_not_isolated source τ isolated

variable (π : Equiv.Perm source.molecule.data.incidence.Line)
variable (support : ∀ line, π line ≠ line → IsIsolatedTopRootLine source line)
variable (closed : ∀ line, IsIsolatedTopRootLine source line →
  IsIsolatedTopRootLine source (π line))

include support in
/-- The permutation fixes every line which is not an isolated top root. -/
theorem perm_eq_of_not_isolated {line : source.molecule.data.incidence.Line}
    (notIsolated : ¬ IsIsolatedTopRootLine source line) : π line = line := by
  by_contra moved
  exact notIsolated (support line moved)

include support closed in
/-- Isolation is invariant along the permutation. -/
theorem isolated_perm_iff (line : source.molecule.data.incidence.Line) :
    IsIsolatedTopRootLine source (π line) ↔ IsIsolatedTopRootLine source line := by
  constructor
  · intro image
    by_contra notIsolated
    have fixed := perm_eq_of_not_isolated source π support notIsolated
    rw [fixed] at image
    exact notIsolated image
  · exact closed line

include support closed in
/-- Isolation is invariant along the inverse permutation. -/
theorem isolated_perm_symm_iff (line : source.molecule.data.incidence.Line) :
    IsIsolatedTopRootLine source (π.symm line) ↔ IsIsolatedTopRootLine source line := by
  have forward := isolated_perm_iff source π support closed (π.symm line)
  rw [Equiv.apply_symm_apply] at forward
  exact forward.symm

/-- The edge permutation induced by an isolated-line permutation. -/
def isolatedEdgeEquiv : Equiv.Perm source.molecule.data.incidence.Edge where
  toFun := isolatedEdgeMap source π
  invFun := isolatedEdgeMap source π.symm
  left_inv := isolatedEdgeMap_cancel source π π.symm closed
    (fun line => π.symm_apply_apply line)
  right_inv := isolatedEdgeMap_cancel source π.symm π
    (fun line isolated => (isolated_perm_symm_iff source π support closed line).mpr isolated)
    (fun line => π.apply_symm_apply line)

theorem isolatedEdgeEquiv_apply (edge : source.molecule.data.incidence.Edge) :
    isolatedEdgeEquiv source π support closed edge = isolatedEdgeMap source π edge :=
  rfl

/-- The induced edge map follows the line permutation on owners. -/
theorem isolatedEdgeEquiv_lineOfEdge (edge : source.molecule.data.incidence.Edge) :
    source.molecule.data.incidence.lineOfEdge (isolatedEdgeEquiv source π support closed edge) =
      π (source.molecule.data.incidence.lineOfEdge edge) := by
  rw [isolatedEdgeEquiv_apply]
  by_cases isolated : IsIsolatedTopRootLine source
      (source.molecule.data.incidence.lineOfEdge edge)
  · unfold isolatedEdgeMap
    rw [ite_eq_left isolated]
    exact source.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf _
  · rw [isolatedEdgeMap_of_not_isolated source π isolated,
      perm_eq_of_not_isolated source π support isolated]

/-- The induced edge map preserves every edge form. -/
theorem isolatedEdgeEquiv_edgeForm (edge : source.molecule.data.incidence.Edge) :
    source.molecule.data.incidence.edgeForm (isolatedEdgeEquiv source π support closed edge) =
      source.molecule.data.incidence.edgeForm edge := by
  rw [isolatedEdgeEquiv_apply]
  by_cases isolated : IsIsolatedTopRootLine source
      (source.molecule.data.incidence.lineOfEdge edge)
  · unfold isolatedEdgeMap
    rw [ite_eq_left isolated, (closed _ isolated).bottom_emptyEnd, isolated.edge_eq edge rfl,
      isolated.bottom_emptyEnd]
  · rw [isolatedEdgeMap_of_not_isolated source π isolated]

/-- The raw incidence automorphism: identity on atoms, ports and links,
`π` on lines, and the induced edge permutation. -/
def isolatedRawIncidenceIso :
    RawIncidenceIso source.molecule.data.incidence source.molecule.data.incidence where
  atomEquiv := Equiv.refl _
  edgeEquiv := isolatedEdgeEquiv source π support closed
  portEquiv := Equiv.refl _
  lineEquiv := π
  linkEquiv := Equiv.refl _
  atomKind_map _ := rfl
  edgeForm_map edge := isolatedEdgeEquiv_edgeForm source π support closed edge
  portEdge_map port :=
    (isolatedEdgeMap_of_not_isolated source π
      (IsIsolatedTopRootLine.not_of_atomOnLine ⟨port, rfl, rfl⟩)).symm
  portAtom_map _ := rfl
  portSide_map _ := rfl
  lineOfEdge_map edge := isolatedEdgeEquiv_lineOfEdge source π support closed edge

/-- The induced map on bottom ends fixes every end of an initial link. -/
theorem isolatedRawIncidenceIso_bottomEndEquiv_of_link
    (link : source.molecule.data.incidence.Link)
    (endEdge : source.molecule.data.incidence.BottomEnd)
    (member : endEdge ∈ source.molecule.data.links.linkEnds link) :
    (isolatedRawIncidenceIso source π support closed).bottomEndEquiv endEdge = endEdge := by
  apply Subtype.ext
  change isolatedEdgeMap source π endEdge.1 = endEdge.1
  apply isolatedEdgeMap_of_not_isolated
  apply IsIsolatedTopRootLine.not_of_support
  left
  exact ⟨link, (source.molecule.data.links.lineIncident_iff_exists_end _ link _).mpr
    ⟨endEdge, member, rfl⟩⟩

/-- The induced map on bottom ends fixes every selected initial gain end. -/
theorem isolatedRawIncidenceIso_bottomEndEquiv_of_gain
    (endEdge : source.molecule.data.incidence.BottomEnd)
    (member : endEdge ∈ source.gain.ends) :
    (isolatedRawIncidenceIso source π support closed).bottomEndEquiv endEdge = endEdge := by
  apply Subtype.ext
  change isolatedEdgeMap source π endEdge.1 = endEdge.1
  apply isolatedEdgeMap_of_not_isolated
  apply IsIsolatedTopRootLine.not_of_support
  right
  change source.molecule.wellFormed.lineEndWellFormed.bottomEndOf
    (source.molecule.data.incidence.lineOfEdge endEdge.1) ∈ source.gain.ends
  rw [source.molecule.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]
  exact member

/-- The complete molecule-data automorphism: layers, lifespans and initial
links are preserved exactly. -/
def isolatedDataIso : MoleculeDataIso source.molecule.data source.molecule.data where
  incidenceIso := isolatedRawIncidenceIso source π support closed
  bounds_eq := rfl
  atomLayer_map _ := rfl
  startLayer_map line := by
    change (source.molecule.data.layers.startLayer (π line)).1 =
      (source.molecule.data.layers.startLayer line).1
    by_cases isolated : IsIsolatedTopRootLine source line
    · rw [(closed line isolated).2.2.1, isolated.2.2.1]
    · rw [perm_eq_of_not_isolated source π support isolated]
  finishLayer_map line := by
    change FinishLayer.exactCode (source.molecule.data.layers.finishLayer (π line)) =
      FinishLayer.exactCode (source.molecule.data.layers.finishLayer line)
    by_cases isolated : IsIsolatedTopRootLine source line
    · have rootImage : source.molecule.data.layers.finishLayer (π line) = .rootSentinel :=
        (closed line isolated).1
      have root : source.molecule.data.layers.finishLayer line = .rootSentinel := isolated.1
      rw [rootImage, root]
    · rw [perm_eq_of_not_isolated source π support isolated]
  linkEnds_map link := by
    change source.molecule.data.links.linkEnds link =
      Sym2.map (isolatedRawIncidenceIso source π support closed).bottomEndEquiv
        (source.molecule.data.links.linkEnds link)
    have fixed : ∀ endEdge ∈ source.molecule.data.links.linkEnds link,
        (isolatedRawIncidenceIso source π support closed).bottomEndEquiv endEdge =
          id endEdge := fun endEdge member =>
      isolatedRawIncidenceIso_bottomEndEquiv_of_link source π support closed link endEdge member
    rw [Sym2.map_congr fixed, Sym2.map_id]
    rfl

end Permutation

/-- Compose the line labels with a line permutation; the molecule data,
well-formedness certificate and initial gain set are unchanged. -/
abbrev relabelLines (source : InitialGainMolecule)
    (σ : Equiv.Perm source.molecule.data.incidence.Line) : InitialGainMolecule where
  molecule :=
    { data := source.molecule.data
      wellFormed := source.molecule.wellFormed
      labels := ⟨σ.toEmbedding.trans source.molecule.labels.toEmbedding⟩ }
  gain := source.gain

@[simp] theorem relabelLines_labels (source : InitialGainMolecule)
    (σ : Equiv.Perm source.molecule.data.incidence.Line)
    (line : source.molecule.data.incidence.Line) :
    (relabelLines source σ).molecule.labels line = source.molecule.labels (σ line) :=
  rfl

/-- Isolation reads only data, well-formedness and gains, so relabeling does
not change it. -/
theorem relabelLines_isolated_iff (source : InitialGainMolecule)
    (σ : Equiv.Perm source.molecule.data.incidence.Line)
    (line : source.molecule.data.incidence.Line) :
    IsIsolatedTopRootLine (relabelLines source σ) line ↔
      IsIsolatedTopRootLine source line :=
  Iff.rfl

section Equivalence

variable (source : InitialGainMolecule)
variable (π : Equiv.Perm source.molecule.data.incidence.Line)
variable (support : ∀ line, π line ≠ line → IsIsolatedTopRootLine source line)
variable (closed : ∀ line, IsIsolatedTopRootLine source line →
  IsIsolatedTopRootLine source (π line))

/-- The explicit gain-preserving Definition 3.3 isomorphism from the
relabeled molecule to the original one. -/
def relabelLinesIso : InitialGainMoleculeIso (relabelLines source π) source where
  moleculeIso :=
    { dataIso := isolatedDataIso source π support closed
      rootLabel_map := fun _ _ => rfl }
  gain_map := by
    change source.gain.ends.map
        (isolatedRawIncidenceIso source π support closed).bottomEndEquiv.toEmbedding =
      source.gain.ends
    ext endEdge
    constructor
    · intro member
      obtain ⟨original, originalMember, rfl⟩ := Finset.mem_map.mp member
      change (isolatedRawIncidenceIso source π support closed).bottomEndEquiv original ∈
        source.gain.ends
      rw [isolatedRawIncidenceIso_bottomEndEquiv_of_gain source π support closed original
        originalMember]
      exact originalMember
    · intro member
      exact Finset.mem_map.mpr ⟨endEdge, member,
        isolatedRawIncidenceIso_bottomEndEquiv_of_gain source π support closed endEdge member⟩

include support closed in
/-- Page 178, "`s − κ` empty ends (with fixed labels)": permuting labels
among isolated empty top roots stays in the gain-preserving class. -/
theorem relabelLines_equivalent :
    InitialGainMoleculeEquivalent (relabelLines source π) source :=
  ⟨relabelLinesIso source π support closed⟩

include support closed in
/-- The literal root-label set is unchanged by such a relabeling. -/
theorem relabelLines_rootLabelSet :
    (relabelLines source π).molecule.labels.rootLabelSet
        (relabelLines source π).molecule.data.layers =
      source.molecule.labels.rootLabelSet source.molecule.data.layers :=
  rootLabelSet_eq_of_labeledMoleculeIso (relabelLinesIso source π support closed).moleculeIso

end Equivalence

end
end Boltzmann.Estimates.Section15QuantitativeCount
