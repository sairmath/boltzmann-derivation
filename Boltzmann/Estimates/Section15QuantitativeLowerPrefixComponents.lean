module

public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Section 15, Case 1: the complete components of `M_<ℓ`

Locked source: arXiv:2408.07818v3, proof of Proposition 6.3 assuming
Proposition 15.1, printed page 178:

> "Case 1: assume the sole component of `Mℓ` has no particle line in
> `r(Mℓ−1)`. In this case, `Mℓ` and `M<ℓ` are two disconnected components of
> `M`, which we can cut separately. Note that `|r(M<ℓ)| = s − κ`."

with the layer sets `p(Mℓ′)`, `r(Mℓ′)` of Definition 3.18 (printed page 31)
and the top clause of Definition 3.20(4) (printed page 32): every empty end
of `Mℓ` is a root particle line.

Here `ℓ = ellHi`. A particle line is *lower* when it is born below `ℓ`. Under
the Case 1 hypothesis `TopSeparated`, two lines through one atom are both lower
or both not (a lower line through an atom of `Mℓ` would lie in `r(Mℓ−1)`), so
lowerness is constant on complete components. `lowerComponents` is the set of
complete components of the lower lines. Its exact carriers are: the lower lines,
the edges and ports of lower lines, and the atoms of the layers below `ℓ`. Every
initial link is internal to it, since linked lines are born at layer one. A
lower line with a physical finish ends below `ℓ`: otherwise it is an empty end
of `Mℓ` in `r(Mℓ−1)`, hence a root by the top clause.

This is the paper's statement that `Mℓ` and `M<ℓ` are disconnected, made
carrier-exact. Nonclaims: no restriction molecule is built here, no clause of
Definition 3.20 is transported, and nothing about Proposition 9.7 or 6.3 is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeLowerPrefix

open Classical Boltzmann.Molecule

noncomputable section

variable (data : MoleculeData)

/-- Page 178, Case 1, with `ℓ = ellHi`: no particle line through an atom of
`Mℓ` lies in `r(Mℓ−1)`. -/
def TopSeparated : Prop :=
  ∀ line : data.incidence.Line,
    data.incidence.LineIntersectsAtomSet (data.layers.atomsAt data.layers.bounds.top) line →
      ∀ below : AtomLayer data.layers.bounds, below.1 + 1 = data.layers.bounds.ellHi →
        line ∉ data.layers.linesCrossingAt below

/-- A particle line of `M<ℓ`: it is born below the top layer. -/
def IsLowerLine (line : data.incidence.Line) : Prop :=
  (data.layers.startLayer line).1 < data.layers.bounds.ellHi

/-- The physical layer `ℓ − 1`. -/
def belowTop (below : data.layers.bounds.ellLo < data.layers.bounds.ellHi) :
    AtomLayer data.layers.bounds :=
  ⟨data.layers.bounds.ellHi - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

@[simp] theorem belowTop_val (below : data.layers.bounds.ellLo < data.layers.bounds.ellHi) :
    (belowTop data below).1 = data.layers.bounds.ellHi - 1 := rfl

variable {data} (wf : data.WellFormed)

/-- A line which crosses into the layer below the top and contains a given
layer in its lifespan crosses that lower layer. -/
private theorem crosses_belowTop {line : data.incidence.Line}
    (below : data.layers.bounds.ellLo < data.layers.bounds.ellHi)
    (start : (data.layers.startLayer line).1 < data.layers.bounds.ellHi)
    (reaches : (data.layers.finishLayer line).Contains data.layers.bounds.top) :
    line ∈ data.layers.linesCrossingAt (belowTop data below) := by
  rw [data.layers.mem_linesCrossingAt]
  refine ⟨by rw [belowTop_val]; omega, ?_⟩
  rw [FinishLayer.strictlyAfter_iff_succ_le_endpointIndex, belowTop_val]
  rw [FinishLayer.contains_iff_le_endpointIndex] at reaches
  change data.layers.bounds.ellHi ≤ _ at reaches
  omega

include wf in
/-- Under Case 1 a line through an atom is lower exactly when the atom lies
below the top layer. -/
theorem isLowerLine_iff_of_atomOnLine (separated : TopSeparated data)
    {atom : data.incidence.Atom} {line : data.incidence.Line}
    (on : data.incidence.AtomOnLine atom line) :
    IsLowerLine data line ↔ (data.layers.atomLayer atom).1 < data.layers.bounds.ellHi := by
  have within := wf.layerWellFormed.atomsWithinLifespans on
  constructor
  · intro lower
    by_contra notBelow
    have atTop : data.layers.atomLayer atom = data.layers.bounds.top :=
      Subtype.ext (le_antisymm (AtomLayer.le_upper _) (not_lt.mp notBelow))
    have below : data.layers.bounds.ellLo < data.layers.bounds.ellHi :=
      lt_of_le_of_lt (AtomLayer.lower_le _) lower
    have reaches := within.2
    rw [atTop] at reaches
    exact separated line ⟨atom, (data.layers.mem_atomsAt _ _).mpr atTop, on⟩
      (belowTop data below) (by rw [belowTop_val]; omega)
      (crosses_belowTop below lower reaches)
  · intro lt
    exact lt_of_le_of_lt within.1 lt

include wf in
/-- Two lines through one atom are both lower or both not. -/
theorem isLowerLine_iff_of_sharedAtom (separated : TopSeparated data)
    {atom : data.incidence.Atom} {first second : data.incidence.Line}
    (onFirst : data.incidence.AtomOnLine atom first)
    (onSecond : data.incidence.AtomOnLine atom second) :
    IsLowerLine data first ↔ IsLowerLine data second :=
  (isLowerLine_iff_of_atomOnLine wf separated onFirst).trans
    (isLowerLine_iff_of_atomOnLine wf separated onSecond).symm

/-- Lowerness is constant along the all-atom line graph. -/
theorem isLowerLine_iff_of_sameLineCollision (separated : TopSeparated data)
    {first second : data.incidence.Line}
    (graph : (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).SameComponent
      first second) :
    IsLowerLine data first ↔ IsLowerLine data second := by
  induction graph with
  | rel first second adjacent =>
      obtain ⟨atom, endpoints⟩ := adjacent
      have pair : data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom =
          Sym2.mk first second := endpoints
      have firstMember : first ∈ data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom := by
        rw [pair]
        exact Sym2.mem_mk_left _ _
      have secondMember :
          second ∈ data.incidence.lineEndpoints wf.atomsHaveTwoBottomPorts atom := by
        rw [pair]
        exact Sym2.mem_mk_right _ _
      exact isLowerLine_iff_of_sharedAtom wf separated
        ((data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
          wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom first).mp firstMember)
        ((data.incidence.mem_lineEndpoints_iff_atomOnLine wf.linePathWellFormed
          wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts atom second).mp secondMember)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ firstIH secondIH => exact firstIH.trans secondIH

/-- Lowerness is constant on complete molecule components. -/
theorem isLowerLine_iff_of_componentOfLine_eq (separated : TopSeparated data)
    {first second : data.incidence.Line}
    (same : data.incidence.moleculeComponentOfLine wf.lineEndWellFormed first =
      data.incidence.moleculeComponentOfLine wf.lineEndWellFormed second) :
    IsLowerLine data first ↔ IsLowerLine data second :=
  isLowerLine_iff_of_sameLineCollision wf separated
    ((data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
      wf.linePathWellFormed wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      first second).mpr same)

/-- The complete components of `M<ℓ`: those of the lower lines. -/
def lowerComponents : Finset data.incidence.MoleculeComponent :=
  (data.incidence.lineFinset.filter (IsLowerLine data)).image
    (data.incidence.moleculeComponentOfLine wf.lineEndWellFormed)

/-- The retained lines are exactly the lower lines. -/
theorem lineIn_lowerComponents_iff (separated : TopSeparated data)
    (line : data.incidence.Line) :
    data.LineInMoleculeComponents wf.lineEndWellFormed (lowerComponents wf) line ↔
      IsLowerLine data line := by
  unfold MoleculeData.LineInMoleculeComponents lowerComponents
  constructor
  · intro member
    obtain ⟨other, otherMember, same⟩ := Finset.mem_image.mp member
    exact (isLowerLine_iff_of_componentOfLine_eq wf separated same).mp
      (Finset.mem_filter.mp otherMember).2
  · intro lower
    exact Finset.mem_image.mpr
      ⟨line, Finset.mem_filter.mpr ⟨RawIncidence.mem_lineFinset _ _, lower⟩, rfl⟩

theorem mem_lowerLines_iff (separated : TopSeparated data) (line : data.incidence.Line) :
    line ∈ data.linesInMoleculeComponents wf.lineEndWellFormed (lowerComponents wf) ↔
      IsLowerLine data line := by
  rw [data.mem_linesInMoleculeComponents_iff]
  exact lineIn_lowerComponents_iff wf separated line

/-- The retained edges are exactly the edges of lower lines. -/
theorem edgeIn_lowerComponents_iff (separated : TopSeparated data)
    (edge : data.incidence.Edge) :
    data.EdgeInMoleculeComponents (lowerComponents wf) edge ↔
      IsLowerLine data (data.incidence.lineOfEdge edge) := by
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    wf.linePathWellFormed (data.incidence.lineOfEdge edge) edge rfl]
  exact lineIn_lowerComponents_iff wf separated _

theorem mem_lowerEdges_iff (separated : TopSeparated data) (edge : data.incidence.Edge) :
    edge ∈ data.edgesInMoleculeComponents (lowerComponents wf) ↔
      IsLowerLine data (data.incidence.lineOfEdge edge) := by
  rw [data.mem_edgesInMoleculeComponents_iff]
  exact edgeIn_lowerComponents_iff wf separated edge

/-- The retained ports are exactly the ports on edges of lower lines. -/
theorem mem_lowerPorts_iff (separated : TopSeparated data) (port : data.incidence.Port) :
    port ∈ data.portsInMoleculeComponents (lowerComponents wf) ↔
      IsLowerLine data (data.incidence.lineOfEdge (data.incidence.portEdge port)) := by
  rw [data.mem_portsInMoleculeComponents_iff]
  exact edgeIn_lowerComponents_iff wf separated _

/-- The retained atoms are exactly the atoms below the top layer. -/
theorem mem_lowerAtoms_iff (separated : TopSeparated data) (atom : data.incidence.Atom) :
    atom ∈ data.atomsInMoleculeComponents (lowerComponents wf) ↔
      (data.layers.atomLayer atom).1 < data.layers.bounds.ellHi := by
  rw [data.mem_atomsInMoleculeComponents_iff]
  constructor
  · rintro ⟨edge, side, selected, incident⟩
    obtain ⟨port, atAtom, _, atEdge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
    have on : data.incidence.AtomOnLine atom (data.incidence.lineOfEdge edge) :=
      ⟨port, atAtom, by rw [atEdge]⟩
    exact (isLowerLine_iff_of_atomOnLine wf separated on).mp
      ((edgeIn_lowerComponents_iff wf separated edge).mp selected)
  · intro lt
    let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
    have atPort := (data.incidence.mem_bottomPortsAt atom pair.first).mp pair.first_mem
    let edge := data.incidence.portEdge pair.first
    have on : data.incidence.AtomOnLine atom (data.incidence.lineOfEdge edge) :=
      ⟨pair.first, atPort.1, rfl⟩
    refine ⟨edge, .bottom, ?_, ?_⟩
    · exact (edgeIn_lowerComponents_iff wf separated edge).mpr
        ((isLowerLine_iff_of_atomOnLine wf separated on).mpr lt)
    · exact (data.incidence.edgeAtAtomOnSide_iff atom .bottom edge).mpr
        ⟨pair.first, atPort.1, atPort.2, rfl⟩

/-- A line born at layer one is lower when there is a layer above it. -/
theorem isLowerLine_of_start_eq_one {line : data.incidence.Line}
    (start : (data.layers.startLayer line).1 = 1)
    (two : 1 < data.layers.bounds.ellHi) : IsLowerLine data line := by
  unfold IsLowerLine
  omega

/-- Every initial link is internal to `M<ℓ`: its two lines are born at layer one. -/
theorem lowerComponents_linkInternal (separated : TopSeparated data)
    (below : data.layers.bounds.ellLo < data.layers.bounds.ellHi)
    (link : data.incidence.Link) :
    data.InitialLinkInternalToMoleculeComponents (lowerComponents wf) link := by
  intro endEdge incident
  have start := wf.initialLinkWellFormed.startLayer_eq_one_of_endIncident incident
  have lowest := wf.initialLinkWellFormed.ellLo_eq_one link
  apply (edgeIn_lowerComponents_iff wf separated endEdge.1).mpr
  exact isLowerLine_of_start_eq_one start (by omega)

theorem mem_lowerLinks (separated : TopSeparated data)
    (below : data.layers.bounds.ellLo < data.layers.bounds.ellHi)
    (link : data.incidence.Link) :
    link ∈ data.initialLinksInternalToMoleculeComponents (lowerComponents wf) := by
  rw [data.mem_initialLinksInternalToMoleculeComponents_iff]
  exact lowerComponents_linkInternal wf separated below link

/-- A lower line with a physical finish ends below the top layer: otherwise it
is an empty end of `Mℓ` lying in `r(Mℓ−1)`, hence a root line. -/
theorem lower_finish_lt (separated : TopSeparated data)
    (topRoots : ∀ line, data.IsInducedEmptyLineAt data.layers.bounds.top line →
      data.layers.IsRootLine line)
    {line : data.incidence.Line} (lower : IsLowerLine data line)
    {last : AtomLayer data.layers.bounds} (finish : data.layers.finishLayer line = .physical last) :
    last.1 < data.layers.bounds.ellHi := by
  by_contra notBelow
  have lastTop : last.1 = data.layers.bounds.ellHi :=
    le_antisymm (AtomLayer.le_upper _) (not_lt.mp notBelow)
  have reaches : (data.layers.finishLayer line).Contains data.layers.bounds.top := by
    rw [finish]
    change data.layers.bounds.ellHi ≤ last.1
    omega
  have below : data.layers.bounds.ellLo < data.layers.bounds.ellHi :=
    lt_of_le_of_lt (AtomLayer.lower_le _) lower
  have crossing := crosses_belowTop below lower reaches
  have empty : data.IsInducedEmptyLineAt data.layers.bounds.top line := by
    refine ⟨(data.layers.mem_linesOccurringAt _ _).mpr ⟨le_of_lt lower, reaches⟩, ?_⟩
    intro intersects
    exact separated line intersects (belowTop data below) (by rw [belowTop_val]; omega) crossing
  have root := topRoots line empty
  unfold LayerData.IsRootLine at root
  rw [finish] at root
  cases root

end

end Boltzmann.Estimates.Section15QuantitativeLowerPrefix
