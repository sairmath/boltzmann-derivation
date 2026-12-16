module

public import Boltzmann.Molecule.Cutting.ToyLayerSelection
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Combinatorics.FiniteMultigraphComponentRestriction

/-!
# Section 11.6: actual crossing-line connections and exceptional components

Locked source: arXiv:2408.07818v3, printed pages 121--123,
Definition 11.23(2)--(3) and Proposition 11.24.

Connection counts are filters of `LayerData.linesCrossingAt`, using literal
atom-on-line incidence and the existing induced bond multigraph. Cycles are
positive circuit rank of the actual component subgraph, with all bond
identities retained. The graph component and crossing line carriers are never
replaced by abstract sets having the same cardinality.

The interval component coverage and within-line connectivity hypotheses in
the component bound below are explicit local path obligations. This file does
not assert that the currently unfinished Proposition 10.4 supplies them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

namespace LayerData

variable {M : RawIncidence}

noncomputable section

/-- `M_[ellD:ellU)`, the exact slab used to define `v*_ellD`. -/
def toyConnectionAtoms (data : LayerData M)
    (lower upper : AtomLayer data.bounds) : Finset M.Atom :=
  M.atomFinset.filter fun atom =>
    lower.1 ≤ (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 < upper.1

@[simp] theorem mem_toyConnectionAtoms (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (atom : M.Atom) :
    atom ∈ data.toyConnectionAtoms lower upper ↔
      lower.1 ≤ (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 < upper.1 := by
  simp [toyConnectionAtoms]

/-- When `next = lower + 1`, the slab defining `v*_next` is exactly the
open middle carrier in Definition 11.23(3), atom by atom. -/
theorem toyConnectionAtoms_successor_eq_middle (data : LayerData M)
    (lower next upper : AtomLayer data.bounds) (hnext : next.1 = lower.1 + 1) :
    data.toyConnectionAtoms next upper = data.toyMiddleAtoms lower upper := by
  ext atom
  simp only [mem_toyConnectionAtoms, mem_toyMiddleAtoms, hnext]
  omega

/-- A particle line meets an actual component of an induced interval graph. -/
def LineMeetsToyComponent (_data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (component : (M.inducedBondMultigraph h atoms).Component)
    (line : M.Line) : Prop :=
  ∃ atom : M.AtomIn atoms,
    (M.inducedBondMultigraph h atoms).componentOf atom = component ∧
      M.AtomOnLine atom.1 line

/-- The exceptional-component predicate of Definition 11.23(3): at least two
distinct crossing particle lines meet the component, or it contains a cycle.
Positive circuit rank detects cycles in the literal multigraph, including
parallel-bond cycles. -/
def ToyExceptionalComponent (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line)
    (component : (M.inducedBondMultigraph h atoms).Component) : Prop :=
  (∃ first ∈ crossings, ∃ second ∈ crossings, first ≠ second ∧
    data.LineMeetsToyComponent h atoms component first ∧
    data.LineMeetsToyComponent h atoms component second) ∨
  0 < ((M.inducedBondMultigraph h atoms).componentSubgraph component).circuitRank

/-- A crossing line contributes to `v*` precisely when its component connects
it to another crossing line or to a cycle within the selected slab. -/
def ToyCrossingConnected (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line) (line : M.Line) : Prop :=
  ∃ component : (M.inducedBondMultigraph h atoms).Component,
    data.LineMeetsToyComponent h atoms component line ∧
      ((∃ other ∈ crossings, other ≠ line ∧
          data.LineMeetsToyComponent h atoms component other) ∨
        0 < ((M.inducedBondMultigraph h atoms).componentSubgraph component).circuitRank)

/-- The actual subset of crossing lines counted in Definition 11.23(2). -/
def toyConnectedCrossings (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line) : Finset M.Line := by
  classical
  exact crossings.filter (data.ToyCrossingConnected h atoms crossings)

@[simp] theorem mem_toyConnectedCrossings (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line) (line : M.Line) :
    line ∈ data.toyConnectedCrossings h atoms crossings ↔
      line ∈ crossings ∧ data.ToyCrossingConnected h atoms crossings line := by
  classical
  simp [toyConnectedCrossings]

/-- Definition 11.23(2)'s `v*_ellD`; `upperPrevious` is the physical layer
`ellU - 1`, and the full `r(M_(ellU-1))` carrier is retained. -/
def toyConnectionCount (data : LayerData M)
    (h : M.BondOrientationWellFormed)
    (upperPrevious upper lower : AtomLayer data.bounds) : ℕ :=
  (data.toyConnectedCrossings h (data.toyConnectionAtoms lower upper)
    (data.linesCrossingAt upperPrevious)).card

/-- The count `v*_ellD` cannot exceed `s_(ellU-1)`. -/
theorem toyConnectionCount_le_crossingCount (data : LayerData M)
    (h : M.BondOrientationWellFormed)
    (upperPrevious upper lower : AtomLayer data.bounds) :
    data.toyConnectionCount h upperPrevious upper lower ≤
      data.toyCrossingCount upperPrevious := by
  classical
  apply Finset.card_le_card
  exact Finset.filter_subset _ _

/-- The bottom identity in Definition 11.23(2) follows from the explicit
line-by-line connectivity condition. Establishing that condition from
Proposition 10.4(9) and `H0 = ∅` remains an upstream obligation. -/
theorem toyConnectionCount_bottom_eq (data : LayerData M)
    (h : M.BondOrientationWellFormed)
    (upperPrevious upper : AtomLayer data.bounds)
    (hbottom : ∀ line ∈ data.linesCrossingAt upperPrevious,
      data.ToyCrossingConnected h
        (data.toyConnectionAtoms data.bounds.bottom upper)
        (data.linesCrossingAt upperPrevious) line) :
    data.toyConnectionCount h upperPrevious upper data.bounds.bottom =
      data.toyCrossingCount upperPrevious := by
  classical
  apply congrArg Finset.card
  apply Finset.filter_eq_self.mpr
  exact hbottom

/-- The actual finite family of exceptional components, with their existing
component quotient carrier. -/
def toyExceptionalComponents (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line) :
    Finset (M.inducedBondMultigraph h atoms).Component := by
  classical
  exact Finset.univ.filter (data.ToyExceptionalComponent h atoms crossings)

@[simp] theorem mem_toyExceptionalComponents (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line)
    (component : (M.inducedBondMultigraph h atoms).Component) :
    component ∈ data.toyExceptionalComponents h atoms crossings ↔
      data.ToyExceptionalComponent h atoms crossings component := by
  classical
  simp [toyExceptionalComponents]

/-- A crossing meeting an exceptional component is counted. -/
theorem toyCrossingConnected_of_exceptional (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line)
    {component : (M.inducedBondMultigraph h atoms).Component} {line : M.Line}
    (hmeets : data.LineMeetsToyComponent h atoms component line)
    (hexceptional : data.ToyExceptionalComponent h atoms crossings component) :
    data.ToyCrossingConnected h atoms crossings line := by
  refine ⟨component, hmeets, ?_⟩
  rcases hexceptional with ⟨first, hfirst, second, hsecond, hne, hmf, hms⟩ | hcycle
  · left
    by_cases hfirstEq : first = line
    · exact ⟨second, hsecond, by simpa [hfirstEq] using hne.symm, hms⟩
    · exact ⟨first, hfirst, hfirstEq, hmf⟩
  · exact Or.inr hcycle

/-- Zero exceptional components implies a genuine forest on every component
subgraph. This is obtained from the cycle clause, rather than postulated. -/
theorem component_forest_of_no_toyExceptionalComponents (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line)
    (hzero : data.toyExceptionalComponents h atoms crossings = ∅)
    (component : (M.inducedBondMultigraph h atoms).Component) :
    ((M.inducedBondMultigraph h atoms).componentSubgraph component).IsForest := by
  apply (((M.inducedBondMultigraph h atoms).componentSubgraph component).circuitRank_eq_zero_iff_isForest).mp
  have hnonneg := ((M.inducedBondMultigraph h atoms).componentSubgraph component).circuitRank_nonneg
  have hnpos : ¬ 0 < ((M.inducedBondMultigraph h atoms).componentSubgraph component).circuitRank := by
    intro hpos
    have hmem := (data.mem_toyExceptionalComponents h atoms crossings component).mpr
      (Or.inr hpos)
    rw [hzero] at hmem
    exact Finset.notMem_empty component hmem
  omega

/-- The entire induced middle graph is a forest when there are no
exceptional components. Every summand is proved zero individually before the
component circuit-rank sum is used. -/
theorem forest_of_no_toyExceptionalComponents (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line)
    (hzero : data.toyExceptionalComponents h atoms crossings = ∅) :
    (M.inducedBondMultigraph h atoms).IsForest := by
  classical
  apply ((M.inducedBondMultigraph h atoms).circuitRank_eq_zero_iff_isForest).mp
  rw [← (M.inducedBondMultigraph h atoms).sum_circuitRank_componentSubgraph]
  apply Finset.sum_eq_zero
  intro component _
  exact (((M.inducedBondMultigraph h atoms).componentSubgraph component).circuitRank_eq_zero_iff_isForest).mpr
    (data.component_forest_of_no_toyExceptionalComponents h atoms crossings hzero component)

/-- Zero exceptional components implies that a component meets at most one
of the displayed crossing-line identities. -/
theorem crossing_unique_of_no_toyExceptionalComponents (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line)
    (hzero : data.toyExceptionalComponents h atoms crossings = ∅)
    {component : (M.inducedBondMultigraph h atoms).Component}
    {first second : M.Line} (hfirst : first ∈ crossings) (hsecond : second ∈ crossings)
    (hmeetsFirst : data.LineMeetsToyComponent h atoms component first)
    (hmeetsSecond : data.LineMeetsToyComponent h atoms component second) :
    first = second := by
  by_contra hne
  have hmem := (data.mem_toyExceptionalComponents h atoms crossings component).mpr
    (Or.inl ⟨first, hfirst, second, hsecond, hne, hmeetsFirst, hmeetsSecond⟩)
  rw [hzero] at hmem
  exact Finset.notMem_empty component hmem

/-- The exceptional-component bound in Definition 11.23(3), using actual
crossing-line witnesses. The hypotheses are local incidence/path facts:
every exceptional component meets a crossing, and one line cannot meet two
components. The injection is constructed from those witnesses. -/
theorem toyExceptionalComponents_card_le_connectedCrossings (data : LayerData M)
    (h : M.BondOrientationWellFormed) (atoms : Finset M.Atom)
    (crossings : Finset M.Line)
    (hcoverage : ∀ component ∈ data.toyExceptionalComponents h atoms crossings,
      ∃ line ∈ crossings, data.LineMeetsToyComponent h atoms component line)
    (hlineConnected : ∀ line ∈ crossings,
      ∀ first second : (M.inducedBondMultigraph h atoms).Component,
      data.LineMeetsToyComponent h atoms first line →
      data.LineMeetsToyComponent h atoms second line → first = second) :
    (data.toyExceptionalComponents h atoms crossings).card ≤
      (data.toyConnectedCrossings h atoms crossings).card := by
  classical
  let witness := fun component : ↥(data.toyExceptionalComponents h atoms crossings) =>
    Classical.choose (hcoverage component.1 component.2)
  have hwitness (component : ↥(data.toyExceptionalComponents h atoms crossings)) :
      witness component ∈ crossings ∧
        data.LineMeetsToyComponent h atoms component.1 (witness component) :=
    Classical.choose_spec (hcoverage component.1 component.2)
  let injection : ↥(data.toyExceptionalComponents h atoms crossings) →
      ↥(data.toyConnectedCrossings h atoms crossings) := fun component =>
    ⟨witness component, (data.mem_toyConnectedCrossings h atoms crossings _).mpr
      ⟨(hwitness component).1,
        data.toyCrossingConnected_of_exceptional h atoms crossings (hwitness component).2
          ((data.mem_toyExceptionalComponents h atoms crossings component.1).mp component.2)⟩⟩
  have hinjective : Function.Injective injection := by
    intro first second heq
    have hline : witness first = witness second := congrArg Subtype.val heq
    apply Subtype.ext
    exact hlineConnected (witness first) (hwitness first).1 first.1 second.1
      (hwitness first).2 (hline ▸ (hwitness second).2)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective injection hinjective

/-- The root-line bound for the number of actual upper components in
Proposition 11.24. The local path hypotheses explicitly record the uses of
Proposition 10.4(5), (7), and Remark 10.5 in its proof. The conclusion counts
`MU`, as in the statement; printed page 122's reference to `MD` is a typo. -/
theorem toyUpper_componentNumber_le_crossingCount (data : LayerData M)
    (h : M.BondOrientationWellFormed) (lower upper : AtomLayer data.bounds)
    (hcoverage : ∀ atom : M.AtomIn (data.toyUpperAtoms lower upper),
      ∃ line ∈ data.linesCrossingAt upper,
        ∃ other : M.AtomIn (data.toyUpperAtoms lower upper),
          M.AtomOnLine other.1 line ∧
          M.SameBondComponentWithin (data.toyUpperAtoms lower upper) atom other)
    (hlineConnected : ∀ line ∈ data.linesCrossingAt upper,
      ∀ first second : M.AtomIn (data.toyUpperAtoms lower upper),
      M.AtomOnLine first.1 line → M.AtomOnLine second.1 line →
        M.SameBondComponentWithin (data.toyUpperAtoms lower upper) first second) :
    M.bondComponentNumber (data.toyUpperAtoms lower upper) ≤
      data.toyCrossingCount upper := by
  classical
  let graph := M.inducedBondMultigraph h (data.toyUpperAtoms lower upper)
  have coverage (component : graph.Component) :
      ∃ line ∈ data.linesCrossingAt upper,
        data.LineMeetsToyComponent h (data.toyUpperAtoms lower upper) component line := by
    obtain ⟨line, hline, other, honline, hsame⟩ :=
      hcoverage (graph.componentRepresentative component)
    refine ⟨line, hline, other, ?_, honline⟩
    have hcomp := (graph.componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff h _ _ _).mpr hsame)
    exact hcomp.symm.trans (Quotient.out_eq component)
  let witness : graph.Component → ↥(data.linesCrossingAt upper) := fun component =>
    ⟨Classical.choose (coverage component), (Classical.choose_spec (coverage component)).1⟩
  have injective : Function.Injective witness := by
    intro first second heq
    have hline : (witness first).1 = (witness second).1 := congrArg Subtype.val heq
    obtain ⟨a, hacomp, haline⟩ := (Classical.choose_spec (coverage first)).2
    obtain ⟨b, hbcomp, hbline⟩ := (Classical.choose_spec (coverage second)).2
    have hsame := hlineConnected (witness first).1 (witness first).2 a b haline
      (hline ▸ hbline)
    exact hacomp.symm.trans (((graph.componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff h _ _ _).mpr hsame)).trans hbcomp)
  have hcard := Fintype.card_le_of_injective witness injective
  rw [Fintype.card_congr (M.inducedBondMultigraphComponentEquiv h _), Fintype.card_coe] at hcard
  exact hcard

end
end LayerData
end Boltzmann.Molecule
