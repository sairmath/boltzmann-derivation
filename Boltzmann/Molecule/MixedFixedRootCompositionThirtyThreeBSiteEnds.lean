module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBSiteOrdered

/-!
# A two-atom collision leaf with one fixed top and one fixed bottom

Locked arXiv:2408.07818v3, Definitions 8.3 and 8.12 (printed pp. 68–72).

`TwoEndsData L` records the literal incidence of a two-atom fixed leaf `L`
of an actual cut: atoms `F`, `G` (both collision atoms, every atom is one of
them), one bond, oriented from a bottom port of `F` to a top port of `G`, no
empty edge, and exactly two fixed ends: `topEdge` at a top port of `F` and
`bottomEdge` at a bottom port of `G`. It covers the serial leaves of
`Geometry` and the nonserial printed Case 3 alike (no slot is fixed).

For the actual cut of a FULL parent whose fixed output carries such data:

* `TwoEndsData.topBond` (`e₀`): the original bond at the original port of the
  fixed top; its bottom port `topLower` is at a selected atom and carries a
  free bottom end of the whole cut, whose free-output copy is `freeBottom`;
* `TwoEndsData.bottomBond` (`e₁`): the original bond at the original port of
  the fixed bottom; its top port `bottomUpper` is at a selected atom; its
  free-output edge is `upperEdge` (`eA`);
* `freeBottom_new`, `free_inherited`, `leaf_inherited`: `freeBottom` is the
  only free-output bottom end that is not an inherited original bottom end,
  and every leaf bottom end other than `bottomEdge` is inherited.

Nonclaims: no measure, law or estimate; no statement for leaves with an
oscillator atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open RawIncidence.OvSegment.GeneralCutArity RawIncidence.OvSegment.GeneralCutInheritedEnds
open RawIncidence.OvSegment.GeneralCutStarData RawIncidence.OvSegment.GeneralCutParent
open GeneralCutOutputBoundaryKernels

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- An affected port stays affected at any port of the same original edge. -/
theorem twoSite_affected_of_portEdge_eq {M : RawIncidence} {hpath : M.LinePathWellFormed}
    {cut : Finset M.Atom} {p q : M.Port} (same : M.portEdge p = M.portEdge q)
    (affected : OriginalPortAffected hpath cut q) : OriginalPortAffected hpath cut p := by
  unfold OriginalPortAffected
  rw [same]
  exact affected

/-- The literal incidence data of a two-atom collision leaf with one fixed
top end (at `F`) and one fixed bottom end (at `G`). -/
structure TwoEndsData (L : MoleculeData) : Type where
  F : L.incidence.Atom
  G : L.incidence.Atom
  different : F ≠ G
  exhaustive : ∀ atom : L.incidence.Atom, atom = F ∨ atom = G
  kindF : L.incidence.atomKind F = .C
  kindG : L.incidence.atomKind G = .C
  bond : L.incidence.Edge
  bondForm : L.incidence.edgeForm bond = .bond
  uniqueBond : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge = .bond → edge = bond
  bondAtF : L.incidence.EdgeAtAtomOnSide F .bottom bond
  bondAtG : L.incidence.EdgeAtAtomOnSide G .top bond
  noEmpty : ∀ edge : L.incidence.Edge, L.incidence.edgeForm edge ≠ .emptyEnd
  topEdge : L.incidence.Edge
  topPort : L.incidence.Port
  topPort_mem : topPort ∈ L.incidence.topPortsAt F
  topPort_edge : L.incidence.portEdge topPort = topEdge
  bottomEdge : L.incidence.BottomEnd
  bottomPort : L.incidence.Port
  bottomPort_mem : bottomPort ∈ L.incidence.bottomPortsAt G
  bottomPort_edge : L.incidence.portEdge bottomPort = bottomEdge.1
  fixed_shape : ∀ edge : L.incidence.Edge, edge ∈ L.incidence.fixedEndEdges ↔
    edge = topEdge ∨ edge = bottomEdge.1

namespace TwoEndsData

section Leaf

variable {L : MoleculeData} (ends : TwoEndsData L)

theorem topEdge_fixed : ends.topEdge ∈ L.incidence.fixedEndEdges :=
  (ends.fixed_shape _).mpr (Or.inl rfl)

theorem bottomEdge_fixed : ends.bottomEdge.1 ∈ L.incidence.fixedEndEdges :=
  (ends.fixed_shape _).mpr (Or.inr rfl)

theorem topPort_side : L.incidence.portSide ends.topPort = .top :=
  ((L.incidence.mem_topPortsAt _ _).mp ends.topPort_mem).2

theorem bottomPort_side : L.incidence.portSide ends.bottomPort = .bottom :=
  ((L.incidence.mem_bottomPortsAt _ _).mp ends.bottomPort_mem).2

/-- A fixed end at a TOP port of the leaf is the fixed top, at `topPort`. -/
theorem fixed_top_port (lwf : L.WellFormed) (port : L.incidence.Port)
    (fixed : L.incidence.portEdge port ∈ L.incidence.fixedEndEdges)
    (top : L.incidence.portSide port = .top) : port = ends.topPort := by
  have form := (L.incidence.mem_fixedEndEdges _).mp fixed
  rcases (ends.fixed_shape _).mp fixed with same | same
  · exact L.incidence.nonemptyEnd_unique_port lwf.linePathWellFormed form rfl
      (ends.topPort_edge.trans same.symm)
  · have equal := L.incidence.nonemptyEnd_unique_port lwf.linePathWellFormed form rfl
      (ends.bottomPort_edge.trans same.symm)
    have side := ends.bottomPort_side
    rw [← equal, top] at side
    cases side

/-- A fixed end at a BOTTOM port of the leaf is the fixed bottom, at
`bottomPort`. -/
theorem fixed_bottom_port (lwf : L.WellFormed) (port : L.incidence.Port)
    (fixed : L.incidence.portEdge port ∈ L.incidence.fixedEndEdges)
    (bottom : L.incidence.portSide port = .bottom) : port = ends.bottomPort := by
  have form := (L.incidence.mem_fixedEndEdges _).mp fixed
  rcases (ends.fixed_shape _).mp fixed with same | same
  · have equal := L.incidence.nonemptyEnd_unique_port lwf.linePathWellFormed form rfl
      (ends.topPort_edge.trans same.symm)
    have side := ends.topPort_side
    rw [← equal, bottom] at side
    cases side
  · exact L.incidence.nonemptyEnd_unique_port lwf.linePathWellFormed form rfl
      (ends.bottomPort_edge.trans same.symm)

/-- The leaf bond is a parent step from `F` to `G`. -/
theorem leaf_parent : L.incidence.Parent ends.F ends.G :=
  ⟨ends.bond, ends.bondForm, ends.bondAtF, ends.bondAtG⟩

end Leaf

section Cut

variable {data : MoleculeData} {wf : data.WellFormed} {selection : Finset data.incidence.Atom}

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "bwf" => generalCutOutputData_wellFormed data wf selection false

variable (ends : TwoEndsData (generalCutOutputData data wf selection false))

include ends in
/-- Every unselected original atom is a collision atom: it is `F` or `G`. -/
theorem allC : ∀ atom : data.incidence.Atom, atom ∉ selection →
    data.incidence.atomKind atom = .C := by
  intro atom unselected
  obtain ⟨kinds, _, _, _, _⟩ :=
    RawIncidence.p1218_actual_output_literal_decoders data wf selection false
  let leafAtom := (generalCutOutputAtomEquiv data wf selection false).symm
    ⟨atom, decide_eq_false unselected⟩
  have kind := kinds leafAtom
  have read : (generalCutOutputAtomEquiv data wf selection false leafAtom).val = atom := by
    simp only [leafAtom, Equiv.apply_symm_apply]
  rw [read] at kind
  rcases ends.exhaustive leafAtom with same | same
  · rw [same, ends.kindF] at kind
    exact kind.symm
  · rw [same, ends.kindG] at kind
    exact kind.symm

/-- The leaf bond is an original parent chain from `F` to `G`. -/
theorem leaf_transGen_parent :
    Relation.TransGen data.incidence.Parent
      (generalCutOutputAtomEquiv data wf selection false ends.F).val
      (generalCutOutputAtomEquiv data wf selection false ends.G).val := by
  have leafPrecedes : (OutF).Precedes ends.G ends.F := Relation.TransGen.single ends.leaf_parent
  have wholePrecedes := ((generalCutOutputRealization data wf selection false).precedes_iff_source
    ends.G ends.F).mp leafPrecedes
  exact generalCutRaw_transGen_parent_original hp ha selection _ _ wholePrecedes

/-! ### The original ports of the two fixed ends -/

/-- The original port of the fixed top. -/
def topOriginal : data.incidence.Port :=
  (generalCutOutputPortEquiv data wf selection false ends.topPort).val

/-- The original port of the fixed bottom. -/
def bottomOriginal : data.incidence.Port :=
  (generalCutOutputPortEquiv data wf selection false ends.bottomPort).val

theorem topOriginal_unselected : data.incidence.portAtom ends.topOriginal ∉ selection :=
  of_decide_eq_false (generalCutOutputPortEquiv data wf selection false ends.topPort).property

theorem bottomOriginal_unselected : data.incidence.portAtom ends.bottomOriginal ∉ selection :=
  of_decide_eq_false (generalCutOutputPortEquiv data wf selection false ends.bottomPort).property

theorem topOriginal_side : data.incidence.portSide ends.topOriginal = .top :=
  (twoSite_output_port_side data wf selection false ends.topPort).symm.trans ends.topPort_side

theorem bottomOriginal_side : data.incidence.portSide ends.bottomOriginal = .bottom :=
  (twoSite_output_port_side data wf selection false ends.bottomPort).symm.trans
    ends.bottomPort_side

theorem topOriginal_atom : data.incidence.portAtom ends.topOriginal =
    (generalCutOutputAtomEquiv data wf selection false ends.F).val := by
  have read := twoSite_output_port_atom data wf selection false ends.topPort
  rw [((OutF).mem_topPortsAt _ _).mp ends.topPort_mem |>.1] at read
  exact read.symm

theorem bottomOriginal_atom : data.incidence.portAtom ends.bottomOriginal =
    (generalCutOutputAtomEquiv data wf selection false ends.G).val := by
  have read := twoSite_output_port_atom data wf selection false ends.bottomPort
  rw [((OutF).mem_bottomPortsAt _ _).mp ends.bottomPort_mem |>.1] at read
  exact read.symm

theorem topOriginal_fixed :
    (Whole).edgeForm ((Whole).portEdge ends.topOriginal) = .nonemptyEnd .fixed := by
  rw [topOriginal, ← twoSite_output_port_form, ends.topPort_edge]
  exact ((OutF).mem_fixedEndEdges _).mp ends.topEdge_fixed

theorem bottomOriginal_fixed :
    (Whole).edgeForm ((Whole).portEdge ends.bottomOriginal) = .nonemptyEnd .fixed := by
  rw [bottomOriginal, ← twoSite_output_port_form, ends.bottomPort_edge]
  exact ((OutF).mem_fixedEndEdges _).mp ends.bottomEdge_fixed

theorem topOriginal_affected (full : data.IsFull) :
    OriginalPortAffected hp selection ends.topOriginal :=
  twoSite_fixed_affected data wf selection full _ ends.topOriginal_fixed

theorem bottomOriginal_affected (full : data.IsFull) :
    OriginalPortAffected hp selection ends.bottomOriginal :=
  twoSite_fixed_affected data wf selection full _ ends.bottomOriginal_fixed

/-- The whole-cut fixed top is the whole-cut edge at its original port. -/
theorem topEdge_whole :
    (generalCutOutputEdgeEquiv data wf selection false ends.topEdge).val =
      (Whole).portEdge ends.topOriginal := by
  rw [← ends.topPort_edge, twoSite_output_port_edge]
  rfl

/-- The whole-cut fixed bottom is the whole-cut edge at its original port. -/
theorem bottomEdge_whole :
    (generalCutOutputEdgeEquiv data wf selection false ends.bottomEdge.1).val =
      (Whole).portEdge ends.bottomOriginal := by
  rw [← ends.bottomPort_edge, twoSite_output_port_edge]
  rfl

/-! ### The original bond `e₀` of the fixed top -/

/-- **`e₀`**: the original bond carrying the leaf's fixed top. -/
def topBond (full : data.IsFull) : data.incidence.BondEdge :=
  ⟨data.incidence.portEdge ends.topOriginal, (ends.topOriginal_affected full).1⟩

/-- The bottom port of `e₀` (at the selected atom above `F`). -/
def topLower (full : data.IsFull) : data.incidence.Port :=
  wf.linePathWellFormed.bondOrientation.portOnSide (ends.topBond full) .bottom

theorem topLower_edge (full : data.IsFull) :
    data.incidence.portEdge (ends.topLower full) = data.incidence.portEdge ends.topOriginal :=
  wf.linePathWellFormed.bondOrientation.portEdge_portOnSide _ _

theorem topLower_side (full : data.IsFull) :
    data.incidence.portSide (ends.topLower full) = .bottom :=
  wf.linePathWellFormed.bondOrientation.portSide_portOnSide _ _

theorem topLower_affected (full : data.IsFull) :
    OriginalPortAffected hp selection (ends.topLower full) :=
  twoSite_affected_of_portEdge_eq (ends.topLower_edge full) (ends.topOriginal_affected full)

/-- The bottom port of `e₀` is at a selected atom, carries a free end of the
whole cut, and that end is the whole-cut star copy of `e₀`. -/
theorem topLower_facts (full : data.IsFull) :
    data.incidence.portAtom (ends.topLower full) ∈ selection ∧
    (Whole).edgeForm ((Whole).portEdge (ends.topLower full)) = .nonemptyEnd .free ∧
    ∀ star : Definition73StarEdge data.incidence, star.val = (ends.topBond full).val →
      ((generalCutStarEdgeEquiv hp ha selection).symm star).val =
        (Whole).portEdge (ends.topLower full) := by
  obtain ⟨lower, edge, side, selected, form, label⟩ := twoSite_top_structure data wf selection
    ends.allC ends.topOriginal ends.topOriginal_unselected ends.topOriginal_side
    (ends.topOriginal_affected full)
  have same : lower = ends.topLower full :=
    data.incidence.bcb_eq_portOnSide wf.linePathWellFormed.bondOrientation (ends.topBond full) edge side
  rw [← same]
  exact ⟨selected, form, label⟩

/-- The free-output port of the bottom port of `e₀`. -/
def freePort (full : data.IsFull) : (OutT).Port :=
  (generalCutOutputPortEquiv data wf selection true).symm
    ⟨ends.topLower full, decide_eq_true (ends.topLower_facts full).1⟩

theorem freePort_read (full : data.IsFull) :
    (generalCutOutputPortEquiv data wf selection true (ends.freePort full)).val =
      ends.topLower full := by
  simp only [freePort, Equiv.apply_symm_apply]

theorem freePort_form (full : data.IsFull) :
    (OutT).edgeForm ((OutT).portEdge (ends.freePort full)) = .nonemptyEnd .free := by
  rw [twoSite_output_port_form, ends.freePort_read full]
  exact (ends.topLower_facts full).2.1

theorem freePort_side (full : data.IsFull) :
    (OutT).portSide (ends.freePort full) = .bottom := by
  rw [twoSite_output_port_side, ends.freePort_read full]
  exact ends.topLower_side full

/-- **The new bottom end of the free output**: the free copy of `e₀` at its
bottom port. -/
def freeBottom (full : data.IsFull) : (OutT).BottomEnd :=
  ⟨(OutT).portEdge (ends.freePort full),
    ((OutT).isBottomEnd_iff _).mpr
      ⟨((OutT).mem_endEdges _).mpr (Or.inl (ends.freePort_form full)),
        Or.inr ⟨ends.freePort full, ((OutT).mem_portsOfEdge _ _).mpr rfl,
          ends.freePort_side full⟩⟩⟩

theorem freeBottom_val (full : data.IsFull) :
    (ends.freeBottom full).1 = (OutT).portEdge (ends.freePort full) := rfl

theorem freeBottom_whole (full : data.IsFull) :
    (generalCutOutputEdgeEquiv data wf selection true (ends.freeBottom full).1).val =
      (Whole).portEdge (ends.topLower full) := by
  rw [freeBottom_val, twoSite_output_port_edge, ends.freePort_read full]

/-! ### The original bond `e₁` of the fixed bottom -/

/-- **`e₁`**: the original bond carrying the leaf's fixed bottom. -/
def bottomBond (full : data.IsFull) : data.incidence.BondEdge :=
  ⟨data.incidence.portEdge ends.bottomOriginal, (ends.bottomOriginal_affected full).1⟩

/-- The top port of `e₁` (at the selected atom below `G`). -/
def bottomUpper (full : data.IsFull) : data.incidence.Port :=
  wf.linePathWellFormed.bondOrientation.portOnSide (ends.bottomBond full) .top

theorem bottomUpper_edge (full : data.IsFull) :
    data.incidence.portEdge (ends.bottomUpper full) =
      data.incidence.portEdge ends.bottomOriginal :=
  wf.linePathWellFormed.bondOrientation.portEdge_portOnSide _ _

theorem bottomUpper_side (full : data.IsFull) :
    data.incidence.portSide (ends.bottomUpper full) = .top :=
  wf.linePathWellFormed.bondOrientation.portSide_portOnSide _ _

theorem bottomUpper_affected (full : data.IsFull) :
    OriginalPortAffected hp selection (ends.bottomUpper full) :=
  twoSite_affected_of_portEdge_eq (ends.bottomUpper_edge full) (ends.bottomOriginal_affected full)

/-- The top port of `e₁` is at a selected atom and carries the whole-cut star
copy of `e₁`. -/
theorem bottomUpper_facts (full : data.IsFull) :
    data.incidence.portAtom (ends.bottomUpper full) ∈ selection ∧
    ∀ star : Definition73StarEdge data.incidence, star.val = (ends.bottomBond full).val →
      ((generalCutStarEdgeEquiv hp ha selection).symm star).val =
        (Whole).portEdge (ends.bottomUpper full) := by
  obtain ⟨upper, edge, side, selected, label⟩ := twoSite_bottom_structure data wf selection
    ends.allC ends.bottomOriginal ends.bottomOriginal_unselected ends.bottomOriginal_side
    (ends.bottomOriginal_affected full)
  have same : upper = ends.bottomUpper full :=
    data.incidence.bcb_eq_portOnSide wf.linePathWellFormed.bondOrientation (ends.bottomBond full) edge side
  rw [← same]
  exact ⟨selected, label⟩

/-- The free-output port of the top port of `e₁`. -/
def upperPort (full : data.IsFull) : (OutT).Port :=
  (generalCutOutputPortEquiv data wf selection true).symm
    ⟨ends.bottomUpper full, decide_eq_true (ends.bottomUpper_facts full).1⟩

theorem upperPort_read (full : data.IsFull) :
    (generalCutOutputPortEquiv data wf selection true (ends.upperPort full)).val =
      ends.bottomUpper full := by
  simp only [upperPort, Equiv.apply_symm_apply]

theorem upperPort_side (full : data.IsFull) :
    (OutT).portSide (ends.upperPort full) = .top := by
  rw [twoSite_output_port_side, ends.upperPort_read full]
  exact ends.bottomUpper_side full

/-- **`eA`**: the free-output edge at the top port of `e₁`. -/
def upperEdge (full : data.IsFull) : (OutT).Edge :=
  (OutT).portEdge (ends.upperPort full)

theorem upperEdge_whole (full : data.IsFull) :
    (generalCutOutputEdgeEquiv data wf selection true (ends.upperEdge full)).val =
      (Whole).portEdge (ends.bottomUpper full) := by
  rw [upperEdge, twoSite_output_port_edge, ends.upperPort_read full]

/-! ### New and inherited bottom ends -/

/-- The free bottom end is NEW: it is an affected cut edge, never a retained
original bottom end. -/
theorem freeBottom_new (full : data.IsFull) (original : data.incidence.BottomEnd) :
    generalCutOutputBottomEndDecoder data wf selection true (ends.freeBottom full) ≠
      generalCutBottomEndEmbedding hp ha selection original := by
  intro same
  have edges := congrArg Subtype.val same
  rw [generalCutOutputBottomEndDecoder_edge, ends.freeBottom_whole full,
    generalCutBottomEndEmbedding_edge] at edges
  change (generalCutRaw hp ha selection).portEdge (ends.topLower full) =
    generalCutEdgeNaming hp ha selection (Sum.inl _) at edges
  have sameEdge := (generalCutRaw_untouched_fiber hp ha selection _ (ends.topLower full)).mp edges
  have affected : OriginalEdgeAffected hp selection
      (data.incidence.portEdge (ends.topLower full)) := ends.topLower_affected full
  rw [sameEdge] at affected
  exact (generalCutEndUntouched hp selection _).property affected

/-- Every free-output bottom end other than `freeBottom` is an inherited
original bottom end. -/
theorem free_inherited (full : data.IsFull) (edge : (OutT).BottomEnd)
    (different : edge ≠ ends.freeBottom full) :
    ∃ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection true edge =
        generalCutBottomEndEmbedding hp ha selection original := by
  have decodedEdge := generalCutOutputBottomEndDecoder_edge data wf selection true edge
  have bottom : (Whole).IsBottomEnd (generalCutOutputEdgeEquiv data wf selection true edge.1).val := by
    rw [← decodedEdge]
    exact (generalCutOutputBottomEndDecoder data wf selection true edge).property
  have free : GeneralCutEdgeFree data wf selection
      (generalCutOutputEdgeEquiv data wf selection true edge.1).val :=
    of_decide_eq_true (generalCutOutputEdgeEquiv data wf selection true edge.1).property
  obtain ⟨named, namedEq⟩ := (generalCutEdgeNaming hp ha selection).surjective
    (generalCutOutputEdgeEquiv data wf selection true edge.1).val
  rcases named with untouched | ⟨edgeClass, localEdge⟩
  · rw [← namedEq] at bottom
    obtain ⟨original, read⟩ := twoSite_untouched_bottom data wf selection untouched bottom
    exact ⟨original, Subtype.ext (decodedEdge.trans (namedEq.symm.trans read.symm))⟩
  · exfalso
    apply different
    obtain ⟨endMember, empty | ⟨port, member, portBottom⟩⟩ := ((Whole).isBottomEnd_iff _).mp bottom
    · rw [← namedEq] at empty
      exact (generalCutRaw_affected_not_empty hp ha selection edgeClass localEdge empty).elim
    · have incident := ((Whole).mem_portsOfEdge _ port).mp member
      have selected := (generalCutEdgeFree_iff_of_port data wf selection _ port incident).mp free
      obtain ⟨localPort, samePort, _⟩ :=
        (generalCutRaw_affected_fiber hp ha selection edgeClass localEdge port).mp
          (incident.trans namedEq.symm)
      have affected : OriginalPortAffected hp selection port := by
        rw [← samePort]
        exact originalPortAffected_of_block hp selection ⟨edgeClass, localPort⟩
      change data.incidence.portSide port = .bottom at portBottom
      let actualBond : data.incidence.BondEdge := ⟨data.incidence.portEdge port, affected.1⟩
      let other := wf.linePathWellFormed.bondOrientation.portOnSide actualBond .top
      have otherSide : data.incidence.portSide other = .top :=
        wf.linePathWellFormed.bondOrientation.portSide_portOnSide actualBond .top
      have otherEdge : data.incidence.portEdge other = data.incidence.portEdge port :=
        wf.linePathWellFormed.bondOrientation.portEdge_portOnSide actualBond .top
      have otherUnselected : data.incidence.portAtom other ∉ selection := by
        intro otherSelected
        have sameCut := twoSite_selected_same_cut hp ha selection port other portBottom otherSide
          selected otherSelected otherEdge.symm
        have cutBond : (Whole).edgeForm
            (generalCutOutputEdgeEquiv data wf selection true edge.1).val = .bond :=
          (generalCutData_wellFormed data wf selection).linePathWellFormed.edgeForm_eq_bond_of_bottom_top_incidence
            (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, portBottom, incident⟩)
            (((Whole).edgeAtAtomOnSide_iff _ _ _).mpr
              ⟨other, rfl, otherSide, sameCut.symm.trans incident⟩)
        have forms := ((Whole).mem_endEdges _).mp endMember
        rw [cutBond] at forms
        simp only [reduceCtorEq, or_self] at forms
      have otherFixed := twoSite_affected_fixed data wf selection ends.allC other otherUnselected
        (twoSite_affected_of_portEdge_eq otherEdge affected)
      let leafPort := (generalCutOutputPortEquiv data wf selection false).symm
        ⟨other, decide_eq_false otherUnselected⟩
      have leafRead : (generalCutOutputPortEquiv data wf selection false leafPort).val = other := by
        simp only [leafPort, Equiv.apply_symm_apply]
      have leafFixed : (OutF).portEdge leafPort ∈ (OutF).fixedEndEdges := by
        rw [(OutF).mem_fixedEndEdges, twoSite_output_port_form, leafRead]
        exact otherFixed
      have leafSide : (OutF).portSide leafPort = .top := by
        rw [twoSite_output_port_side, leafRead]
        exact otherSide
      have isTop := ends.fixed_top_port bwf leafPort leafFixed leafSide
      have otherIsTop : other = ends.topOriginal := by
        rw [← leafRead, isTop]
        rfl
      have portIsLower : port = ends.topLower full :=
        data.incidence.bcb_eq_portOnSide wf.linePathWellFormed.bondOrientation (ends.topBond full)
          (otherEdge.symm.trans (congrArg data.incidence.portEdge otherIsTop)) portBottom
      apply Subtype.ext
      apply (generalCutOutputEdgeEquiv data wf selection true).injective
      apply Subtype.ext
      rw [ends.freeBottom_whole full, ← portIsLower]
      exact incident.symm

/-- Every leaf bottom end other than the fixed bottom is an inherited
original bottom end. -/
theorem leaf_inherited (edge : (OutF).BottomEnd) (different : edge ≠ ends.bottomEdge) :
    ∃ original : data.incidence.BottomEnd,
      generalCutOutputBottomEndDecoder data wf selection false edge =
        generalCutBottomEndEmbedding hp ha selection original := by
  have decodedEdge := generalCutOutputBottomEndDecoder_edge data wf selection false edge
  have bottom : (Whole).IsBottomEnd
      (generalCutOutputEdgeEquiv data wf selection false edge.1).val := by
    rw [← decodedEdge]
    exact (generalCutOutputBottomEndDecoder data wf selection false edge).property
  have notFree : ¬ GeneralCutEdgeFree data wf selection
      (generalCutOutputEdgeEquiv data wf selection false edge.1).val :=
    of_decide_eq_false (generalCutOutputEdgeEquiv data wf selection false edge.1).property
  obtain ⟨named, namedEq⟩ := (generalCutEdgeNaming hp ha selection).surjective
    (generalCutOutputEdgeEquiv data wf selection false edge.1).val
  rcases named with untouched | ⟨edgeClass, localEdge⟩
  · rw [← namedEq] at bottom
    obtain ⟨original, read⟩ := twoSite_untouched_bottom data wf selection untouched bottom
    exact ⟨original, Subtype.ext (decodedEdge.trans (namedEq.symm.trans read.symm))⟩
  · exfalso
    by_cases fixedForm : (Whole).edgeForm
        (generalCutOutputEdgeEquiv data wf selection false edge.1).val = .nonemptyEnd .fixed
    · have leafFixed : edge.1 ∈ (OutF).fixedEndEdges :=
        (generalCutOutputEdgeEquiv_fixed_iff data wf selection false edge.1).mpr
          (((Whole).mem_fixedEndEdges _).mpr fixedForm)
      have leafForm := ((OutF).mem_fixedEndEdges _).mp leafFixed
      rcases (ends.fixed_shape _).mp leafFixed with top | bottomSame
      · obtain ⟨_, empty | ⟨port, member, portBottom⟩⟩ := ((OutF).isBottomEnd_iff _).mp edge.2
        · rw [leafForm] at empty
          cases empty
        · have incident := ((OutF).mem_portsOfEdge _ port).mp member
          have equal := (OutF).nonemptyEnd_unique_port (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed leafForm incident
            (ends.topPort_edge.trans top.symm)
          have side := ends.topPort_side
          rw [← equal, portBottom] at side
          cases side
      · exact different (Subtype.ext bottomSame)
    · apply notFree
      rw [← namedEq]
      apply twoSite_affectedNonfixed_free data wf selection ends.allC edgeClass localEdge
      rw [namedEq]
      exact fixedForm

end Cut

end TwoEndsData

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
