module

public import Boltzmann.Molecule.Definition73EdgeTimeCells
public import Boltzmann.Molecule.Definition73AssembledInitialPiece
public import Boltzmann.Molecule.Definition73AssembledEmptyLinePiece
public import Boltzmann.Molecule.Definition73AssembledTerminalPiece
public import Boltzmann.Molecule.Definition73AssembledBondPiece

/-!
# The actual global maximal piece of every original assembled edge

Locked source: arXiv:2408.07818v3, Definition 3.1(1b)--(2),
Definitions 3.7--3.8 and Remark 7.4(1), printed pages 25--28 and 64--65.
Every original edge of a complete regular C-state determines a genuine
global maximal piece of the actual line-by-line assembly. Its particle is
the original normalized line label, its virtual phase is the original
edge phase, and its complete time carrier is the literal incidence-based
edge time cell. None of these identifications is supplied as a premise.

The three EdgeForm constructors are kept distinct from the four temporal
cases: an empty end gives univ, a bond gives Ioc, and the unique actual
port of a nonempty end determines whether its carrier is Iic or Ioi.
Both free and fixed nonempty ends are retained. Original end arities and
the unique side ports of bonds identify the actual boundary atoms.

All original atom times are explicitly assumed to lie in the closed
observation horizon; this is later discharged by the original local
domain. Time injectivity and strict parent ordering remain explicit.
Global carriers are not horizon-truncated: an initial event at zero has
its singleton incoming piece, and a terminal event at the horizon retains
its outgoing half-line through closure. This supplies each edge's piece,
not a surjectivity theorem, an edge/segment equivalence, a topological
reduction, prescribed dynamics, a physical indicator or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {M : RawIncidence}

private theorem edgeTimeCell_eq_univ_of_empty
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    {edge : M.Edge} (empty : M.edgeForm edge = .emptyEnd) :
    definition73EdgeTimeCell times edge = Set.univ := by
  ext query
  constructor
  · intro _
    exact Set.mem_univ query
  · intro _
    constructor
    · intro atom incidence
      exact False.elim (hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom .top incidence)
    · intro atom incidence
      exact False.elim (hpath.not_edgeAtAtomOnSide_of_emptyEnd empty atom .bottom incidence)

private theorem edgeTimeCell_eq_Iic_of_bottom
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    {edge : M.Edge} {atom : M.Atom} (hend : M.IsBottomEnd edge)
    (nonempty : M.edgeForm edge ≠ .emptyEnd)
    (incidence : M.EdgeAtAtomOnSide atom .bottom edge) (hzero : 0 ≤ times atom) :
    definition73EdgeTimeCell times edge = Iic (⟨times atom, hzero⟩ : ℝ≥0) := by
  ext query
  constructor
  · intro cell
    exact cell.2 atom incidence
  · intro before
    change (query : ℝ) ≤ times atom at before
    constructor
    · intro other otherIncidence
      exact False.elim (hpath.not_edgeAtAtomOnSide_top_of_bottomEnd
        hend nonempty other otherIncidence)
    · intro other otherIncidence
      have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherIncidence incidence
      simpa only [equal] using before

private theorem edgeTimeCell_eq_Ioi_of_top
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    {edge : M.Edge} {atom : M.Atom} (hend : M.IsTopEnd edge)
    (nonempty : M.edgeForm edge ≠ .emptyEnd)
    (incidence : M.EdgeAtAtomOnSide atom .top edge) (hzero : 0 ≤ times atom) :
    definition73EdgeTimeCell times edge = Ioi (⟨times atom, hzero⟩ : ℝ≥0) := by
  ext query
  constructor
  · intro cell
    exact cell.1 atom incidence
  · intro after
    change times atom < (query : ℝ) at after
    constructor
    · intro other otherIncidence
      have equal := hpath.eq_atom_of_edgeAtAtomOnSide otherIncidence incidence
      simpa only [equal] using after
    · intro other otherIncidence
      exact False.elim (hpath.not_edgeAtAtomOnSide_bottom_of_topEnd
        hend nonempty other otherIncidence)

private theorem edgeTimeCell_eq_Ioc_of_bond
    (hpath : M.LinePathWellFormed) (times : Definition73RealAtomTimes M)
    {edge : M.Edge} {parent child : M.Atom} (bond : M.ParentVia edge parent child)
    (hchild : 0 ≤ times child) (hparent : 0 ≤ times parent) :
    definition73EdgeTimeCell times edge =
      Ioc (⟨times child, hchild⟩ : ℝ≥0) (⟨times parent, hparent⟩ : ℝ≥0) := by
  ext query
  constructor
  · intro cell
    exact ⟨cell.1 child bond.2.2, cell.2 parent bond.2.1⟩
  · intro between
    change times child < (query : ℝ) ∧ (query : ℝ) ≤ times parent at between
    constructor
    · intro atom incidence
      have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence bond.2.2
      simpa only [equal] using between.1
    · intro atom incidence
      have equal := hpath.eq_atom_of_edgeAtAtomOnSide incidence bond.2.1
      simpa only [equal] using between.2

namespace RawIncidence.LinePathWellFormed

/-- Every original edge has a unique genuine global maximal assembled
piece with its exact original particle, incidence time cell and virtual
phase. All four temporal cases and both nonempty end statuses remain. -/
theorem existsUnique_definition73AssembledEdgePiece
    {d : ℕ} (hpath : M.LinePathWellFormed) (labels : NormalizedLineLabeling M)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hC : M.IsCMolecule)
    (hregular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (horder : ∀ parent child, M.Parent parent child → state.2 child < state.2 parent)
    (hinjective : Function.Injective state.2) (horizon : ℝ≥0)
    (htimes : ∀ atom, 0 ≤ state.2 atom ∧ state.2 atom ≤ (horizon : ℝ)) (edge : M.Edge) :
    ∃! piece : MaximalTrajectoryLinearPiece
        (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon,
      piece.1.particle = labels (M.lineOfEdge edge) ∧
        piece.1.times = definition73EdgeTimeCell state.2 edge ∧
          piece.1.virtualPhase = state.1 edge := by
  suffices existence : ∃ piece : MaximalTrajectoryLinearPiece
      (hpath.definition73AssembledTrajectory labels state.1 state.2) horizon,
      piece.1.particle = labels (M.lineOfEdge edge) ∧
        piece.1.times = definition73EdgeTimeCell state.2 edge ∧
          piece.1.virtualPhase = state.1 edge by
    obtain ⟨piece, properties⟩ := existence
    refine ⟨piece, properties, ?_⟩
    intro other otherProperties
    apply Subtype.ext
    exact TrajectoryLinearPiece.ext (otherProperties.1.trans properties.1.symm)
      (otherProperties.2.1.trans properties.2.1.symm)
  cases form : M.edgeForm edge with
  | emptyEnd =>
      have bottom : M.IsBottomEnd edge := M.isBottomEnd_of_emptyEnd form
      have bottomEq : (hpath.lineEnds.bottomEndOf (M.lineOfEdge edge)).1 = edge :=
        congrArg (fun value : M.BottomEnd ↦ value.1)
          (hpath.lineEnds.bottomEndOf_lineOfEdge ⟨edge, bottom⟩)
      have bottomEmpty :
          M.edgeForm (hpath.lineEnds.bottomEndOf (M.lineOfEdge edge)).1 = .emptyEnd := by
        rw [bottomEq]
        exact form
      obtain ⟨piece, particle, carrier, phase, _⟩ :=
        hpath.exists_unique_maximalPiece_definition73AssembledTrajectory_of_empty
          labels state.1 state.2 (M.lineOfEdge edge) bottomEmpty horizon
      refine ⟨piece, particle, carrier.trans (edgeTimeCell_eq_univ_of_empty hpath state.2 form).symm,
        phase.trans ?_⟩
      exact congrArg state.1 bottomEq
  | bond =>
      let bondEdge : M.BondEdge := ⟨edge, form⟩
      let parent := hpath.bondOrientation.parentAtom bondEdge
      let child := hpath.bondOrientation.childAtom bondEdge
      have bond : M.ParentVia edge parent child :=
        hpath.bondOrientation.parentVia_endpoints bondEdge
      obtain ⟨piece, properties, _⟩ := hpath.existsUnique_definition73AssembledBondPiece
        labels hepsilon state hinjective horder bond (presentations child) (presentations parent)
        (hC child) (hC parent) (hregular child) (hregular parent)
        (htimes child).1 horizon (htimes child).2
      refine ⟨piece, properties.1, properties.2.1.trans ?_, properties.2.2⟩
      exact (edgeTimeCell_eq_Ioc_of_bond hpath state.2 bond
        (htimes child).1 (htimes parent).1).symm
  | nonemptyEnd status =>
      have nonempty : M.edgeForm edge ≠ .emptyEnd := by
        intro equal
        rw [form] at equal
        cases equal
      obtain ⟨port, ports⟩ := Finset.card_eq_one.mp (hpath.nonemptyEndArity edge status form)
      have member : port ∈ M.portsOfEdge edge := by rw [ports]; exact Finset.mem_singleton_self port
      have portEdge : M.portEdge port = edge := (M.mem_portsOfEdge edge port).mp member
      have endMember : edge ∈ M.endEdges := by cases status <;> simp [form]
      cases side : M.portSide port with
      | bottom =>
          have bottom : M.IsBottomEnd edge :=
            (M.isBottomEnd_iff edge).mpr ⟨endMember, Or.inr ⟨port, member, side⟩⟩
          have incidence : M.EdgeAtAtomOnSide (M.portAtom port) .bottom edge :=
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, portEdge⟩
          have bottomEq : (hpath.lineEnds.bottomEndOf (M.lineOfEdge edge)).1 = edge :=
            congrArg (fun value : M.BottomEnd ↦ value.1)
              (hpath.lineEnds.bottomEndOf_lineOfEdge ⟨edge, bottom⟩)
          have boundaryIncidence : M.EdgeAtAtomOnSide (M.portAtom port) .bottom
              (hpath.lineEnds.bottomEndOf (M.lineOfEdge edge)).1 := by
            simpa only [bottomEq] using incidence
          obtain ⟨piece, properties, _⟩ := hpath.existsUnique_definition73AssembledInitialPiece
            labels hepsilon state hinjective horder (M.lineOfEdge edge) boundaryIncidence
            (presentations (M.portAtom port)) (hC _) (hregular _) (htimes _).1 horizon
          refine ⟨piece, properties.1, properties.2.1.trans ?_, properties.2.2.trans ?_⟩
          · exact (edgeTimeCell_eq_Iic_of_bottom hpath state.2 bottom nonempty
              incidence (htimes _).1).symm
          · exact congrArg state.1 bottomEq
      | top =>
          have top : M.IsTopEnd edge :=
            (M.isTopEnd_iff edge).mpr ⟨endMember, Or.inr ⟨port, member, side⟩⟩
          have incidence : M.EdgeAtAtomOnSide (M.portAtom port) .top edge :=
            (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, side, portEdge⟩
          have topEq : (hpath.lineEnds.topEndOf (M.lineOfEdge edge)).1 = edge :=
            congrArg (fun value : M.TopEnd ↦ value.1)
              (hpath.lineEnds.topEndOf_lineOfEdge ⟨edge, top⟩)
          have boundaryIncidence : M.EdgeAtAtomOnSide (M.portAtom port) .top
              (hpath.lineEnds.topEndOf (M.lineOfEdge edge)).1 := by
            simpa only [topEq] using incidence
          obtain ⟨piece, properties, _⟩ := hpath.existsUnique_definition73AssembledTerminalPiece
            labels hepsilon state hinjective horder (M.lineOfEdge edge) boundaryIncidence
            (presentations (M.portAtom port)) (hC _) (hregular _) (htimes _).1 horizon (htimes _).2
          refine ⟨piece, properties.1, properties.2.1.trans ?_, properties.2.2.trans ?_⟩
          · exact (edgeTimeCell_eq_Ioi_of_top hpath state.2 top nonempty
              incidence (htimes _).1).symm
          · exact congrArg state.1 topEq

end RawIncidence.LinePathWellFormed

end

end Boltzmann.Molecule
