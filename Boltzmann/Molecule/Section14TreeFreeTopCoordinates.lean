module

public import Boltzmann.Molecule.Section14TreeTopFreePort
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration

/-!
# Equation (14.7): all actual free tops indexed by original tree atoms

The proved free-port supply gives an injection from atoms to original
complementary top lines. Exactly one original top is fixed, while the
original tree count is lineCount = atomCount + 1. Finite cardinality then
proves bijectivity: no free or empty top coordinate is omitted. The actual
native complementary phase volume becomes one phase coordinate per atom,
with coefficient one. No source measure or kernel is replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration

noncomputable section

private theorem top_of_port (M : RawIncidence) {current : M.Atom} {port : M.Port}
    (top : port ∈ M.topPortsAt current) {status : EndStatus}
    (form : M.edgeForm (M.portEdge port) = .nonemptyEnd status) :
    M.IsTopEnd (M.portEdge port) := by
  apply (M.isTopEnd_iff _).mpr
  refine ⟨?_, Or.inr ⟨port, by simp, ((M.mem_topPortsAt current port).mp top).2⟩⟩
  apply (M.mem_endEdges _).mpr
  cases status with
  | free => exact Or.inl form
  | fixed => exact Or.inr (Or.inl form)

private def portAt (M : RawIncidence)
    (supply : ∀ atom : M.Atom,
      ∃ port ∈ M.topPortsAt atom, M.edgeForm (M.portEdge port) = .nonemptyEnd .free)
    (atom : M.Atom) : M.Port := Classical.choose (supply atom)

private def endAt (M : RawIncidence)
    (supply : ∀ atom : M.Atom,
      ∃ port ∈ M.topPortsAt atom, M.edgeForm (M.portEdge port) = .nonemptyEnd .free)
    (atom : M.Atom) : M.TopEnd :=
  ⟨M.portEdge (portAt M supply atom),
    top_of_port M (Classical.choose_spec (supply atom)).1 (Classical.choose_spec (supply atom)).2⟩

private def lineAt (M : RawIncidence) (path : M.LinePathWellFormed)
    (supply : ∀ atom : M.Atom,
      ∃ port ∈ M.topPortsAt atom, M.edgeForm (M.portEdge port) = .nonemptyEnd .free)
    (atom : M.Atom) : ComplementTopLine path :=
  ⟨M.lineOfEdge (endAt M supply atom).1, by
    rw [path.lineEnds.topEndOf_lineOfEdge]
    intro fixed
    have form := (M.mem_fixedEndEdges _).mp fixed
    have free := (Classical.choose_spec (supply atom)).2
    change M.edgeForm (M.portEdge (Classical.choose (supply atom))) = .nonemptyEnd .fixed at form
    rw [free] at form
    cases form⟩

private theorem lineAt_injective (M : RawIncidence) (path : M.LinePathWellFormed)
    (supply : ∀ atom : M.Atom,
      ∃ port ∈ M.topPortsAt atom, M.edgeForm (M.portEdge port) = .nonemptyEnd .free) :
    Function.Injective (lineAt M path supply) := by
  intro first second equal
  have owners := congrArg Subtype.val equal
  have ends : endAt M supply first = endAt M supply second :=
    path.lineEnds.lineEquivTopEnd.symm.injective owners
  have edges := congrArg Subtype.val ends
  have firstSpec := (Classical.choose_spec (supply first)).1
  have secondSpec := (Classical.choose_spec (supply second)).1
  have ports := path.eq_port_of_same_edge_on_side edges
    ((M.mem_topPortsAt first _).mp firstSpec).2 ((M.mem_topPortsAt second _).mp secondSpec).2
  exact ((M.mem_topPortsAt first _).mp firstSpec).1.symm.trans
    ((congrArg M.portAtom ports).trans ((M.mem_topPortsAt second _).mp secondSpec).1)

private theorem complement_card (M : RawIncidence) (path : M.LinePathWellFormed)
    (root : M.Atom) (rootPort : M.Port) (rootTop : rootPort ∈ M.topPortsAt root)
    (rootFixed : M.edgeForm (M.portEdge rootPort) = .nonemptyEnd .fixed)
    (uniqueFixed : ∀ edge : M.Edge,
      M.edgeForm edge = .nonemptyEnd .fixed → edge = M.portEdge rootPort)
    (lineCount : M.lineCount = M.atomCount + 1) :
    Fintype.card (ComplementTopLine path) = Fintype.card M.Atom := by
  let rootEnd : M.TopEnd := ⟨M.portEdge rootPort, top_of_port M rootTop rootFixed⟩
  letI : Unique (FixedTopEdge M) :=
    { default := ⟨rootEnd, (M.mem_fixedEndEdges _).mpr rootFixed⟩
      uniq := by
        intro edge
        apply Subtype.ext
        apply Subtype.ext
        exact uniqueFixed edge.1.1 ((M.mem_fixedEndEdges _).mp edge.2) }
  have fixedCard : Fintype.card (FixedTopLine path) = 1 :=
    (Fintype.card_congr (fixedTopLineEquiv path)).trans Fintype.card_unique
  have partition := Fintype.card_subtype_compl
    (fun line : M.Line => (path.lineEnds.topEndOf line).1 ∈ M.fixedEndEdges)
  change Fintype.card (ComplementTopLine path) =
    Fintype.card M.Line - Fintype.card (FixedTopLine path) at partition
  rw [partition, fixedCard, Identity.card, Identity.card, lineCount]
  omega

private def coordinates (M : RawIncidence) (path : M.LinePathWellFormed)
    (supply : ∀ atom : M.Atom,
      ∃ port ∈ M.topPortsAt atom, M.edgeForm (M.portEdge port) = .nonemptyEnd .free)
    (root : M.Atom) (rootPort : M.Port) (rootTop : rootPort ∈ M.topPortsAt root)
    (rootFixed : M.edgeForm (M.portEdge rootPort) = .nonemptyEnd .fixed)
    (uniqueFixed : ∀ edge : M.Edge,
      M.edgeForm edge = .nonemptyEnd .fixed → edge = M.portEdge rootPort)
    (lineCount : M.lineCount = M.atomCount + 1) : M.Atom ≃ ComplementTopLine path :=
  Equiv.ofBijective (lineAt M path supply)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨lineAt_injective M path supply,
        (complement_card M path root rootPort rootTop rootFixed uniqueFixed lineCount).symm⟩)

namespace RawIncidence

variable (M : RawIncidence) (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (forest : M.NoBondCycle)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    (rootPort : M.Port) (rootTop : rootPort ∈ M.topPortsAt root)
    (rootFixed : M.edgeForm (M.portEdge rootPort) = .nonemptyEnd .fixed)
    (uniqueFixed : ∀ edge : M.Edge,
      M.edgeForm edge = .nonemptyEnd .fixed → edge = M.portEdge rootPort)
    (lineCount : M.lineCount = M.atomCount + 1)

/-- Every original atom supplies exactly one coordinate of the existing
complementary-top carrier; all of that carrier is included. -/
def section14TreeFreeTopLineEquiv : M.Atom ≃ ComplementTopLine path :=
  coordinates M path (M.section14_tree_exists_free_top_port path acyclic forest presentations
    root allDescendants rootPort rootTop uniqueFixed) root rootPort rootTop rootFixed uniqueFixed lineCount

/-- The indexed top coordinate is incident to the actual indexing atom,
not merely in bijection with a set of the right cardinality. -/
theorem section14TreeFreeTopLineEquiv_top_at_atom (atom : M.Atom) :
    M.EdgeAtAtomOnSide atom .top
      (path.lineEnds.topEndOf
        ((M.section14TreeFreeTopLineEquiv path acyclic forest presentations root allDescendants
          rootPort rootTop rootFixed uniqueFixed lineCount) atom).1).1 := by
  let supply := M.section14_tree_exists_free_top_port path acyclic forest presentations
    root allDescendants rootPort rootTop uniqueFixed
  change M.EdgeAtAtomOnSide atom .top
    (path.lineEnds.topEndOf (M.lineOfEdge (endAt M supply atom).1)).1
  rw [path.lineEnds.topEndOf_lineOfEdge]
  exact ⟨portAt M supply atom, (Classical.choose_spec (supply atom)).1, rfl⟩

/-- The paper's one-free-top phase tuple is a measurable chart of the
existing complementary top variables. -/
def section14TreeFreeTopPhaseEquiv (d : ℕ) :
    (M.Atom → PhasePoint d) ≃ᵐ ComplementTopPhase d path :=
  MeasurableEquiv.piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d)
    (M.section14TreeFreeTopLineEquiv path acyclic forest presentations root allDescendants
      rootPort rootTop rootFixed uniqueFixed lineCount)

/-- Native phase volume transforms with coefficient one; the original
fixed top is excluded and every other actual top is integrated once. -/
theorem measurePreserving_section14TreeFreeTopPhaseEquiv (d : ℕ) :
    MeasurePreserving
      (M.section14TreeFreeTopPhaseEquiv path acyclic forest presentations root allDescendants
        rootPort rootTop rootFixed uniqueFixed lineCount d)
      (volume : Measure (M.Atom → PhasePoint d)) (volume : Measure (ComplementTopPhase d path)) :=
  volume_measurePreserving_piCongrLeft (fun _ : ComplementTopLine path => PhasePoint d)
    (M.section14TreeFreeTopLineEquiv path acyclic forest presentations root allDescendants
      rootPort rootTop rootFixed uniqueFixed lineCount)

end RawIncidence

end

end Boltzmann.Molecule
