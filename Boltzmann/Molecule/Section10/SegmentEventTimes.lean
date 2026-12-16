module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.LayerTraversalIntervals
public import Boltzmann.Molecule.Cutting.CutRegular

/-!
# Event times on an actual particle line

The strict parent-time law makes the event clock injective on each original
particle line, and hence on the atoms of every original maximal ov-segment.
This is the time-order input for Proposition 10.4(2). It does not assume
global event-time injectivity or exclude simultaneous events on disjoint
lines. All atom and segment identities remain the original ones.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

private theorem clock_injOn_walk {M : RawIncidence} {T : Type*} [LinearOrder T]
    (clock : M.Atom → T)
    (ordered : ∀ {parent child}, M.Parent parent child → clock child < clock parent)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) :
    Set.InjOn clock {a | a ∈ walk.atoms} := by
  have pairwise : walk.atoms.Pairwise (fun a b => clock a < clock b) := by
    rw [← List.pairwise_map]
    apply List.isChain_iff_pairwise.mp
    exact List.isChain_map_of_isChain clock
      (fun _ _ parent => ordered parent) walk.atoms_isChain_child
  intro a ha b hb equal
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hb
  rcases lt_trichotomy i j with less | same | greater
  · have strict := pairwise.rel_get_of_lt less
    rw [hi, hj, equal] at strict
    exact (lt_irrefl _ strict).elim
  · exact hi.symm.trans ((congrArg walk.atoms.get same).trans hj)
  · have strict := pairwise.rel_get_of_lt greater
    rw [hi, hj, equal] at strict
    exact (lt_irrefl _ strict).elim

/-- Strict parent order gives injectivity of the event clock on one literal
particle line. Distinct lines may still have simultaneous events. -/
theorem clock_injOn_atomOnLine (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {T : Type*} [LinearOrder T] (clock : M.Atom → T)
    (ordered : ∀ {parent child}, M.Parent parent child → clock child < clock parent)
    (line : M.Line) : Set.InjOn clock {a | M.AtomOnLine a line} := by
  intro a ha b hb equal
  obtain ⟨p, hpa, hpl⟩ := ha
  have hpinc : M.EdgeAtAtomOnSide a (M.portSide p) (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpa, rfl, rfl⟩
  have hbottom : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    have member : M.portEdge p ∈ M.edgesOfLine line := (M.mem_edgesOfLine _ _).mpr hpl
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line empty] at member
    have edgeEq : M.portEdge p = (hpath.lineEnds.bottomEndOf line).1 := by simpa using member
    rw [edgeEq] at hpinc
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd empty a (M.portSide p) hpinc
  obtain ⟨htop, start, walk, _, nodup, edges⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line hbottom
  have inWalk : ∀ c, M.AtomOnLine c line → c ∈ walk.atoms := by
    intro c hc
    obtain ⟨q, hqa, hql⟩ := hc
    have qinc : M.EdgeAtAtomOnSide c (M.portSide q) (M.portEdge q) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqa, rfl, rfl⟩
    cases side : M.portSide q with
    | bottom =>
        rw [side] at qinc
        obtain ⟨upper, serial⟩ := M.exists_serialAt_upper hpath qinc
        exact walk.atom_mem_atoms_of_mem_transitions
          (hpath.mem_transitions_of_serialAt line hbottom htop walk nodup edges
            hql (serial.2.2.symm.trans hql) serial)
    | top =>
        rw [side] at qinc
        obtain ⟨lower, serial⟩ := M.exists_serialAt_lower hpath qinc
        exact walk.atom_mem_atoms_of_mem_transitions
          (hpath.mem_transitions_of_serialAt line hbottom htop walk nodup edges
            (serial.2.2.trans hql) hql serial)
  exact clock_injOn_walk clock ordered walk (inWalk a ⟨p, hpa, hpl⟩) (inWalk b hb) equal

/-- Event-clock injectivity on the actual incident atom set of a maximal
ov-segment follows from its single particle-line owner. -/
theorem clock_injOn_segmentAtoms (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {T : Type*} [LinearOrder T] (clock : M.Atom → T)
    (ordered : ∀ {parent child}, M.Parent parent child → clock child < clock parent)
    (edge : M.Edge) : Set.InjOn clock {a | a ∈ M.segmentAtoms edge} := by
  apply (M.clock_injOn_atomOnLine hpath clock ordered (M.lineOfEdge edge)).mono
  intro a ha
  obtain ⟨p, atomEq, same⟩ := (M.mem_segmentAtoms _ _).mp ha
  exact ⟨p, atomEq, (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.TopologicalReduction

/-- A genuine Definition-3.8 reduction already separates the event times
of distinct atoms on any one maximal ov-segment. -/
theorem eventTime_injOn_segmentAtoms {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : Boltzmann.HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : TopologicalReduction data epsilon gamma tau)
    (edge : data.incidence.Edge) :
    Set.InjOn reduction.events.eventTime {a | a ∈ data.incidence.segmentAtoms edge} :=
  data.incidence.clock_injOn_segmentAtoms reduction.moleculeWellFormed.linePathWellFormed
    reduction.events.eventTime reduction.parent_time_order edge

end Boltzmann.Molecule.TopologicalReduction

namespace Boltzmann.Molecule.AssociatedTopologicalReduction

/-- The local associated clock is injective on each original maximal
ov-segment, by its own strict parent-time field. -/
theorem eventTime_injOn_segmentAtoms {d N : ℕ} {data : MoleculeData}
    {epsilon : ℝ} {gamma : Boltzmann.HardSphere.RawTrajectory d N} {tau : ℝ≥0}
    (reduction : AssociatedTopologicalReduction data epsilon gamma tau)
    (edge : data.incidence.Edge) :
    Set.InjOn reduction.events.eventTime {a | a ∈ data.incidence.segmentAtoms edge} :=
  data.incidence.clock_injOn_segmentAtoms reduction.moleculeWellFormed.linePathWellFormed
    reduction.events.eventTime reduction.parent_time_order edge

end Boltzmann.Molecule.AssociatedTopologicalReduction
