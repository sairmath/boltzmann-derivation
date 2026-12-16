module

public import Boltzmann.Molecule.Section14RootSegmentDownBoundary
public import Boltzmann.Molecule.Cutting.PieceShape

/-!
# No repeated segment intersections after root regularization

The actual split projects every output serial step to its original step.
At a common atom, two output fragments of one original segment coincide:
same-side ports are unique, and opposite-side ports are the unchanged
O-serial pair. Thus original Proposition 10.4(2) passes to the literal
Point 4 output, including mixed C/O molecules.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14RootSegment
open Classical RetainedFixedTopDisintegration
noncomputable section

variable {M : RawIncidence} (root : FixedTopEdge M)

private abbrev oldEdge (edge : (incidence root).Edge) : M.Edge :=
  originalEdge root ((edgeNaming root).symm edge)

private theorem oldEdge_port (port : M.Port) :
    oldEdge root ((incidence root).portEdge port) = M.portEdge port := by
  change originalEdge root ((edgeNaming root).symm (edgeNaming root (portTarget root port))) = _
  rw [Equiv.symm_apply_apply, originalEdge_portTarget]

private theorem serial_original {atom : M.Atom} {first second : (incidence root).Edge}
    (serial : (incidence root).SerialAt atom first second) :
    M.SerialAt atom (oldEdge root first) (oldEdge root second) := by
  have rawSerial := ((raw root).toyCutReline_serialAt atom first second).mp serial
  have project (side : Side) (edge : (incidence root).Edge)
      (atSide : (raw root).EdgeAtAtomOnSide atom side edge) :
      M.EdgeAtAtomOnSide atom side (oldEdge root edge) := by
    obtain ⟨port, pa, ps, pe⟩ := ((raw root).edgeAtAtomOnSide_iff _ _ _).mp atSide
    refine (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, pa, ps, ?_⟩
    exact (oldEdge_port root port).symm.trans (congrArg (oldEdge root) pe)
  exact ⟨project .bottom first rawSerial.1, project .top second rawSerial.2.1, rawSerial.2.2⟩

private theorem segment_original {first second : (incidence root).Edge}
    (same : (incidence root).SameMaximalOvSegment first second) :
    M.SameMaximalOvSegment (oldEdge root first) (oldEdge root second) := by
  induction same with
  | refl => exact M.sameMaximalOvSegment_refl _
  | tail before adjacent ih =>
      apply M.sameMaximalOvSegment_trans ih
      apply M.sameMaximalOvSegment_of_oSerialAdjacent
      rcases adjacent with ⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩
      · exact Or.inl ⟨atom, kind, serial_original root serial⟩
      · exact Or.inr ⟨atom, kind, serial_original root serial⟩

/-- Two ports on one actual output segment lie on the same original
segment. Expose the existing projection for the Choice 2 remaining-state
consumer, preserving the literal original port identities. -/
theorem incidence_port_same_segment_original (p q : M.Port)
    (same : (incidence root).SameMaximalOvSegment
      ((incidence root).portEdge p) ((incidence root).portEdge q)) :
    M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
  have original := segment_original root same
  rwa [oldEdge_port, oldEdge_port] at original

private theorem ports_same_segment (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (p q : M.Port) (atom : M.portAtom p = M.portAtom q)
    (same : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) :
    (incidence root).SameMaximalOvSegment
      ((incidence root).portEdge p) ((incidence root).portEdge q) := by
  have line := M.lineOfEdge_eq_of_sameMaximalOvSegment same
  have lift (p q : M.Port) (atom : M.portAtom p = M.portAtom q)
      (bottom : M.portSide p = .bottom) (top : M.portSide q = .top)
      (kind : M.atomKind (M.portAtom p) = .O)
      (owner : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q)) :
      (incidence root).SameMaximalOvSegment
        ((incidence root).portEdge p) ((incidence root).portEdge q) := by
    apply (incidence root).sameMaximalOvSegment_of_oSerialNext
    refine ⟨M.portAtom p, kind, ?_⟩
    apply ((raw root).toyCutReline_serialAt _ _ _).mpr
    refine ⟨((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, bottom, rfl⟩,
      ((raw root).edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, atom.symm, top, rfl⟩, ?_⟩
    rw [raw_lineOfPort, raw_lineOfPort]
    exact owner
  cases hp : M.portSide p <;> cases hq : M.portSide q
  · have equal := M.port_eq_of_same_atom_side_line path acyclic atom (hp.trans hq.symm) line
    subst q
    exact (incidence root).sameMaximalOvSegment_refl _
  · cases kind : M.atomKind (M.portAtom p) with
    | C => exact False.elim (M.not_both_sides_on_segment_of_cAtom path acyclic atom kind hp hq same)
    | O => exact lift p q atom hp hq kind line
  · cases kind : M.atomKind (M.portAtom q) with
    | C => exact False.elim (M.not_both_sides_on_segment_of_cAtom path acyclic atom.symm kind hq hp
        (M.sameMaximalOvSegment_symm same))
    | O => exact (incidence root).sameMaximalOvSegment_symm (lift q p atom.symm hq hp kind line.symm)
  · have equal := M.port_eq_of_same_atom_side_line path acyclic atom (hp.trans hq.symm) line
    subst q
    exact (incidence root).sameMaximalOvSegment_refl _

/-- Original ports at one atom on one segment stay together after the
root split, including the singleton fragments along the root segment. -/
theorem incidence_ports_same_segment_at_atom (path : M.LinePathWellFormed)
    (acyclic : M.ParentAcyclic) (p q : M.Port)
    (atom : M.portAtom p = M.portAtom q)
    (same : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) :
    (incidence root).SameMaximalOvSegment
      ((incidence root).portEdge p) ((incidence root).portEdge q) :=
  ports_same_segment root path acyclic p q atom same

/-- Original no-double-ov-segment incidence is preserved by the concrete
root-segment bond split and its actual complete-line relining. -/
theorem incidence_noTwoOvSegments (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) : (incidence root).NoTwoOvSegments := by
  let R := incidence root
  have pull (edge : R.Edge) (atom : M.Atom) (member : atom ∈ R.segmentAtoms edge) :
      atom ∈ M.segmentAtoms (oldEdge root edge) := by
    obtain ⟨port, atAtom, inSegment⟩ := (R.mem_segmentAtoms edge atom).mp member
    refine (M.mem_segmentAtoms _ _).mpr ⟨port, atAtom, ?_⟩
    exact (oldEdge_port root port) ▸ (segment_original root inSegment)
  intro a b distinct first second firstA firstB secondA secondB
  have originalSame := noTwo a b distinct (oldEdge root first) (oldEdge root second)
    (pull first a firstA) (pull first b firstB) (pull second a secondA) (pull second b secondB)
  obtain ⟨p, hpAtom, hpSame⟩ := (R.mem_segmentAtoms first a).mp firstA
  obtain ⟨q, hqAtom, hqSame⟩ := (R.mem_segmentAtoms second a).mp secondA
  have sourceP : M.SameMaximalOvSegment (oldEdge root first) (M.portEdge p) := by
    exact (oldEdge_port root p) ▸ (segment_original root hpSame)
  have sourceQ : M.SameMaximalOvSegment (oldEdge root second) (M.portEdge q) := by
    exact (oldEdge_port root q) ▸ (segment_original root hqSame)
  have sourcePorts := M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm sourceP)
    (M.sameMaximalOvSegment_trans originalSame sourceQ)
  exact R.sameMaximalOvSegment_trans hpSame (R.sameMaximalOvSegment_trans
    (ports_same_segment root path acyclic p q (hpAtom.trans hqAtom.symm) sourcePorts)
    (R.sameMaximalOvSegment_symm hqSame))

/-- The two atoms of an actual bond-connected cut pair cannot both carry
an initial fixed end created by root regularization. Original NoTwo is
used before the root segment was split. Thus a 33A pair has at least one
fixed end created by a subsequent free cut, as required in Point 5. -/
theorem incidence_pieceBond_not_both_initial_fixed
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (noTwo : M.NoTwoOvSegments)
    {S A : Finset (incidence root).Atom} {a b : (incidence root).Atom}
    (different : a ≠ b) (pair : (incidence root).PieceBondBetween S A a b)
    (p q : M.Port) (pa : M.portAtom p = a) (qb : M.portAtom q = b) :
    ¬ ((incidence root).edgeForm ((incidence root).portEdge p) = .nonemptyEnd .fixed ∧
      (incidence root).edgeForm ((incidence root).portEdge q) = .nonemptyEnd .fixed) := by
  rintro ⟨pf, qf⟩
  have pRoot := (incidence_fixed_port_on_original_root_segment root path uniqueFixed p pf).2
  have qRoot := (incidence_fixed_port_on_original_root_segment root path uniqueFixed q qf).2
  obtain ⟨r, _s, ra, _sb, _rBond, _sBond, sees, _⟩ := pair
  have bIn := (incidence root).mem_segmentAtoms_of_seesAtom sees
  have sourceB : b ∈ M.segmentAtoms (M.portEdge r) := by
    obtain ⟨port, atAtom, same⟩ := ((incidence root).mem_segmentAtoms _ _).mp bIn
    refine (M.mem_segmentAtoms _ _).mpr ⟨port, atAtom, ?_⟩
    have original := segment_original root same
    rw [oldEdge_port root r, oldEdge_port root port] at original
    exact original
  have sameRoot := noTwo a b different root.1.1 (M.portEdge r)
    ((M.mem_segmentAtoms _ _).mpr ⟨p, pa, pRoot⟩)
    ((M.mem_segmentAtoms _ _).mpr ⟨q, qb, qRoot⟩)
    (ra ▸ M.portAtom_mem_segmentAtoms r) sourceB
  have atPort := ports_same_segment root path acyclic p r (pa.trans ra.symm)
    (M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm pRoot) sameRoot)
  have only := (incidence root).segmentAtoms_subset_singleton_of_fixed
    (incidence_linePathWellFormed root path acyclic) (incidence_isRegular root path uniqueFixed)
    pf (p₀ := p) rfl
  have bAtFixed : b ∈ (incidence root).segmentAtoms ((incidence root).portEdge p) := by
    rw [(incidence root).segmentAtoms_congr atPort]
    exact bIn
  exact different ((Finset.mem_singleton.mp (only bAtFixed)).trans pa).symm

/-- Every actual 33A piece has a fixed port that was not fixed just after
root regularization. Its literal membership in newlyFixedPortsAt records
the boundary created by the subsequent free cuts. -/
theorem incidence_thirtyThreeA_has_new_fixed_port
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (uniqueFixed : ∀ edge : M.Edge, M.edgeForm edge = .nonemptyEnd .fixed → edge = root.1.1)
    (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset (incidence root).Atom} (pair : (incidence root).PieceIsThirtyThreeA S A) :
    ∃ atom ∈ A, ((incidence root).newlyFixedPortsAt Finset.univ S atom).Nonempty := by
  let R := incidence root
  have outputPath := incidence_linePathWellFormed root path acyclic
  have outputRegular := incidence_isRegular root path uniqueFixed
  obtain ⟨a, b, different, atoms, joined, degreeA, degreeB⟩ := pair.1
  have aIn : a ∈ A := by rw [atoms]; simp
  have bIn : b ∈ A := by rw [atoms]; simp
  have fixedPort (atom : R.Atom) (inside : atom ∈ A) (degree : R.pieceDegree S A atom = 3) :
      ∃ port : R.Port, R.portAtom port = atom ∧ R.portForm S port = .nonemptyEnd .fixed := by
    have current : R.degreeIn S atom = 3 :=
      (R.pieceDegree_eq_degreeIn outputPath outputRegular inside).symm.trans degree
    have partition := R.degreeIn_add_card_fixedPortsIn top bottom S atom
    have positive : 0 < (R.fixedPortsIn S atom).card := by omega
    obtain ⟨port, member⟩ := Finset.card_pos.mp positive
    exact ⟨port, (R.mem_fixedPortsIn S atom port).mp member⟩
  obtain ⟨p, pa, pf⟩ := fixedPort a aIn degreeA
  obtain ⟨q, qb, qf⟩ := fixedPort b bIn degreeB
  have newPort (port : R.Port) (atom : R.Atom) (atAtom : R.portAtom port = atom)
      (fixed : R.portForm S port = .nonemptyEnd .fixed)
      (notInitial : R.edgeForm (R.portEdge port) ≠ .nonemptyEnd .fixed) :
      (R.newlyFixedPortsAt Finset.univ S atom).Nonempty := by
    refine ⟨port, (R.mem_newlyFixedPortsAt Finset.univ S atom port).mpr ⟨atAtom, ?_, fixed⟩⟩
    rwa [R.portForm_univ]
  by_cases initialP : R.edgeForm (R.portEdge p) = .nonemptyEnd .fixed
  · have notQ : R.edgeForm (R.portEdge q) ≠ .nonemptyEnd .fixed := fun initialQ =>
      incidence_pieceBond_not_both_initial_fixed root path acyclic uniqueFixed noTwo
        different joined p q pa qb ⟨initialP, initialQ⟩
    exact ⟨b, bIn, newPort q b qb qf notQ⟩
  · exact ⟨a, aIn, newPort p a pa pf initialP⟩

end
end Boltzmann.Molecule.Section14RootSegment
