module

public import Boltzmann.Molecule.Cutting.Proposition1210MarkedUnionRealization
public import Boltzmann.Molecule.Cutting.SegmentLinear
public import Boltzmann.Molecule.Cutting.ToyCutRawSerial
public import Boltzmann.Molecule.Section15ComponentQualification

/-!
# No repeated ov-segments in the actual marked free cut

The raw cut retains original atoms and ports and separates original edge
identities by their actual cut side.  O-serial paths project to original
O-serial paths.  Conversely, two cut segment fragments through one retained
atom cannot diverge within the same original segment: on that atom's original
line there is one port on each side, and an O-atom preserves their serial
pair.  This is the C/O argument missing from the existing C-only cut lemma.
Relining preserves all local serial pairs, and restriction to complete cut
components preserves NoTwo without a C-only hypothesis.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- An O-serial chain in the literal raw cut projects to an O-serial chain
of the exact original edges, with its original O-atoms unchanged. -/
theorem toyCutRaw_sameMaximalOvSegment_original (M : RawIncidence)
    (A : Finset M.Atom) {first second : (M.toyCutRaw A).Edge}
    (same : (M.toyCutRaw A).SameMaximalOvSegment first second) :
    M.SameMaximalOvSegment (M.toyCutEdgeEquiv A first).1.1
      (M.toyCutEdgeEquiv A second).1.1 := by
  induction same with
  | refl => exact M.sameMaximalOvSegment_refl _
  | tail before adjacent ih =>
      apply M.sameMaximalOvSegment_trans ih
      apply M.sameMaximalOvSegment_of_oSerialAdjacent
      rcases adjacent with ⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩
      · exact Or.inl ⟨atom, kind, M.toyCutRaw_serialAt_original A serial⟩
      · exact Or.inr ⟨atom, kind, M.toyCutRaw_serialAt_original A serial⟩

/-- At one atom, two actual cut edge copies in the same *original* ov-segment
remain in the same cut ov-segment.  Same-side ports are identical on a fixed
particle line.  Opposite-side ports either contradict a C boundary or form
the actual serial pair of an O-atom. -/
theorem toyCutRaw_sameMaximalOvSegment_of_original_at_ports
    (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (A : Finset M.Atom)
    (p q : M.Port) (atom : M.portAtom p = M.portAtom q)
    (same : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) :
    (M.toyCutRaw A).SameMaximalOvSegment
      ((M.toyCutRaw A).portEdge p) ((M.toyCutRaw A).portEdge q) := by
  let R := M.toyCutRaw A
  have line : M.lineOfEdge (M.portEdge p) =
      M.lineOfEdge (M.portEdge q) :=
    M.lineOfEdge_eq_of_sameMaximalOvSegment same
  cases hp : M.portSide p <;> cases hq : M.portSide q
  · have pq : p = q := M.port_eq_of_same_atom_side_line hpath hacyclic
      atom (hp.trans hq.symm) line
    subst q
    exact R.sameMaximalOvSegment_refl _
  · cases kind : M.atomKind (M.portAtom p) with
    | C =>
        exact False.elim (M.not_both_sides_on_segment_of_cAtom
          hpath hacyclic atom kind hp hq same)
    | O =>
        have serial : R.SerialAt (M.portAtom p) (R.portEdge p) (R.portEdge q) := by
          refine ⟨(R.edgeAtAtomOnSide_iff _ _ _).mpr
            ⟨p, rfl, hp, rfl⟩,
            (R.edgeAtAtomOnSide_iff _ _ _).mpr
              ⟨q, atom.symm, hq, rfl⟩, ?_⟩
          simpa only [R, M.toyCutRaw_lineOfEdge, M.toyCutRaw_portEdge_original]
            using line
        exact R.sameMaximalOvSegment_of_oSerialNext
          ⟨M.portAtom p, kind, serial⟩
  · cases kind : M.atomKind (M.portAtom q) with
    | C =>
        exact False.elim (M.not_both_sides_on_segment_of_cAtom
          hpath hacyclic atom.symm kind hq hp
            (M.sameMaximalOvSegment_symm same))
    | O =>
        have serial : R.SerialAt (M.portAtom q) (R.portEdge q) (R.portEdge p) := by
          refine ⟨(R.edgeAtAtomOnSide_iff _ _ _).mpr
            ⟨q, rfl, hq, rfl⟩,
            (R.edgeAtAtomOnSide_iff _ _ _).mpr
              ⟨p, atom, hp, rfl⟩, ?_⟩
          simpa only [R, M.toyCutRaw_lineOfEdge, M.toyCutRaw_portEdge_original]
            using line.symm
        exact R.sameMaximalOvSegment_symm
          (R.sameMaximalOvSegment_of_oSerialNext
            ⟨M.portAtom q, kind, serial⟩)
  · have pq : p = q := M.port_eq_of_same_atom_side_line hpath hacyclic
      atom (hp.trans hq.symm) line
    subst q
    exact R.sameMaximalOvSegment_refl _

/-- The original no-parallel-segment condition passes to the entire raw
cut, including its C and O atoms.  The one common atom used in the last step
identifies the cut fragment of the original segment. -/
theorem toyCutRaw_noTwoOvSegments (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (A : Finset M.Atom) :
    (M.toyCutRaw A).NoTwoOvSegments := by
  let R := M.toyCutRaw A
  have pull (edge : R.Edge) (atom : M.Atom)
      (member : atom ∈ R.segmentAtoms edge) :
      atom ∈ M.segmentAtoms (M.toyCutEdgeEquiv A edge).1.1 := by
    obtain ⟨port, atAtom, inSegment⟩ := (R.mem_segmentAtoms edge atom).mp member
    refine (M.mem_segmentAtoms _ _).mpr ⟨port, atAtom, ?_⟩
    simpa only [R, M.toyCutRaw_portEdge_original] using
      M.toyCutRaw_sameMaximalOvSegment_original A inSegment
  intro a b distinct first second firstA firstB secondA secondB
  have originalSame := noTwo a b distinct
    (M.toyCutEdgeEquiv A first).1.1
    (M.toyCutEdgeEquiv A second).1.1
    (pull first a firstA) (pull first b firstB)
    (pull second a secondA) (pull second b secondB)
  obtain ⟨p, hpAtom, hpSame⟩ := (R.mem_segmentAtoms first a).mp firstA
  obtain ⟨q, hqAtom, hqSame⟩ := (R.mem_segmentAtoms second a).mp secondA
  have sourceP : M.SameMaximalOvSegment
      (M.toyCutEdgeEquiv A first).1.1 (M.portEdge p) := by
    simpa only [R, M.toyCutRaw_portEdge_original] using
      M.toyCutRaw_sameMaximalOvSegment_original A hpSame
  have sourceQ : M.SameMaximalOvSegment
      (M.toyCutEdgeEquiv A second).1.1 (M.portEdge q) := by
    simpa only [R, M.toyCutRaw_portEdge_original] using
      M.toyCutRaw_sameMaximalOvSegment_original A hqSame
  have sourcePorts : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) :=
    M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm sourceP)
      (M.sameMaximalOvSegment_trans originalSame sourceQ)
  have actualPorts := M.toyCutRaw_sameMaximalOvSegment_of_original_at_ports
    hpath hacyclic A p q (hpAtom.trans hqAtom.symm) sourcePorts
  exact R.sameMaximalOvSegment_trans hpSame
    (R.sameMaximalOvSegment_trans actualPorts
      (R.sameMaximalOvSegment_symm hqSame))

/-- Relining only changes global line names.  Its local serial relation,
and hence its generated maximal ov-segment relation, is unchanged. -/
theorem toyCutReline_sameMaximalOvSegment_iff (R : RawIncidence)
    (first second : R.Edge) :
    R.toyCutReline.SameMaximalOvSegment first second ↔
      R.SameMaximalOvSegment first second := by
  have adjacent (e f : R.Edge) :
      R.toyCutReline.OSerialAdjacent e f ↔ R.OSerialAdjacent e f := by
    constructor
    · rintro (⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩)
      · exact Or.inl ⟨atom, kind, (R.toyCutReline_serialAt atom e f).mp serial⟩
      · exact Or.inr ⟨atom, kind, (R.toyCutReline_serialAt atom f e).mp serial⟩
    · rintro (⟨atom, kind, serial⟩ | ⟨atom, kind, serial⟩)
      · exact Or.inl ⟨atom, kind, (R.toyCutReline_serialAt atom e f).mpr serial⟩
      · exact Or.inr ⟨atom, kind, (R.toyCutReline_serialAt atom f e).mpr serial⟩
  constructor
  · intro same
    induction same with
    | refl => exact R.sameMaximalOvSegment_refl _
    | tail before step ih =>
        exact R.sameMaximalOvSegment_trans ih
          (R.sameMaximalOvSegment_of_oSerialAdjacent ((adjacent _ _).mp step))
  · intro same
    induction same with
    | refl => exact R.toyCutReline.sameMaximalOvSegment_refl _
    | tail before step ih =>
        exact R.toyCutReline.sameMaximalOvSegment_trans ih
          (R.toyCutReline.sameMaximalOvSegment_of_oSerialAdjacent
            ((adjacent _ _).mpr step))

theorem toyCutReline_mem_segmentAtoms_iff (R : RawIncidence)
    (edge : R.Edge) (atom : R.Atom) :
    atom ∈ R.toyCutReline.segmentAtoms edge ↔ atom ∈ R.segmentAtoms edge := by
  rw [R.toyCutReline.mem_segmentAtoms, R.mem_segmentAtoms]
  simp only [R.toyCutReline_sameMaximalOvSegment_iff]

/-- Relining the actual raw cut preserves its general C/O no-two theorem. -/
theorem toyCutRaw_reline_noTwoOvSegments (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (A : Finset M.Atom) :
    (M.toyCutRaw A).toyCutReline.NoTwoOvSegments := by
  let R := M.toyCutRaw A
  have raw := M.toyCutRaw_noTwoOvSegments hpath hacyclic noTwo A
  intro a b distinct first second firstA firstB secondA secondB
  apply (R.toyCutReline_sameMaximalOvSegment_iff first second).mpr
  exact raw a b distinct first second
    ((R.toyCutReline_mem_segmentAtoms_iff first a).mp firstA)
    ((R.toyCutReline_mem_segmentAtoms_iff first b).mp firstB)
    ((R.toyCutReline_mem_segmentAtoms_iff second a).mp secondA)
    ((R.toyCutReline_mem_segmentAtoms_iff second b).mp secondB)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Proposition 10.4(2) for the same actual free-cut incidence used in the
marked-union UP run.  Complete-component restriction is applied only after
the raw cut and its literal serial-component relining have inherited NoTwo. -/
theorem p1211MarkedFreeOutput_noTwoOvSegments
    (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom) :
    (data.p1211MarkedFreeOutput wf A X).incidence.NoTwoOvSegments := by
  let Y := data.incidence.p1211MarkedUnion A X
  let cut := data.toyCutData wf Y
  have relined : cut.incidence.NoTwoOvSegments :=
    data.incidence.toyCutRaw_reline_noTwoOvSegments
      wf.linePathWellFormed wf.parentAcyclic noTwo Y
  exact Boltzmann.Molecule.ComponentRestrictionConstruction.section15Component_noTwo
    (data.toyCutData_wellFormed wf Y)
    (data.incidence.toyCutOutputComponents Y true) relined

/-- The existing actual thin-layer producer can now hand Proposition 12.10
its source-derived NoTwo certificate together with the original native
free-cut partition, fullness, component count, and legal UP run. -/
theorem p1211MarkedFreeOutput_actual_thin_split_with_noTwo
    (data : MoleculeData) (wf : data.WellFormed)
    (noTwo : data.incidence.NoTwoOvSegments)
    (Rf : data.layers.Refinement) (gamma : ℕ)
    (hwf : Rf.WellFormed wf.bondOrientation gamma)
    (hmono : data.layers.ParentLayersMonotone)
    (A : Finset data.incidence.Atom) {J : Type*}
    (X : J → Finset data.incidence.Atom)
    (zetaBot zeta zetaPlus : ThinLayer data.layers.bounds)
    (hsplit : A =
      Rf.atomsAtThin zetaPlus ∪ Rf.atomsThinIcc zetaBot zeta)
    (hlt : zeta.Lt zetaPlus)
    (noFixedY : ∀ p : data.incidence.Port,
      data.incidence.portAtom p ∈ data.incidence.p1211MarkedUnion A X →
        data.incidence.edgeForm (data.incidence.portEdge p) ≠
          .nonemptyEnd .fixed) :
    let Y := data.incidence.p1211MarkedUnion A X
    let U := Y ∩ Rf.atomsAtThin zetaPlus
    let D := Y ∩ Rf.atomsThinIcc zetaBot zeta
    let F := (data.p1211MarkedFreeOutput wf A X).incidence
    let up := data.p1211MarkedCutLift wf A X U
    let down := data.p1211MarkedCutLift wf A X D
    F.NoTwoOvSegments ∧
      (data.incidence.IsForestIn wf.bondOrientation U ∧
        F.IsFull ∧ up ∪ down = F.atomFinset ∧ Disjoint up down ∧
          (∀ a ∈ down, ∀ b ∈ up, ¬ F.Parent a b) ∧
          F.bondComponentNumber F.atomFinset = data.incidence.bondComponentNumber Y ∧
          ∃ R : F.p1210Run, R.finalState.remaining = ∅) := by
  dsimp only
  exact ⟨data.p1211MarkedFreeOutput_noTwoOvSegments wf noTwo A X,
    data.p1211MarkedFreeOutput_actual_thin_split wf Rf gamma hwf hmono
      A X zetaBot zeta zetaPlus hsplit hlt noFixedY⟩

end
end Boltzmann.Molecule.MoleculeData
