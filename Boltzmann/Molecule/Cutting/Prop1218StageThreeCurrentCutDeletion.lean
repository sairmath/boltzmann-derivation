module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectedCutDeletion

/-!
# Original deletion events and later degree in the actual Stage 3 cuts

At a surviving atom, the actual complement cut and the original current
state acquire exactly the same new fixed ports after a later deletion.
An originally broken segment has only one owner on the retained side of
the actual cut, so neither incidence acquires a new fixed port there.
This does not compare their initial O-end fixed orientations.

Composing with the same second free cut gives the original newly fixed
port set and, using the existing degree law, the original later degree.
Only the degree consumer requires regularity. These results do not yet
transport pair shapes, original runs, or their complete tallies.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.AffectedSegmentPorts OvSegment.GeneralCutRaw
open OvSegment.GeneralCutLinePath OvSegment.GeneralCutSelection
open OvSegment.GeneralCutRegular

variable {M : RawIncidence}

private theorem nonbondClass_portAtom_eq
    (hpath : M.LinePathWellFormed) {p : M.Port}
    (nonbond : ∀ q : M.Port,
      M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) →
        M.edgeForm (M.portEdge q) ≠ .bond)
    {q : M.Port}
    (same : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) :
    M.portAtom q = M.portAtom p := by
  have unique (r s : M.Port)
      (member : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge r))
      (edge : M.portEdge s = M.portEdge r) : s = r := by
    cases form : M.edgeForm (M.portEdge r) with
    | bond => exact False.elim (nonbond r member form)
    | emptyEnd => exact False.elim (M.edgeForm_portEdge_ne_emptyEnd hpath r form)
    | nonemptyEnd status => exact M.nonemptyEnd_unique_port hpath form edge rfl
  have along {e : M.Edge} (path : M.SameMaximalOvSegment (M.portEdge p) e) :
      ∀ r : M.Port, M.portEdge r = e → M.portAtom r = M.portAtom p := by
    induction path with
    | refl =>
        intro r edge
        rw [unique p r Relation.ReflTransGen.refl edge]
    | tail before step ih =>
        intro r edge
        obtain ⟨u, v, lower, upper, owners⟩ :=
          M.sat_exists_ports_of_oSerialAdjacent step
        have member : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge v) := by
          rw [upper]
          exact Relation.ReflTransGen.tail before step
        rw [unique v r member (edge.trans upper.symm), ← owners]
        exact ih u lower
  exact along same q rfl

private theorem currentCut_broken_segmentAtoms_subset_singleton
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S : Finset M.Atom) {p : M.Port} (retained : M.portAtom p ∈ S)
    (broken : ¬ M.SegmentIntact S (M.portEdge p)) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    N0.segmentAtoms (N0.portEdge p) ⊆ {M.portAtom p} := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  have path : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  have affected : OriginalClassAffected hpath Sᶜ
      (M.maximalOvSegmentOf (M.portEdge p)) := by
    obtain ⟨b, member, outside⟩ := M.exists_removed_atom_of_not_segmentIntact broken
    exact (ActualNestedConsumedMask.affected_iff hpath Sᶜ (M.portEdge p)).mpr
      ⟨⟨b, member, Finset.mem_compl.mpr outside⟩,
        ⟨M.portAtom p, M.portAtom_mem_segmentAtoms p,
          fun selected => (Finset.mem_compl.mp selected) retained⟩⟩
  have closed : N0.SegmentIntact S (N0.portEdge p) :=
    p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S retained
  have nonbond (q : M.Port)
      (same : N0.SameMaximalOvSegment (N0.portEdge p) (N0.portEdge q)) :
      N0.edgeForm (N0.portEdge q) ≠ .bond := by
    have retainedQ : M.portAtom q ∈ S :=
      closed (N0.portAtom_mem_segmentAtoms_of_sameMaximalOvSegment same)
    have originalClass :=
      ActualCutClassReflection.originalClass_eq_of_same hpath hacyclic Sᶜ same
    rw [ActualCutClassReflection.originalClass_port,
      ActualCutClassReflection.originalClass_port] at originalClass
    have affectedQ : OriginalClassAffected hpath Sᶜ
        (M.maximalOvSegmentOf (M.portEdge q)) := by
      rw [← originalClass]
      exact affected
    by_cases bond : M.edgeForm (M.portEdge q) = .bond
    · have portAffected : OriginalPortAffected hpath Sᶜ q := ⟨bond, affectedQ⟩
      let edgeClass : AffectedOriginalClass hpath Sᶜ :=
        ⟨M.maximalOvSegmentOf (M.portEdge q), affectedQ⟩
      let localPort := affectedPortInCanonicalSegment hpath Sᶜ q portAffected
      let edge := affectedClassPortEdge hpath hacyclic Sᶜ edgeClass localPort
      have incident : (generalCutRaw hpath hacyclic Sᶜ).portEdge q =
          generalCutEdgeNaming hpath hacyclic Sᶜ (Sum.inr ⟨edgeClass, edge⟩) :=
        generalCutRaw_portEdge_affected hpath hacyclic Sᶜ ⟨edgeClass, localPort⟩
      intro actualBond
      have namedBond : (generalCutRaw hpath hacyclic Sᶜ).edgeForm
          (generalCutEdgeNaming hpath hacyclic Sᶜ (Sum.inr ⟨edgeClass, edge⟩)) = .bond := by
        rw [← incident]
        exact actualBond
      exact (Finset.mem_compl.mp
        (generalCutRaw_affected_bond_port_selected hpath hacyclic Sᶜ
          edgeClass edge namedBond q incident)) retainedQ
    · change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
        ((generalCutRaw hpath hacyclic Sᶜ).portEdge q) ≠ .bond
      rw [generalCutRaw_inherited_portForm hpath hacyclic Sᶜ q bond]
      exact bond
  change N0.segmentAtoms (N0.portEdge p) ⊆ {M.portAtom p}
  intro b member
  obtain ⟨q, owner, same⟩ := (N0.mem_segmentAtoms _ _).mp member
  have equal : M.portAtom q = M.portAtom p := nonbondClass_portAtom_eq path nonbond same
  exact Finset.mem_singleton.mpr (owner.symm.trans equal)

/-- A surviving atom acquires exactly the original newly fixed ports.
Originally broken segments contribute no events on either side. -/
theorem p1218_currentCut_newlyFixedPortsAt_sdiff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S T : Finset M.Atom) {a : M.Atom}
    (survives : a ∈ S \ T) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    (N0.newlyFixedPortsAt S (S \ T) a : Finset M.Port) =
      M.newlyFixedPortsAt S (S \ T) a := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  change N0.newlyFixedPortsAt S (S \ T) a = M.newlyFixedPortsAt S (S \ T) a
  apply Finset.ext
  intro p
  refine (N0.mem_newlyFixedPortsAt S (S \ T) a p).trans ?_
  refine Iff.trans ?_ (M.mem_newlyFixedPortsAt S (S \ T) a p).symm
  change (M.portAtom p = a ∧ N0.portForm S p ≠ .nonemptyEnd .fixed ∧
      N0.portForm (S \ T) p = .nonemptyEnd .fixed) ↔
    (M.portAtom p = a ∧ M.portForm S p ≠ .nonemptyEnd .fixed ∧
      M.portForm (S \ T) p = .nonemptyEnd .fixed)
  refine and_congr_right fun owner => ?_
  have portSurvives : M.portAtom p ∈ S \ T := by rw [owner]; exact survives
  have retained : M.portAtom p ∈ S := (Finset.mem_sdiff.mp portSurvives).1
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · have unaffected : ¬ OriginalClassAffected hpath Sᶜ
        (M.maximalOvSegmentOf (M.portEdge p)) := by
      intro affected
      obtain ⟨b, member, outside⟩ :=
        ((ActualNestedConsumedMask.affected_iff hpath Sᶜ (M.portEdge p)).mp affected).1
      exact (Finset.mem_compl.mp outside) (intact member)
    have carrier : N0.segmentAtoms (N0.portEdge p) = M.segmentAtoms (M.portEdge p) :=
      ActualNestedConsumedMask.cut_segmentAtoms hpath hacyclic Sᶜ p unaffected
    have untouched : ¬ OriginalPortAffected hpath Sᶜ p :=
      fun affected => unaffected affected.2
    have form : N0.edgeForm (N0.portEdge p) = M.edgeForm (M.portEdge p) := by
      change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
        ((generalCutRaw hpath hacyclic Sᶜ).portEdge p) = _
      rw [generalCutRaw_portEdge_untouched hpath hacyclic Sᶜ p untouched,
        generalCutRaw_untouched_edgeForm]
    have forms (R : Finset M.Atom) : N0.portForm R p = M.portForm R p := by
      have agree : N0.SegmentIntact R (N0.portEdge p) ↔
          M.SegmentIntact R (M.portEdge p) := by
        exact Iff.of_eq (congrArg (fun X : Finset M.Atom => X ⊆ R) carrier)
      by_cases later : M.SegmentIntact R (M.portEdge p)
      · exact (N0.portForm_of_intact (agree.mpr later)).trans
          (form.trans (M.portForm_of_intact later).symm)
      · have actual : ¬ N0.SegmentIntact R (N0.portEdge p) :=
          fun current => later (agree.mp current)
        simp only [portForm, actual, later, ite_false]
        rfl
    constructor
    · rintro ⟨before, after⟩
      exact ⟨fun fixed => before ((forms S).trans fixed), (forms (S \ T)).symm.trans after⟩
    · rintro ⟨before, after⟩
      exact ⟨fun fixed => before ((forms S).symm.trans fixed), (forms (S \ T)).trans after⟩
  · have singleton := currentCut_broken_segmentAtoms_subset_singleton
      hpath hacyclic S retained intact
    have actualLater : N0.SegmentIntact (S \ T) (N0.portEdge p) := by
      intro b member
      rw [Finset.mem_singleton.mp (singleton member)]
      exact portSurvives
    have actualInitial : N0.SegmentIntact S (N0.portEdge p) :=
      actualLater.mono Finset.sdiff_subset
    have originalLater : ¬ M.SegmentIntact (S \ T) (M.portEdge p) :=
      fun later => intact (later.mono Finset.sdiff_subset)
    have actualSame : N0.portForm S p = N0.portForm (S \ T) p :=
      (N0.portForm_of_intact actualInitial).trans (N0.portForm_of_intact actualLater).symm
    have originalSame : M.portForm S p = M.portForm (S \ T) p :=
      M.portForm_eq_of_both_broken intact originalLater
    rw [← actualSame, ← originalSame]
    simp

/-- The same second free cut has exactly the original deletion events
at each surviving selected atom. -/
theorem p1218_currentFreeCut_newlyFixedPortsAt_sdiff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S A T : Finset M.Atom) (insideA : A ⊆ S) (insideT : T ⊆ A)
    {a : M.Atom} (survives : a ∈ A \ T) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    (N1.newlyFixedPortsAt A (A \ T) a : Finset M.Port) =
      M.newlyFixedPortsAt S (S \ T) a := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let path := generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  let acyclic := generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  let N1 := generalCutIncidence path acyclic A
  have selected : a ∈ A := (Finset.mem_sdiff.mp survives).1
  have originalSurvives : a ∈ S \ T :=
    Finset.mem_sdiff.mpr ⟨insideA selected, (Finset.mem_sdiff.mp survives).2⟩
  have freeCut :
      (N1.newlyFixedPortsAt A (A \ T) a : Finset M.Port) =
        N0.newlyFixedPortsAt Finset.univ (Finset.univ \ T) a :=
    p1218_selectedCut_newlyFixedPortsAt_sdiff path acyclic A T insideT selected
  have restricted : N0.newlyFixedPortsAt Finset.univ (Finset.univ \ T) a =
      N0.newlyFixedPortsAt S (S \ T) a := by
    apply Finset.ext
    intro p
    refine (N0.mem_newlyFixedPortsAt Finset.univ (Finset.univ \ T) a p).trans ?_
    refine Iff.trans ?_ (N0.mem_newlyFixedPortsAt S (S \ T) a p).symm
    refine and_congr_right fun owner => ?_
    have originalOwner : M.portAtom p = a := owner
    have retained : M.portAtom p ∈ S := by rw [originalOwner]; exact insideA selected
    have closed : N0.SegmentIntact S (N0.portEdge p) :=
      p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S retained
    have agree : N0.SegmentIntact (Finset.univ \ T) (N0.portEdge p) ↔
        N0.SegmentIntact (S \ T) (N0.portEdge p) := by
      constructor
      · intro later b member
        exact Finset.mem_sdiff.mpr
          ⟨closed member, (Finset.mem_sdiff.mp (later member)).2⟩
      · intro later b member
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (later member)).2⟩
    have laterForm : N0.portForm (Finset.univ \ T) p = N0.portForm (S \ T) p := by
      unfold portForm
      rw [agree]
    have initialForm : N0.portForm Finset.univ p = N0.portForm S p :=
      (N0.portForm_univ p).trans (N0.portForm_of_intact closed).symm
    rw [initialForm, laterForm]
  exact freeCut.trans (restricted.trans
    (p1218_currentCut_newlyFixedPortsAt_sdiff hpath hacyclic S T originalSurvives))

/-- Initial degree and equal newly fixed port sets determine the original
later degree of every surviving atom in the same actual free cut. -/
theorem p1218_currentFreeCut_degree_sdiff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular)
    (S A T : Finset M.Atom) (insideA : A ⊆ S) (insideT : T ⊆ A)
    {a : M.Atom} (survives : a ∈ A \ T) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let N1 := generalCutIncidence (M := N0)
      (generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ)
      (generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ) A
    N1.degreeIn (A \ T) a = M.degreeIn (S \ T) a := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  have path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  have acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic Sᶜ
  have regular0 : N0.IsRegular :=
    generalCutIncidence_isRegular hpath hacyclic Sᶜ hreg
  let N1 := generalCutIncidence (M := N0) path0 acyclic0 A
  have path1 : N1.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed path0 acyclic0 A
  have regular1 : N1.IsRegular :=
    generalCutIncidence_isRegular path0 acyclic0 A regular0
  change N1.degreeIn (A \ T) a = M.degreeIn (S \ T) a
  have selected : a ∈ A := (Finset.mem_sdiff.mp survives).1
  have originalSurvives : a ∈ S \ T :=
    Finset.mem_sdiff.mpr ⟨insideA selected, (Finset.mem_sdiff.mp survives).2⟩
  have initial : N1.degreeIn A a = M.degreeIn S a :=
    (p1218_currentFreeCut_degree hpath hacyclic hreg S A insideA selected).1
  have events : (N1.newlyFixedPortsAt A (A \ T) a : Finset M.Port) =
      M.newlyFixedPortsAt S (S \ T) a :=
    p1218_currentFreeCut_newlyFixedPortsAt_sdiff
      hpath hacyclic S A T insideA insideT survives
  have nativeLaw := N1.degreeIn_add_card_newlyFixedPortsAt
    path1 regular1 (S := A) (T := A \ T) Finset.sdiff_subset survives
  have originalLaw := M.degreeIn_add_card_newlyFixedPortsAt
    hpath hreg (S := S) (T := S \ T) Finset.sdiff_subset originalSurvives
  rw [events] at nativeLaw
  exact Nat.add_right_cancel (nativeLaw.trans (initial.trans originalLaw.symm))

end Boltzmann.Molecule.RawIncidence
