module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectedCutClasses
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeFreeCutInitial

/-!
# Later deletion inside an actual selected cut

Deleting a subset of the selected carrier gives the same segment
intactness test and fixed-end predicate in the actual free cut as in its
input incidence with that subset removed. Initial and later fixed status
then identify the literal finset of newly fixed ports.

Only original Raw path, acyclicity, containment of the deleted set and a
selected owner are needed. The owner need not survive the later deletion.
For the second Stage 3 cut this compares N1 to N0; transport from N0 to
the original molecule across already-dead segments remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath

variable {M : RawIncidence}

/-- Intersecting a segment with the selected carrier loses no deleted
atom when the deleted set is contained in that carrier. -/
theorem p1218_selectedCut_segmentIntact_sdiff_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A T : Finset M.Atom) (inside : T ⊆ A)
    {p : M.Port} (selected : M.portAtom p ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.SegmentIntact (A \ T) (N.portEdge p) ↔
      M.SegmentIntact (Finset.univ \ T) (M.portEdge p) := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  change N.segmentAtoms (N.portEdge p) ⊆ A \ T ↔
    M.segmentAtoms (M.portEdge p) ⊆ Finset.univ \ T
  rw [p1218_selectedCut_segmentAtoms hpath hacyclic A selected]
  constructor
  · intro intact a member
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro removed
    exact (Finset.mem_sdiff.mp
      (intact (Finset.mem_inter.mpr ⟨member, inside removed⟩))).2 removed
  · intro intact a member
    obtain ⟨original, selectedAtom⟩ := Finset.mem_inter.mp member
    exact Finset.mem_sdiff.mpr
      ⟨selectedAtom, (Finset.mem_sdiff.mp (intact original)).2⟩

/-- All atom kinds have the same later fixed-end predicate. Whole edge
forms need not agree in the intact branch of the selected free cut. -/
theorem p1218_selectedCut_fixed_sdiff_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A T : Finset M.Atom) (inside : T ⊆ A)
    {p : M.Port} (selected : M.portAtom p ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    N.portForm (A \ T) p = .nonemptyEnd .fixed ↔
      M.portForm (Finset.univ \ T) p = .nonemptyEnd .fixed := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  change N.portForm (A \ T) p = _ ↔ M.portForm (Finset.univ \ T) p = _
  have agree := p1218_selectedCut_segmentIntact_sdiff_iff
    hpath hacyclic A T inside selected
  by_cases old : M.SegmentIntact (Finset.univ \ T) (M.portEdge p)
  · have actual : N.SegmentIntact (A \ T) (N.portEdge p) := agree.mpr old
    rw [N.portForm_of_intact actual, M.portForm_of_intact old]
    have initial :
        N.portForm A p = .nonemptyEnd .fixed ↔
          M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed :=
      p1218_selectedCut_fixed_iff hpath hacyclic A selected
    rw [p1218_selectedCut_portForm hpath hacyclic A selected] at initial
    exact initial
  · have actual : ¬ N.SegmentIntact (A \ T) (N.portEdge p) :=
      fun intact => old (agree.mp intact)
    have forms :
        N.portForm (A \ T) p = M.portForm (Finset.univ \ T) p := by
      simp only [portForm, actual, old, ite_false]
      rfl
    rw [forms]

/-- The newly fixed ports agree as literal finsets, using the initial
and later fixed predicates at every port owned by a selected atom. -/
theorem p1218_selectedCut_newlyFixedPortsAt_sdiff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (A T : Finset M.Atom) (inside : T ⊆ A)
    {a : M.Atom} (selected : a ∈ A) :
    let N := generalCutIncidence hpath hacyclic A
    (N.newlyFixedPortsAt A (A \ T) a : Finset M.Port) =
      M.newlyFixedPortsAt Finset.univ (Finset.univ \ T) a := by
  classical
  let N := generalCutIncidence hpath hacyclic A
  change N.newlyFixedPortsAt A (A \ T) a =
    M.newlyFixedPortsAt Finset.univ (Finset.univ \ T) a
  apply Finset.ext
  intro p
  refine (N.mem_newlyFixedPortsAt A (A \ T) a p).trans ?_
  refine Iff.trans ?_
    (M.mem_newlyFixedPortsAt Finset.univ (Finset.univ \ T) a p).symm
  change (M.portAtom p = a ∧ N.portForm A p ≠ .nonemptyEnd .fixed ∧
      N.portForm (A \ T) p = .nonemptyEnd .fixed) ↔
    (M.portAtom p = a ∧ M.portForm Finset.univ p ≠ .nonemptyEnd .fixed ∧
      M.portForm (Finset.univ \ T) p = .nonemptyEnd .fixed)
  refine and_congr_right fun owner => ?_
  have originalOwner : M.portAtom p = a := owner
  have selectedPort : M.portAtom p ∈ A := by
    rw [originalOwner]
    exact selected
  have initial :
      N.portForm A p = .nonemptyEnd .fixed ↔
        M.portForm Finset.univ p = .nonemptyEnd .fixed := by
    rw [M.portForm_univ p]
    exact p1218_selectedCut_fixed_iff hpath hacyclic A selectedPort
  exact and_congr (not_congr initial)
    (p1218_selectedCut_fixed_sdiff_iff hpath hacyclic A T inside selectedPort)

end Boltzmann.Molecule.RawIncidence
