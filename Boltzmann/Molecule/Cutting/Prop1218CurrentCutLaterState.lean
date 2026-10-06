module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeCurrentCutDeletion

/-!
# Later states of the actual complement cut

The previously proved equality of newly fixed port sets extends the
initial degree and C-fixed comparisons to each surviving original atom.
No new broken-segment analysis is needed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegular

variable {M : RawIncidence}

/-- The same actual complement cut has the original later degree at
every surviving atom. -/
theorem p1218_currentCut_degree_sdiff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (S D : Finset M.Atom)
    {a : M.Atom} (survives : a ∈ S \ D) :
    let N := generalCutIncidence hpath hacyclic Sᶜ
    N.degreeIn (S \ D) a = M.degreeIn (S \ D) a := by
  classical
  let N := generalCutIncidence hpath hacyclic Sᶜ
  have path : N.LinePathWellFormed := generalCutIncidence_linePathWellFormed hpath hacyclic Sᶜ
  have reg : N.IsRegular := generalCutIncidence_isRegular hpath hacyclic Sᶜ regular
  have initial : N.degreeIn S a = M.degreeIn S a :=
    p1218_currentCut_degree hpath hacyclic regular S (Finset.mem_sdiff.mp survives).1
  have events : (N.newlyFixedPortsAt S (S \ D) a : Finset M.Port) =
      M.newlyFixedPortsAt S (S \ D) a :=
    p1218_currentCut_newlyFixedPortsAt_sdiff hpath hacyclic S D survives
  have native := N.degreeIn_add_card_newlyFixedPortsAt
    path reg (S := S) (T := S \ D) Finset.sdiff_subset survives
  have original := M.degreeIn_add_card_newlyFixedPortsAt
    hpath regular (S := S) (T := S \ D) Finset.sdiff_subset survives
  rw [events] at native
  exact Nat.add_right_cancel (native.trans (initial.trans original.symm))

/-- C-fixed status in the same actual complement cut agrees with the
original later state. Literal port side and identity are retained. -/
theorem p1218_currentCut_cPort_fixed_sdiff_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S D : Finset M.Atom) {p : M.Port}
    (survives : M.portAtom p ∈ S \ D) (hC : M.atomKind (M.portAtom p) = .C) :
    let N := generalCutIncidence hpath hacyclic Sᶜ
    N.portForm (S \ D) p = .nonemptyEnd .fixed ↔
      M.portForm (S \ D) p = .nonemptyEnd .fixed := by
  classical
  let N := generalCutIncidence hpath hacyclic Sᶜ
  have initial : N.portForm S p = .nonemptyEnd .fixed ↔
      M.portForm S p = .nonemptyEnd .fixed :=
    p1218_currentCut_cPort_fixed_iff hpath hacyclic S (Finset.mem_sdiff.mp survives).1 hC
  have events : (N.newlyFixedPortsAt S (S \ D) (M.portAtom p) : Finset M.Port) =
      M.newlyFixedPortsAt S (S \ D) (M.portAtom p) :=
    p1218_currentCut_newlyFixedPortsAt_sdiff hpath hacyclic S D survives
  have membership := congrArg (fun ports : Finset M.Port => p ∈ ports) events
  have mono (K : RawIncidence) {B C : Finset K.Atom} {q : K.Port}
      (inside : C ⊆ B) (kind : K.atomKind (K.portAtom q) = .C)
      (fixed : K.portForm B q = .nonemptyEnd .fixed) :
      K.portForm C q = .nonemptyEnd .fixed := by
    by_cases intact : K.SegmentIntact C (K.portEdge q)
    · exact (K.portForm_of_intact intact).trans
        ((K.portForm_of_intact (intact.mono inside)).symm.trans fixed)
    · exact K.portForm_of_broken_cAtom intact kind
  by_cases fixed : M.portForm S p = .nonemptyEnd .fixed
  · exact ⟨fun _ => mono M Finset.sdiff_subset hC fixed,
      fun _ => mono N Finset.sdiff_subset hC (initial.mpr fixed)⟩
  · have nativeNot : N.portForm S p ≠ .nonemptyEnd .fixed := fun h => fixed (initial.mp h)
    have law := (N.mem_newlyFixedPortsAt S (S \ D) (M.portAtom p) p).symm.trans
      ((Iff.of_eq membership).trans (M.mem_newlyFixedPortsAt S (S \ D) (M.portAtom p) p))
    change (M.portAtom p = M.portAtom p ∧ N.portForm S p ≠ .nonemptyEnd .fixed ∧
        N.portForm (S \ D) p = .nonemptyEnd .fixed) ↔
      (M.portAtom p = M.portAtom p ∧ M.portForm S p ≠ .nonemptyEnd .fixed ∧
        M.portForm (S \ D) p = .nonemptyEnd .fixed) at law
    exact ⟨fun later => (law.mp ⟨rfl, nativeNot, later⟩).2.2,
      fun later => (law.mpr ⟨rfl, fixed, later⟩).2.2⟩

end Boltzmann.Molecule.RawIncidence
