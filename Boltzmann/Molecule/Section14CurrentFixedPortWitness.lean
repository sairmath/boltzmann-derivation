module

public import Boltzmann.Molecule.Cutting.Prop1218CurrentCutLaterState
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Actual fixed-branch ports retain the Section 14 witness variables

The original fixed port and the actual fixed copy can lie on opposite
sides of the same O serial pair. The existing current-cut proof already
compares those pairs. Its extracted pair law, fixed-port monotonicity and
unchanged later deletion events give witnesses with the same original
atom and maximal ov-segment after every actual later deletion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegular
noncomputable section

private theorem initial_correspondence {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (S : Finset M.Atom) (p : M.Port) (retained : M.portAtom p ∈ S) :
    let N := generalCutIncidence path acyclic Sᶜ
    (N.portForm S p = .nonemptyEnd .fixed → ∃ q : M.Port,
      M.portAtom q = M.portAtom p ∧ M.portForm S q = .nonemptyEnd .fixed ∧
        M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) ∧
    (M.portForm S p = .nonemptyEnd .fixed → ∃ q : M.Port,
      M.portAtom q = M.portAtom p ∧ N.portForm S q = .nonemptyEnd .fixed ∧
        M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) := by
  intro N
  cases kind : M.atomKind (M.portAtom p) with
  | C =>
      have same := p1218_currentCut_cPort_fixed_iff path acyclic S retained kind
      exact ⟨fun fixed => ⟨p, rfl, same.mp fixed, Relation.ReflTransGen.refl⟩,
        fun fixed => ⟨p, rfl, same.mpr fixed, Relation.ReflTransGen.refl⟩⟩
  | O =>
      have same := section14_currentCut_o_fixed_pair_iff path acyclic S retained kind
      have serial := M.serialPortsAt_serialPartner path p
      have choose (P : M.Port → Prop) (present : P p ∨ P (M.serialPartner path p)) :
          ∃ q, M.portAtom q = M.portAtom p ∧ P q ∧
            M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
        rcases present with first | second
        · exact ⟨p, rfl, first, Relation.ReflTransGen.refl⟩
        · exact ⟨M.serialPartner path p, serial.1.symm, second,
            M.sameMaximalOvSegment_of_serialPortsAt kind serial⟩
      exact ⟨fun fixed => choose _ (same.mpr (Or.inl fixed)),
        fun fixed => choose _ (same.mp (Or.inl fixed))⟩

/-- At every later surviving atom, original and actual fixed witnesses
match in both directions within the SAME original maximal ov-segment.
Individual O port orientations are not identified. -/
theorem section14_currentCut_fixed_port_correspondence {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (S D : Finset M.Atom) (p : M.Port) (survives : M.portAtom p ∈ S \ D) :
    let N := generalCutIncidence path acyclic Sᶜ
    (N.portForm (S \ D) p = .nonemptyEnd .fixed → ∃ q : M.Port,
      M.portAtom q = M.portAtom p ∧ M.portForm (S \ D) q = .nonemptyEnd .fixed ∧
        M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) ∧
    (M.portForm (S \ D) p = .nonemptyEnd .fixed → ∃ q : M.Port,
      M.portAtom q = M.portAtom p ∧ N.portForm (S \ D) q = .nonemptyEnd .fixed ∧
        M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) := by
  intro N
  have initial := initial_correspondence path acyclic S p (Finset.mem_sdiff.mp survives).1
  have events : (N.newlyFixedPortsAt S (S \ D) (M.portAtom p) : Finset M.Port) =
      M.newlyFixedPortsAt S (S \ D) (M.portAtom p) :=
    p1218_currentCut_newlyFixedPortsAt_sdiff path acyclic S D survives
  have nativePath : N.LinePathWellFormed := generalCutIncidence_linePathWellFormed path acyclic Sᶜ
  have nativeRegular : N.IsRegular := generalCutIncidence_isRegular path acyclic Sᶜ regular
  constructor
  · intro fixed
    by_cases old : N.portForm S p = .nonemptyEnd .fixed
    · obtain ⟨q, owner, earlier, segment⟩ := initial.1 old
      exact ⟨q, owner, M.portForm_fixed_mono path regular Finset.sdiff_subset
        (by simpa only [owner] using survives) earlier, segment⟩
    · have newly : p ∈ N.newlyFixedPortsAt S (S \ D) (M.portAtom p) :=
        (N.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, old, fixed⟩
      rw [events] at newly
      exact ⟨p, rfl, ((M.mem_newlyFixedPortsAt _ _ _ _).mp newly).2.2, Relation.ReflTransGen.refl⟩
  · intro fixed
    by_cases old : M.portForm S p = .nonemptyEnd .fixed
    · obtain ⟨q, owner, earlier, segment⟩ := initial.2 old
      exact ⟨q, owner, N.portForm_fixed_mono nativePath nativeRegular Finset.sdiff_subset
        (by change M.portAtom q ∈ S \ D; simpa only [owner] using survives) earlier, segment⟩
    · have newly : p ∈ M.newlyFixedPortsAt S (S \ D) (M.portAtom p) :=
        (M.mem_newlyFixedPortsAt _ _ _ _).mpr ⟨rfl, old, fixed⟩
      rw [← events] at newly
      exact ⟨p, rfl, ((N.mem_newlyFixedPortsAt _ _ _ _).mp newly).2.2, Relation.ReflTransGen.refl⟩

end
end Boltzmann.Molecule.RawIncidence
