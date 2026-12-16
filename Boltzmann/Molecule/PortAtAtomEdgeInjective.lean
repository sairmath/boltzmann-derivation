module

public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Acyclic original incidence has at most one port per edge at an atom

Source: Definition 3.1, original line-path arities and parent acyclicity.
Two ports of one original edge at one atom either have the same side, when
the proved side arity identifies them, or opposite sides, which would make
that bond a forbidden parent loop. End edges use their original arity.
This supplies a literal port readback for the Proposition 7.2 decoder.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- At an original atom, the raw edge identity uniquely determines its
incident port. Parallel edges are kept distinct; only a loop is excluded. -/
theorem portEdge_injective_on_portsAtAtom (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (atom : M.Atom) :
    Function.Injective (fun port : M.portsAtAtom atom => M.portEdge port.1) := by
  classical
  intro first second sameEdge
  apply Subtype.ext
  have firstAtom := (M.mem_portsAtAtom atom first.1).mp first.2
  have secondAtom := (M.mem_portsAtAtom atom second.1).mp second.2
  by_cases sameSide : M.portSide first.1 = M.portSide second.1
  · exact M.port_eq_of_portEdge_of_portSide path rfl rfl sameEdge.symm sameSide.symm
  cases form : M.edgeForm (M.portEdge first.1) with
  | emptyEnd =>
    have member := (M.mem_portsOfEdge _ _).mpr (Eq.refl (M.portEdge first.1))
    rw [M.portsOfEdge_eq_empty_of_emptyEnd path.emptyEndArity form] at member
    exact False.elim (Finset.notMem_empty _ member)
  | nonemptyEnd status =>
    exact Finset.card_le_one.mp (by rw [path.nonemptyEndArity _ status form]) first.1
      ((M.mem_portsOfEdge _ _).mpr rfl) second.1 ((M.mem_portsOfEdge _ _).mpr sameEdge.symm)
  | bond =>
    have opposite (bottom top : M.Port)
        (bottomAtom : M.portAtom bottom = atom) (topAtom : M.portAtom top = atom)
        (bottomEdge : M.portEdge bottom = M.portEdge first.1)
        (topEdge : M.portEdge top = M.portEdge first.1)
        (bottomSide : M.portSide bottom = .bottom) (topSide : M.portSide top = .top) : False := by
      apply acyclic.parent_ne (parent := atom) (child := atom) ?_ rfl
      refine ⟨M.portEdge first.1, form, ?_, ?_⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨bottom, bottomAtom, bottomSide, bottomEdge⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨top, topAtom, topSide, topEdge⟩
    cases firstSide : M.portSide first.1 <;> cases secondSide : M.portSide second.1
    · exact False.elim (sameSide (firstSide.trans secondSide.symm))
    · exact False.elim (opposite first.1 second.1 firstAtom secondAtom rfl sameEdge.symm firstSide secondSide)
    · exact False.elim (opposite second.1 first.1 secondAtom firstAtom sameEdge.symm rfl secondSide firstSide)
    · exact False.elim (sameSide (firstSide.trans secondSide.symm))

end Boltzmann.Molecule.RawIncidence
