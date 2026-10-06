module

public import Boltzmann.Molecule.Section14GraftTreeMembership

/-! # Proposition 14.4: the graft's intrinsic root presentation is its original branch order -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind)

private def intrinsic : (incidence branches kind).Atom :=
  (molecule branches kind).section14RootAtom (uniqueRoot branches kind)
    (connectedRoot branches kind) ⟨newRootAtom branches kind⟩

private def rootPort (top : Bool) (slot : Fin 2) : (incidence branches kind).Port :=
  portEquiv branches (.inl (top, slot))

private theorem root_mem (top : Bool) (slot : Fin 2) :
    rootPort branches kind top slot ∈ (incidence branches kind).portsAtAtomOnSide
      (intrinsic branches kind) (if top then .top else .bottom) := by
  apply (RawIncidence.mem_portsAtAtomOnSide _ _ _ _).mpr
  refine ⟨(portAtom_read branches kind (.inl (top, slot))).trans (intrinsicRootAtom branches kind).symm, ?_⟩
  cases top <;> exact portSide_read _ _ _

private theorem root_ne (top : Bool) : rootPort branches kind top 0 ≠ rootPort branches kind top 1 := by
  intro equal
  have same : (0 : Fin 2) = 1 := congrArg Prod.snd (Sum.inl.inj ((portEquiv branches).injective equal))
  exact (by decide : (0 : Fin 2) ≠ 1) same

private theorem root_owner (slot : Fin 2) :
    (incidence branches kind).lineOfEdge ((incidence branches kind).portEdge (rootPort branches kind false slot)) =
      (incidence branches kind).lineOfEdge ((incidence branches kind).portEdge (rootPort branches kind true slot)) :=
  (congrArg (incidence branches kind).lineOfEdge (portEdge_read branches kind (.inl (false, slot)))).trans
    ((root_serial branches kind slot).2.2.trans
      (congrArg (incidence branches kind).lineOfEdge (portEdge_read branches kind (.inl (true, slot)))).symm)

private theorem root_exhaustive (top : Bool) (port : (incidence branches kind).Port)
    (member : port ∈ (incidence branches kind).portsAtAtomOnSide
      (intrinsic branches kind) (if top then .top else .bottom)) :
    port = rootPort branches kind top 0 ∨ port = rootPort branches kind top 1 := by
  obtain ⟨port, rfl⟩ := (portEquiv branches).surjective port
  have parts := (RawIncidence.mem_portsAtAtomOnSide _ _ _ _).mp member
  have atomEq : portAtom branches port = .inl () :=
    (atomEquiv branches).injective ((portAtom_read branches kind port).symm.trans
      (parts.1.trans (intrinsicRootAtom branches kind)))
  have side := (portSide_read branches kind port).symm.trans parts.2
  cases port with
  | inr original => cases atomEq
  | inl coordinate =>
      obtain ⟨actualTop, slot⟩ := coordinate
      have equal : actualTop = top := by cases actualTop <;> cases top <;> simp_all [portSide]
      subst actualTop
      fin_cases slot
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The actual four new root ports, ordered by the first incoming particle.
Membership, serial pairing and exhaustive port coverage are all proved. -/
def branchPresentation : (incidence branches kind).Definition73AtomBranchPresentation (intrinsic branches kind) where
  bottomFirst := rootPort branches kind false 0
  bottomSecond := rootPort branches kind false 1
  topFirst := rootPort branches kind true 0
  topSecond := rootPort branches kind true 1
  bottomFirst_mem := root_mem branches kind false 0
  bottomSecond_mem := root_mem branches kind false 1
  topFirst_mem := root_mem branches kind true 0
  topSecond_mem := root_mem branches kind true 1
  bottomFirst_ne_second := root_ne branches kind false
  topFirst_ne_second := root_ne branches kind true
  first_serial := ⟨root_mem branches kind false 0, root_mem branches kind true 0, root_owner branches kind 0⟩
  second_serial := ⟨root_mem branches kind false 1, root_mem branches kind true 1, root_owner branches kind 1⟩
  bottom_exhaustive := root_exhaustive branches kind false
  top_exhaustive := root_exhaustive branches kind true

/-- The original intrinsic root presentation has exactly the supplied
ordered branches; no residual direct/swap ambiguity remains. -/
theorem branchPresentation_eq : branchPresentation branches kind = (member branches kind).rootPresentation := by
  apply (member branches kind).rootPresentation_unique
  have rootEq := intrinsicRootLine branches kind
  have topEq := congrArg (fun line =>
    ((molecule branches kind).wellFormed.lineEndWellFormed.topEndOf line).val) rootEq
  have topRead : ((molecule branches kind).wellFormed.lineEndWellFormed.topEndOf
      ((molecule branches kind).section14RootLine (uniqueRoot branches kind))).val = newTopEdge branches kind 0 :=
    topEq.trans (topEnd_root_read branches kind 0)
  exact (portEdge_read branches kind (.inl (true, 0))).trans topRead.symm

end
end Boltzmann.Molecule.Section14Graft
