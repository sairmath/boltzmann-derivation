module

public import Boltzmann.Molecule.Section14GraftRawIncidence

/-! # Proposition 14.4: exact atom valences of the original root graft -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind)

private def branchPorts (branch : Section14TreeBranchClass)
    (atom : Section14GraftBranch.Atom branch) (side : Side) : Finset (Section14GraftBranch.Port branch) :=
  Finset.univ.filter fun port => Section14GraftBranch.portAtom branch port = atom ∧
    Section14GraftBranch.portSide branch port = side

private theorem branchPorts_card (branch : Section14TreeBranchClass)
    (atom : Section14GraftBranch.Atom branch) (side : Side) :
    (branchPorts branch atom side).card = 2 := by
  cases branch with
  | none => exact Empty.elim atom
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      have same : branchPorts (some ⟨n, treeClass⟩) atom side =
          treeClass.out.1.data.incidence.portsAtAtomOnSide atom side := by
        ext port
        simp only [branchPorts, Finset.mem_filter, Finset.mem_univ, true_and,
          Section14GraftBranch.portAtom, Section14GraftBranch.portSide]
        exact (treeClass.out.1.data.incidence.mem_portsAtAtomOnSide atom side port).symm
      rw [same]
      cases side with
      | bottom => exact treeClass.out.1.wellFormed.atomsHaveTwoBottomPorts atom
      | top => exact treeClass.out.1.wellFormed.atomsHaveTwoTopPorts atom

private theorem rootPorts (top : Bool) :
    (incidence branches kind).portsAtAtomOnSide (atomEquiv branches (.inl ()))
        (if top then .top else .bottom) =
      Finset.univ.image (fun slot : Fin 2 => portEquiv branches (.inl (top, slot))) := by
  ext namedPort
  obtain ⟨port, rfl⟩ := (portEquiv branches).surjective namedPort
  rw [RawIncidence.mem_portsAtAtomOnSide, portAtom_read, portSide_read]
  change (atomEquiv branches (portAtom branches port) = atomEquiv branches (.inl ()) ∧
      portSide branches port = if top then .top else .bottom) ↔
    portEquiv branches port ∈ Finset.univ.image (fun slot : Fin 2 => portEquiv branches (.inl (top, slot)))
  rw [(atomEquiv branches).injective.eq_iff]
  cases port with
  | inl rootPort =>
      obtain ⟨side, slot⟩ := rootPort
      cases top <;> cases side <;>
        simp [portAtom, portSide, (portEquiv branches).injective.eq_iff]
  | inr branch =>
      obtain ⟨slot, port⟩ := branch
      simp [portAtom, (portEquiv branches).injective.eq_iff]

private theorem oldPorts (slot : Fin 2) (atom : Section14GraftBranch.Atom (branches slot)) (side : Side) :
    (incidence branches kind).portsAtAtomOnSide (atomEquiv branches (.inr ⟨slot, atom⟩)) side =
      (branchPorts (branches slot) atom side).image
        (fun port => portEquiv branches (.inr ⟨slot, port⟩)) := by
  ext namedPort
  obtain ⟨port, rfl⟩ := (portEquiv branches).surjective namedPort
  rw [RawIncidence.mem_portsAtAtomOnSide, portAtom_read, portSide_read]
  change (atomEquiv branches (portAtom branches port) = atomEquiv branches (.inr ⟨slot, atom⟩) ∧
      portSide branches port = side) ↔
    portEquiv branches port ∈ (branchPorts (branches slot) atom side).image
      (fun port => portEquiv branches (.inr ⟨slot, port⟩))
  rw [(atomEquiv branches).injective.eq_iff, Finset.mem_image]
  constructor
  · rintro ⟨atAtom, atSide⟩
    cases port with
    | inl rootPort => cases atAtom
    | inr branch =>
        obtain ⟨other, port⟩ := branch
        have equal : (⟨other, Section14GraftBranch.portAtom (branches other) port⟩ :
            Σ index, Section14GraftBranch.Atom (branches index)) = ⟨slot, atom⟩ := Sum.inr.inj atAtom
        have slots : other = slot := congrArg Sigma.fst equal
        subst other
        have atoms := eq_of_heq (Sigma.mk.inj equal).2
        refine ⟨port, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, atoms, atSide⟩
  · rintro ⟨original, member, equal⟩
    have named := (portEquiv branches).injective equal
    subst port
    have parts := (Finset.mem_filter.mp member).2
    exact ⟨congrArg (fun atom => (Sum.inr ⟨slot, atom⟩ : Atom branches)) parts.1, parts.2⟩

private theorem atomPorts_card (atom : (incidence branches kind).Atom) (side : Side) :
    ((incidence branches kind).portsAtAtomOnSide atom side).card = 2 := by
  obtain ⟨atom, rfl⟩ := (atomEquiv branches).surjective atom
  cases atom with
  | inl root =>
      cases root
      have injective (top : Bool) : Function.Injective
          (fun slot : Fin 2 => portEquiv branches (.inl (top, slot))) := by
        intro first second equal
        exact congrArg Prod.snd (Sum.inl.inj ((portEquiv branches).injective equal))
      cases side with
      | bottom =>
          rw [show Side.bottom = (if false then Side.top else Side.bottom) from rfl,
            rootPorts]
          change (Finset.univ.image (fun slot : Fin 2 => portEquiv branches (.inl (false, slot)))).card = 2
          rw [Finset.card_image_of_injective _ (injective false), Finset.card_univ]
          rfl
      | top =>
          rw [show Side.top = (if true then Side.top else Side.bottom) from rfl,
            rootPorts]
          change (Finset.univ.image (fun slot : Fin 2 => portEquiv branches (.inl (true, slot)))).card = 2
          rw [Finset.card_image_of_injective _ (injective true), Finset.card_univ]
          rfl
  | inr branch =>
      obtain ⟨slot, atom⟩ := branch
      rw [oldPorts]
      change ((branchPorts (branches slot) atom side).image
        (fun port => portEquiv branches (.inr ⟨slot, port⟩))).card = 2
      rw [Finset.card_image_of_injective]
      · exact branchPorts_card _ _ _
      · intro first second equal
        exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((portEquiv branches).injective equal))).2

/-- Every grafted atom has the paper's two actual top ports. -/
theorem atomsHaveTwoTopPorts : (incidence branches kind).AtomsHaveTwoTopPorts :=
  fun atom => atomPorts_card branches kind atom .top

/-- Every grafted atom has the paper's two actual bottom ports. -/
theorem atomsHaveTwoBottomPorts : (incidence branches kind).AtomsHaveTwoBottomPorts :=
  fun atom => atomPorts_card branches kind atom .bottom

/-- The actual incoming branch edge and its new top are serial at the
new root, with the original incoming particle owner on both sides. -/
theorem root_serial (slot : Fin 2) :
    (incidence branches kind).SerialAt (atomEquiv branches (.inl ()))
      (edgeEquiv branches (.inr ⟨slot, Section14GraftBranch.rootEdge (branches slot)⟩))
      (edgeEquiv branches (.inl slot)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [RawIncidence.edgeAtAtomOnSide_iff]
    exact ⟨portEquiv branches (.inl (false, slot)), portAtom_read _ _ _, portSide_read _ _ _, portEdge_read _ _ _⟩
  · rw [RawIncidence.edgeAtAtomOnSide_iff]
    exact ⟨portEquiv branches (.inl (true, slot)), portAtom_read _ _ _, portSide_read _ _ _, portEdge_read _ _ _⟩
  · rw [lineOfEdge_read, lineOfEdge_read]
    apply congrArg (lineEquiv branches)
    exact congrArg (fun line => (⟨slot, line⟩ : Line branches)) (Section14GraftBranch.rootEdge_owner _)

end
end Boltzmann.Molecule.Section14Graft
