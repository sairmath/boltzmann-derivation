module

public import Boltzmann.Molecule.ActualDeletedSelectedPortFiber
public import Boltzmann.Molecule.ActualDeletedFreeCutEdges
public import Boltzmann.Molecule.EdgeEquivOfPortKernel

/-!
# Actual free-output edge carrier after deleting an unselected O site

Every free-output port is selected and hence retained. The actual output
port equivalence has the exact port-edge kernel proved for the whole cut.
The existing nonempty-edge quotient construction therefore applies without
a supplied kernel or alignment premise. Its missing empty complement is
exactly the two certified replacement edges when their splice is empty.

The final equivalence is source free-output edges PLUS that explicit new
empty summand, onto target free-output edges. Port incidence and both empty
readers are literal. No edge-form, owner, anchor, link or measure equivalence
is inferred from port fibers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFreeEdgeEquiv

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutLinePath
open ActualDeletedCutAtomPortEquiv ActualDeletedSelectedPortFiber ActualDeletedFreeCutEdges

noncomputable section
attribute [local instance] Classical.propDecidable

private theorem free_port_selected (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (port : (generalCutOutputData data wf selection true).incidence.Port) :
    data.incidence.portAtom (generalCutOutputPortEquiv data wf selection true port).val ∈ selection :=
  of_decide_eq_true (generalCutOutputPortEquiv data wf selection true port).property

private theorem free_port_retained {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (port : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Port) :
    source.incidence.portAtom
      (generalCutOutputPortEquiv source deletion.sourceWellFormed selection true port).val ≠
        deletion.site.atom := by
  intro same
  exact outside (same ▸ free_port_selected source deletion.sourceWellFormed selection port)

/-- All actual free-output ports survive; no retention oracle is supplied. -/
def freeCutPortEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) :
    (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Port ≃
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence.Port where
  toFun port := cutRetainedPortEquiv deletion selection true
    ⟨port, free_port_retained deletion selection outside port⟩
  invFun port := ((cutRetainedPortEquiv deletion selection true).symm port).val
  left_inv port := congrArg Subtype.val
    ((cutRetainedPortEquiv deletion selection true).symm_apply_apply
      ⟨port, free_port_retained deletion selection outside port⟩)
  right_inv port := (cutRetainedPortEquiv deletion selection true).apply_symm_apply port

/-- The exact original-port decoder, not a cardinality identification. -/
theorem freeCutPortEquiv_decode {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (port : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Port) :
    (generalCutOutputPortEquiv target deletion.targetWellFormed
      (targetSelection deletion selection) true (freeCutPortEquiv deletion selection outside port)).val =
    deletion.portEquiv
      ⟨(generalCutOutputPortEquiv source deletion.sourceWellFormed selection true port).val,
        free_port_retained deletion selection outside port⟩ :=
  cutRetainedPortEquiv_decode deletion selection true
    ⟨port, free_port_retained deletion selection outside port⟩

private theorem output_portEdge_decode (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (port : (generalCutOutputData data wf selection true).incidence.Port) :
    (generalCutOutputEdgeEquiv data wf selection true
      ((generalCutOutputData data wf selection true).incidence.portEdge port)).val =
    (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge
      (generalCutOutputPortEquiv data wf selection true port).val := by
  let realization := generalCutOutputRealization data wf selection true
  have mapped := realization.portEdge_map (realization.portEquiv.symm port)
  rw [realization.portEquiv.apply_symm_apply] at mapped
  have same := congrArg (fun edge :
    (generalCutOutputData data wf selection true).incidence.Edge =>
      (realization.edgeEquiv.symm edge).val)
    mapped
  change (realization.edgeEquiv.symm
    ((generalCutOutputData data wf selection true).incidence.portEdge port)).val =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge
        (realization.portEquiv.symm port).val
  exact same.trans (congrArg Subtype.val
    (realization.edgeEquiv.symm_apply_apply (realization.portEquiv.symm port).edge))

private theorem output_port_fiber_iff (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom)
    (first last : (generalCutOutputData data wf selection true).incidence.Port) :
    (generalCutOutputData data wf selection true).incidence.portEdge first =
        (generalCutOutputData data wf selection true).incidence.portEdge last ↔
    (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge
        (generalCutOutputPortEquiv data wf selection true first).val =
      (generalCutIncidence wf.linePathWellFormed wf.parentAcyclic selection).portEdge
        (generalCutOutputPortEquiv data wf selection true last).val := by
  constructor
  · intro same
    have decoded := congrArg (fun edge =>
      (generalCutOutputEdgeEquiv data wf selection true edge).val) same
    exact (output_portEdge_decode data wf selection first).symm.trans
      (decoded.trans (output_portEdge_decode data wf selection last))
  · intro same
    apply (generalCutOutputEdgeEquiv data wf selection true).injective
    apply Subtype.ext
    exact (output_portEdge_decode data wf selection first).trans
      (same.trans (output_portEdge_decode data wf selection last).symm)

private theorem free_port_kernel {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (first last : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Port) :
    (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge first =
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge last ↔
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.portEdge
        (freeCutPortEquiv deletion selection outside first) =
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.portEdge
        (freeCutPortEquiv deletion selection outside last) := by
  rw [output_port_fiber_iff source deletion.sourceWellFormed selection first last,
    output_port_fiber_iff target deletion.targetWellFormed (targetSelection deletion selection)
      (freeCutPortEquiv deletion selection outside first)
      (freeCutPortEquiv deletion selection outside last),
    freeCutPortEquiv_decode, freeCutPortEquiv_decode]
  exact (retained_selected_port_fiber_iff deletion selection outside
    ⟨_, free_port_retained deletion selection outside first⟩
    ⟨_, free_port_retained deletion selection outside last⟩
    (free_port_selected source deletion.sourceWellFormed selection first)
    (free_port_selected source deletion.sourceWellFormed selection last)).symm

/-- The actual nonempty free-output carrier equivalence, with its two-way
port kernel derived from the certified deletion and actual cut. -/
def deletedFreeCutNonemptyEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) :
    {edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge //
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edgeForm edge ≠
        .emptyEnd} ≃
    {edge : (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence.Edge //
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence.edgeForm edge ≠ .emptyEnd} :=
  RawIncidence.nonemptyEdgeEquivOfPortKernel _ _
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed selection true).linePathWellFormed
    (generalCutOutputData_wellFormed target deletion.targetWellFormed
      (targetSelection deletion selection) true).linePathWellFormed
    (freeCutPortEquiv deletion selection outside) (free_port_kernel deletion selection outside)

private theorem nonempty_portEdge {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (port : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Port) :
    (deletedFreeCutNonemptyEquiv deletion selection outside
      ⟨(generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge port,
        RawIncidence.portEdge_ne_emptyEnd _
          (generalCutOutputData_wellFormed source deletion.sourceWellFormed selection true).linePathWellFormed
          port⟩).val =
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence.portEdge
          (freeCutPortEquiv deletion selection outside port) :=
  RawIncidence.nonemptyEdgeEquivOfPortKernel_portEdge _ _
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed selection true).linePathWellFormed
    (generalCutOutputData_wellFormed target deletion.targetWellFormed
      (targetSelection deletion selection) true).linePathWellFormed
    (freeCutPortEquiv deletion selection outside) (free_port_kernel deletion selection outside) port

private def putExtraWithEmpty (α β γ : Type*) : (α ⊕ β) ⊕ γ ≃ (α ⊕ γ) ⊕ β where
  toFun
    | Sum.inl (Sum.inl empty) => Sum.inl (Sum.inl empty)
    | Sum.inl (Sum.inr nonempty) => Sum.inr nonempty
    | Sum.inr extra => Sum.inl (Sum.inr extra)
  invFun
    | Sum.inl (Sum.inl empty) => Sum.inl (Sum.inl empty)
    | Sum.inl (Sum.inr extra) => Sum.inr extra
    | Sum.inr nonempty => Sum.inl (Sum.inr nonempty)
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

/-- Full actual edge carrier, including the genuinely new free/free empty
splice outputs as an explicit disjoint summand. No isolated edge is dropped. -/
def deletedFreeCutEdgeEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) :
    (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} ≃
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Edge :=
  (Equiv.sumCongr
    (Equiv.sumCompl (fun edge :
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge =>
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edgeForm edge =
        .emptyEnd)).symm (Equiv.refl _)).trans
    ((putExtraWithEmpty _ _ _).trans
      ((Equiv.sumCongr (deletedFreeCutEmptyEquiv deletion selection)
        (deletedFreeCutNonemptyEquiv deletion selection outside)).trans
        (Equiv.sumCompl (fun edge :
          (generalCutOutputData target deletion.targetWellFormed
            (targetSelection deletion selection) true).incidence.Edge =>
          (generalCutOutputData target deletion.targetWellFormed
            (targetSelection deletion selection) true).incidence.edgeForm edge = .emptyEnd))))

/-- The constructed full equivalence commutes with every actual incident
port, independently of the representative used for its nonempty fiber. -/
theorem deletedFreeCutEdgeEquiv_portEdge {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (port : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Port) :
    deletedFreeCutEdgeEquiv deletion selection outside
      (Sum.inl ((generalCutOutputData source deletion.sourceWellFormed selection true).incidence.portEdge
        port)) =
    (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.portEdge
        (freeCutPortEquiv deletion selection outside port) := by
  have nonempty := RawIncidence.portEdge_ne_emptyEnd _
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed selection true).linePathWellFormed
    port
  simp only [deletedFreeCutEdgeEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_symm_apply_of_neg
      (p := fun edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge =>
        (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edgeForm edge = .emptyEnd)
      nonempty, putExtraWithEmpty]
  exact nonempty_portEdge deletion selection outside port

/-- The old empty branch is exactly the previously proved literal original
empty decoder followed by the certified deletion edgeMap. -/
theorem deletedFreeCutEdgeEquiv_old_empty {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (edge : {edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge //
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edgeForm edge =
        .emptyEnd}) :
    deletedFreeCutEdgeEquiv deletion selection outside (Sum.inl edge.val) =
      (deletedFreeCutEmptyEquiv deletion selection (Sum.inl edge)).val := by
  simp only [deletedFreeCutEdgeEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.sumCompl_symm_apply_of_pos
      (p := fun edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge =>
        (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.edgeForm edge = .emptyEnd)
      edge.property, putExtraWithEmpty]
  rfl

/-- A new empty edge is exactly its supplied replacement branch. Together
with C2154's new decoder this retains the literal first/second label. -/
theorem deletedFreeCutEdgeEquiv_new_empty {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (edge : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd}) :
    deletedFreeCutEdgeEquiv deletion selection outside (Sum.inr edge) =
      (deletedFreeCutEmptyEquiv deletion selection (Sum.inr edge)).val := rfl

end

end Boltzmann.Molecule.ActualDeletedFreeEdgeEquiv
