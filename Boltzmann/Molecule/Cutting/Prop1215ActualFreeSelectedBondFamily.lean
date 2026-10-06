module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeSelectedBonds

/-!
# Literal transport of an original selected bond family

Lift an injective original bond family whose two endpoints are retained
to the same actual free output. Both original ports and both original
endpoints are read exactly. The original bottom-port edge reader proves
the lifted family injective, without needing convexity of the selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- An injective original bond family with retained endpoints has an
injective actual free-output lift preserving both literal ports and atoms. -/
theorem q1215_actual_free_selected_bond_family
    (data : MoleculeData) (wf : data.WellFormed) (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) {ι : Type} (original : ι ↪ data.incidence.BondEdge)
    (parents : ∀ i, hbond.parentAtom (original i) ∈ A)
    (children : ∀ i, hbond.childAtom (original i) ∈ A) :
    let free := generalCutOutputData data wf A true
    let native := (generalCutOutputData_wellFormed data wf A true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf A true
    let ports := generalCutOutputPortEquiv data wf A true
    ∃ lift : ι ↪ free.incidence.BondEdge,
      ∀ i, (ports (native.portOnSide (lift i) .bottom)).val = hbond.portOnSide (original i) .bottom ∧
        (ports (native.portOnSide (lift i) .top)).val = hbond.portOnSide (original i) .top ∧
        (atoms (native.parentAtom (lift i))).val = hbond.parentAtom (original i) ∧
        (atoms (native.childAtom (lift i))).val = hbond.childAtom (original i) := by
  intro free native atoms ports
  have existsBond (i : ι) := p1218_actual_free_selected_bond data wf hbond A (original i) (parents i) (children i)
  let choose : ι → free.incidence.BondEdge := fun i => (existsBond i).choose
  have spec (i : ι) := (existsBond i).choose_spec
  have injective : Function.Injective choose := by
    intro i j same
    have portEq : hbond.portOnSide (original i) .bottom = hbond.portOnSide (original j) .bottom :=
      (spec i).1.symm.trans ((congrArg (fun e => (ports (native.portOnSide e .bottom)).val) same).trans (spec j).1)
    apply original.injective
    apply Subtype.ext
    exact (hbond.portEdge_portOnSide (original i) .bottom).symm.trans
      ((congrArg data.incidence.portEdge portEq).trans (hbond.portEdge_portOnSide (original j) .bottom))
  exact ⟨⟨choose, injective⟩, spec⟩

end Boltzmann.Molecule.RawIncidence
