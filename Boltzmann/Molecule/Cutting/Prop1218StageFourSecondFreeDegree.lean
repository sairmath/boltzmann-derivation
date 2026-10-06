module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts

/-!
# Degrees on the second actual standalone free output

The actual owned-port correspondence identifies the nonfixed ports of
each native atom with the original selected atom's nonfixed piece ports.
Thus the second output's whole native carrier has the original current
state degrees. No degree comparison for the output is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- Every atom of the second actual standalone free output has precisely
its original current-state degree. The original identity is the composition
of the two literal atom decoders. -/
theorem p1218_stageFour_second_free_degree
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S A : Finset data.incidence.Atom) (inside : A ⊆ S) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    ∀ a : G.incidence.Atom, G.incidence.degreeIn Finset.univ a =
      M.degreeIn S (atomsF (atomsG a).val).val := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wf Sᶜ false
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
  let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
  let G := generalCutOutputData F wfF T true
  let atomsG := generalCutOutputAtomEquiv F wfF T true
  obtain ⟨atoms, ports, decode, _, owner, form, _, _, _⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular S A inside
  change ∀ a : G.incidence.Atom, G.incidence.degreeIn Finset.univ a =
    M.degreeIn S (atomsF (atomsG a).val).val
  intro a
  have portForm (p : G.incidence.Port) : G.incidence.portForm Finset.univ p =
      M.piecePortForm S A (ports p).val := by
    rw [G.incidence.portForm_of_intact (G.incidence.segmentIntact_univ _)]
    exact (form p).trans (CutComponent.piece_remainderOf_portForm M
      wf.linePathWellFormed wf.parentAcyclic regular S A (ports p).property)
  have membership (p : G.incidence.Port) :
      p ∈ G.incidence.nonFixedPortsIn Finset.univ a ↔
        (ports p).val ∈ M.nonFixedPiecePortsIn S A (atoms a).val := by
    rw [G.incidence.mem_nonFixedPortsIn, M.mem_nonFixedPiecePortsIn]
    have sameOwner : G.incidence.portAtom p = a ↔
        M.portAtom (ports p).val = (atoms a).val := by
      constructor
      · intro equal
        exact (owner p).trans (congrArg (fun b => (atoms b).val) equal)
      · intro equal
        apply atoms.injective
        exact Subtype.ext ((owner p).symm.trans equal)
    rw [sameOwner, portForm]
  have degree : G.incidence.degreeIn Finset.univ a =
      M.pieceDegree S A (atoms a).val := by
    apply Finset.card_bij (fun p _ => (ports p).val)
    · intro p member
      exact (membership p).mp member
    · intro p _ q _ equal
      exact ports.injective (Subtype.ext equal)
    · intro q member
      have qOwner := ((M.mem_nonFixedPiecePortsIn S A (atoms a).val q).mp member).1
      have selected : M.portAtom q ∈ A := qOwner ▸ (atoms a).property
      let p := ports.symm ⟨q, selected⟩
      have decoded : (ports p).val = q :=
        congrArg Subtype.val (ports.apply_symm_apply ⟨q, selected⟩)
      refine ⟨p, (membership p).mpr ?_, decoded⟩
      rwa [decoded]
  calc
    G.incidence.degreeIn Finset.univ a = M.pieceDegree S A (atoms a).val := degree
    _ = M.degreeIn S (atoms a).val :=
      M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular (atoms a).property
    _ = M.degreeIn S (atomsF (atomsG a).val).val := congrArg (M.degreeIn S) (decode a)

end Boltzmann.Molecule.RawIncidence
