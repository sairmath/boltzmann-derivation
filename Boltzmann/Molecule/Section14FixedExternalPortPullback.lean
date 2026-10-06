module

public import Boltzmann.Molecule.Section14ActualThreeExternalPort

/-!
# Preserve the external near port through an actual fixed branch

The recorded original state is pulled back literally. The degree-three
fixed-port witness proves that an original free port outside the fixed O
serial pair stays admissible after the actual fixed cut. This is the
recursive port condition required by the Section 14 external position gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents
noncomputable section

/-- The actual fixed branch preserves the original external-port exclusion
at the SAME remaining state, including possible reversal of the fixed O port. -/
theorem section14_fixed_external_port_pullback
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S V : Finset data.incidence.Atom) (inside : V ⊆ S) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    let W := Finset.univ.filter (fun a => (atoms a).val ∈ V)
    ∀ q : F.incidence.Port,
      M.portAtom (ports q).val ∈ V →
      M.degreeIn V (M.portAtom (ports q).val) = 3 →
      M.portForm V (ports q).val ≠ .nonemptyEnd .fixed →
      (∀ f : M.Port, M.portAtom f = M.portAtom (ports q).val →
        M.portForm V f = .nonemptyEnd .fixed →
        M.atomKind (M.portAtom (ports q).val) = .O → ¬ M.SerialPortsAt (ports q).val f) →
      F.incidence.portForm W q ≠ .nonemptyEnd .fixed ∧
      ∀ p : F.incidence.Port, F.incidence.portAtom p = F.incidence.portAtom q →
        F.incidence.portForm W p = .nonemptyEnd .fixed →
        F.incidence.atomKind (F.incidence.portAtom q) = .O → ¬ F.incidence.SerialPortsAt q p := by
  intro M F atoms ports W q member degree free nonserial
  have selected (a : F.incidence.Atom) : (atoms a).val ∈ S := by
    simpa using (atoms a).property
  have nativeState : Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∉ S \ V) = W := by
    ext a
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, not_not]
  have originalState : S \ (S \ V) = V := Finset.sdiff_sdiff_eq_self inside
  have owners := (p1218_actual_output_literal_decoders data wf Sᶜ false).2.1
  have legal (p : F.incidence.Port) (same : F.incidence.portAtom p = F.incidence.portAtom q)
      (fixed : F.incidence.portForm W p = .nonemptyEnd .fixed) :
      q ≠ p ∧ (F.incidence.atomKind (F.incidence.portAtom q) = .O →
        ¬ F.incidence.SerialPortsAt q p) := by
    have originalOwner : M.portAtom (ports p).val = M.portAtom (ports q).val :=
      (owners p).trans ((congrArg (fun a => (atoms a).val) same).trans (owners q).symm)
    have survives : M.portAtom (ports p).val ∉ S \ V := by
      rw [originalOwner]
      exact fun removed => (Finset.mem_sdiff.mp removed).2 member
    have actualFixed : F.incidence.portForm
        (Finset.univ.filter (fun a => (atoms a).val ∉ S \ V)) p = .nonemptyEnd .fixed :=
      nativeState.symm ▸ fixed
    obtain ⟨f, fOwner, fFixed, _, _⟩ :=
      section14_actual_fixed_port_witness data wf regular S (S \ V) p survives actualFixed
    have fAt : M.portAtom f = M.portAtom (ports q).val := fOwner.trans originalOwner
    apply section14_actual_three_external_port_legal data wf regular S (S \ V)
      p q same.symm survives actualFixed f fOwner fFixed
    · change M.degreeIn (S \ (S \ V)) (M.portAtom f) = 3
      rw [originalState, fAt]
      exact degree
    · simpa only [originalState] using free
    · intro isO
      apply nonserial f fAt
      · simpa only [originalState] using fFixed
      · exact fAt ▸ isO
  refine ⟨fun fixed => (legal q rfl fixed).1 rfl, ?_⟩
  intro p same fixed
  exact (legal p same fixed).2

end
end Boltzmann.Molecule.RawIncidence
