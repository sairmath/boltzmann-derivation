module

public import Boltzmann.Molecule.Section14ActualFixedThreePhase
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Cutting.Prop125Choice3

/-!
# The original external Three witness is legal after the actual fixed cut

At a degree-three atom the original fixed port is unique. The actual fixed
port lies on that same original maximal ov-segment, even if its O-side
reverses. A different original free port, nonserial with the fixed port at
O-atoms, therefore stays different and nonserial with the actual fixed
port. This is the external-edge exclusion used by Section 14's near gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents
noncomputable section

/-- The original free/nonserial witness remains outside the actual fixed
serial pair after the earlier cut and all recorded later deletions. -/
theorem section14_actual_three_external_port_legal (data : MoleculeData)
    (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S D : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    let V := Finset.univ.filter (fun a => (atoms a).val ∉ D)
    ∀ (p q : F.incidence.Port), F.incidence.portAtom q = F.incidence.portAtom p →
      M.portAtom (ports p).val ∉ D →
      F.incidence.portForm V p = .nonemptyEnd .fixed →
      ∀ f : M.Port, M.portAtom f = M.portAtom (ports p).val →
      M.portForm (S \ D) f = .nonemptyEnd .fixed →
      M.degreeIn (S \ D) (M.portAtom f) = 3 →
      M.portForm (S \ D) (ports q).val ≠ .nonemptyEnd .fixed →
      (M.atomKind (M.portAtom f) = .O → ¬ M.SerialPortsAt (ports q).val f) →
      q ≠ p ∧ (F.incidence.atomKind (F.incidence.portAtom q) = .O →
        ¬ F.incidence.SerialPortsAt q p) := by
  intro M F atoms ports V p q sameAtom survives nativeFixed f owner originalFixed degree free nonserial
  obtain ⟨r, rOwner, rFixed, segment, _phase⟩ :=
    section14_actual_fixed_port_witness data wf regular S D p survives nativeFixed
  have count := M.degreeIn_add_card_fixedPortsIn wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts (S \ D) (M.portAtom f)
  have one : (M.fixedPortsIn (S \ D) (M.portAtom f)).card ≤ 1 := by omega
  have memberR : r ∈ M.fixedPortsIn (S \ D) (M.portAtom f) :=
    (M.mem_fixedPortsIn _ _ _).mpr ⟨rOwner.trans owner.symm, rFixed⟩
  have memberF : f ∈ M.fixedPortsIn (S \ D) (M.portAtom f) :=
    (M.mem_fixedPortsIn _ _ _).mpr ⟨rfl, originalFixed⟩
  have same : r = f := Finset.card_le_one.mp one r memberR f memberF
  subst r
  have decoded := p1218_actual_output_literal_decoders data wf Sᶜ false
  have qOwner : M.portAtom (ports q).val = M.portAtom f :=
    (decoded.2.1 q).trans ((congrArg (fun a => (atoms a).val) sameAtom).trans
      ((decoded.2.1 p).symm.trans owner.symm))
  have notSame : ¬ M.SameMaximalOvSegment (M.portEdge (ports q).val) (M.portEdge f) := by
    intro equivalent
    rcases M.eq_or_serialPortsAt_of_sameMaximalOvSegment wf.linePathWellFormed
      wf.parentAcyclic qOwner equivalent with equal | ⟨kind, serial⟩
    · exact free (equal ▸ originalFixed)
    · exact nonserial (qOwner ▸ kind) serial
  constructor
  · intro equal
    subst q
    exact notSame segment
  · intro kind serial
    have oldKind : M.atomKind (M.portAtom (ports q).val) = .O := by
      rw [decoded.2.1 q]
      exact (decoded.1 _).symm.trans kind
    have first := M.sameMaximalOvSegment_of_serialPortsAt oldKind
      ((decoded.2.2.2.2 q p).mp serial)
    exact notSame (M.sameMaximalOvSegment_trans first segment)

end
end Boltzmann.Molecule.RawIncidence
