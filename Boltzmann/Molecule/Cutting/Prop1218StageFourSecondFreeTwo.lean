module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeLaterState
public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreePorts
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular

/-!
# Original degrees and Two shape for actual later standalone pieces

Every atom of a later native piece has its original degree. A native Two
singleton also retains the original shape: the C-fixed-side condition is
transported through the proved actual port correspondence and later
C-fixed law, while original regularity handles the O condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Degree of any native piece at a surviving atom equals the degree of
its literally decoded original piece at the same later original state. -/
theorem p1218_stageFour_second_free_piece_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S A D : Finset data.incidence.Atom) (inside : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let decode := fun a : G.incidence.Atom => (atomsF (atomsG a).val).val
    ∀ (B : Finset G.incidence.Atom) (a : G.incidence.Atom), a ∈ B → decode a ∉ D →
      G.incidence.pieceDegree (Finset.univ.filter (fun b => decode b ∉ D)) B a =
        M.pieceDegree (S \ D) (B.image decode) (decode a) := by
  classical
  intro M F wfF atomsF T G atomsG decode B a member survives
  let wfG := generalCutOutputData_wellFormed F wfF T true
  have regularF := generalCutOutputData_isRegular data wf Sᶜ regular false
  have regularG := generalCutOutputData_isRegular F wfF T regularF true
  rw [G.incidence.pieceDegree_eq_degreeIn wfG.linePathWellFormed regularG member,
    M.pieceDegree_eq_degreeIn wf.linePathWellFormed regular
      (Finset.mem_image.mpr ⟨a, member, rfl⟩)]
  exact p1218_stageFour_second_free_degree_sdiff data wf regular S A D inside a survives

/-- A Two singleton in a later state of the same actual standalone output
is an original Two singleton under the literal atom decoder. -/
theorem p1218_stageFour_second_free_twoAt
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S A D : Finset data.incidence.Atom) (insideA : A ⊆ S) (insideD : D ⊆ A) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf Sᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let atomsG := generalCutOutputAtomEquiv F wfF T true
    let decode := fun a : G.incidence.Atom => (atomsF (atomsG a).val).val
    ∀ a : G.incidence.Atom, decode a ∉ D →
      G.incidence.PieceIsTwoAt (Finset.univ.filter (fun b => decode b ∉ D)) {a} a →
        M.PieceIsTwoAt (S \ D) {decode a} (decode a) := by
  classical
  intro M F wfF atomsF T G atomsG decode a survives two
  let wfG := generalCutOutputData_wellFormed F wfF T true
  let portsF := generalCutOutputPortEquiv data wf Sᶜ false
  let portsG := generalCutOutputPortEquiv F wfF T true
  let V := Finset.univ.filter (fun b : G.incidence.Atom => decode b ∉ D)
  have regularF := generalCutOutputData_isRegular data wf Sᶜ regular false
  have regularG := generalCutOutputData_isRegular F wfF T regularF true
  obtain ⟨atoms, ports, identity, kinds, owners, _, sameC, _, _⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular S A insideA
  obtain ⟨_, ownerF, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  obtain ⟨_, ownerG, _, _, _⟩ := p1218_actual_output_literal_decoders F wfF T true
  have literalOwner (p : G.incidence.Port) :
      M.portAtom (portsF (portsG p).val).val = decode (G.incidence.portAtom p) :=
    (ownerF (portsG p).val).trans (congrArg (fun b => (atomsF b).val) (ownerG p))
  have selected : decode a ∈ A := by
    have same : (atoms a).val = decode a := identity a
    rw [← same]
    exact (atoms a).property
  have degree : M.degreeIn (S \ D) (decode a) = 2 :=
    (p1218_stageFour_second_free_degree_sdiff data wf regular S A D insideD a survives).symm.trans
      ((G.incidence.pieceDegree_eq_degreeIn wfG.linePathWellFormed regularG
        (Finset.mem_singleton_self a)).symm.trans two.1)
  apply M.pieceIsTwoAt_of_degreeIn_two wf.linePathWellFormed wf.parentAcyclic regular
    (Finset.mem_sdiff.mpr ⟨insideA selected, survives⟩) degree
  intro hC
  have nativeKind : G.incidence.atomKind a = .C :=
    (kinds a).trans ((congrArg M.atomKind (identity a)).trans hC)
  have liftFixed (q : M.Port) (qOwner : M.portAtom q = decode a)
      (qFixed : M.portForm (S \ D) q = .nonemptyEnd .fixed) :
      ∃ p : G.incidence.Port, G.incidence.portAtom p = a ∧
        p ∈ G.incidence.fixedPiecePortsAt V {a} a ∧ G.incidence.portSide p = M.portSide q := by
    let p := ports.symm ⟨q, qOwner ▸ selected⟩
    have decoded : (ports p).val = q :=
      congrArg Subtype.val (ports.apply_symm_apply ⟨q, qOwner ▸ selected⟩)
    have pOwner : G.incidence.portAtom p = a := by
      apply atoms.injective
      apply Subtype.ext
      exact (owners p).symm.trans
        ((congrArg M.portAtom decoded).trans (qOwner.trans (identity a).symm))
    have literalKind : M.atomKind (M.portAtom (portsF (portsG p).val).val) = .C := by
      rw [literalOwner, pOwner]
      exact hC
    have literal : (portsF (portsG p).val).val = q :=
      (sameC p literalKind).1.symm.trans decoded
    have fixed : G.incidence.portForm V p = .nonemptyEnd .fixed := by
      apply (p1218_stageFour_second_free_cPort_fixed_sdiff_iff
        data wf S A D insideD p ?_ literalKind).mpr
      · rwa [literal]
      · rw [literal, qOwner]
        exact survives
    have member : p ∈ G.incidence.fixedPiecePortsAt V {a} a := by
      rw [G.incidence.fixedPiecePortsAt_eq wfG.linePathWellFormed regularG
        (Finset.mem_singleton_self a)]
      exact (G.incidence.mem_fixedPortsIn _ _ _).mpr ⟨pOwner, fixed⟩
    exact ⟨p, pOwner, member, (sameC p literalKind).2.trans (congrArg M.portSide decoded)⟩
  rcases two.2.1 nativeKind with top | bottom
  · refine ⟨.top, fun q qOwner qFixed => ?_⟩
    obtain ⟨p, _, member, side⟩ := liftFixed q qOwner qFixed
    exact side.symm.trans (top p member)
  · refine ⟨.bottom, fun q qOwner qFixed => ?_⟩
    obtain ⟨p, _, member, side⟩ := liftFixed q qOwner qFixed
    exact side.symm.trans (bottom p member)

end Boltzmann.Molecule.RawIncidence
