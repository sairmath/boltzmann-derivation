module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourConvexPhase

/-!
# Physical splitting data on actual general-cut outputs

Positions and velocities are read by the existing physical cut reader.
Signed clocks, layers and component history retain their literal atom/port
identities. Initial links restrict to genuinely inherited original edges;
new affected-class copies are not assigned inherited links.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents OvSegment.GeneralCutRaw

/-- The source splitting data on an actual standalone output: physical
phase reading, literal clocks and history, and only inherited initial links. -/
noncomputable def p1218_actual_output_splittingData
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d) :
    (generalCutOutputData data wf selection side).incidence.SplittingData d := by
  classical
  let atoms := generalCutOutputAtomEquiv data wf selection side
  let ports := generalCutOutputPortEquiv data wf selection side
  let inherited (edge : (generalCutOutputData data wf selection side).incidence.Edge) :
      Option data.incidence.Edge :=
    match (generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic selection).symm
      (generalCutOutputEdgeEquiv data wf selection side edge).val with
    | Sum.inl original => some original.val
    | Sum.inr _ => none
  let phase := p1218_actual_output_phase_reader data wf selection side d (fun edge => (D.x edge, D.v edge))
  exact {
    eps := D.eps
    eps_pos := D.eps_pos
    x := fun edge => (phase edge).1
    v := fun edge => (phase edge).2
    t := fun atom => D.t (atoms atom).val
    initialLink := fun e f => ∃ e₀ f₀,
      inherited e = some e₀ ∧ inherited f = some f₀ ∧ D.initialLink e₀ f₀
    initialLink_symm := by
      rintro e f ⟨e₀, f₀, he, hf, linked⟩
      exact ⟨f₀, e₀, hf, he, D.initialLink_symm e₀ f₀ linked⟩
    precedesCut := fun S T => D.precedesCut (S.image fun a => (atoms a).val) (T.image fun a => (atoms a).val)
    freeEndOrBondIn := fun S p => D.freeEndOrBondIn (S.image fun a => (atoms a).val) (ports p).val
    layer := fun atom => D.layer (atoms atom).val }

/-- The generated output data uses the existing physical position and
velocity reader exactly, on every native edge of either output. -/
theorem p1218_actual_output_splittingData_phase
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge) :
    ((p1218_actual_output_splittingData data wf selection side D).x edge,
      (p1218_actual_output_splittingData data wf selection side D).v edge) =
      p1218_actual_output_phase_reader data wf selection side d (fun e => (D.x e, D.v e)) edge := rfl

end Boltzmann.Molecule.RawIncidence
