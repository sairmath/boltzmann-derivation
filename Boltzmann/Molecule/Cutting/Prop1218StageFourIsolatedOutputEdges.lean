module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourIsolatedIncidence

/-!
# Literal edges and physical phases of both actual isolated outputs

The standalone component restriction supplies its exact retained whole-cut
edge subtype. Compose that decoder with the original whole-cut equivalence:
all native edges inject into original edges, preserving literal port incidence
and forms. Restrict the existing physical phase reader to that same subtype.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents
open OvSegment.GeneralCutLinePath OvSegment.GeneralCutPhaseReader

/-- Both actual standalone output edge carriers embed into the original
carrier by their actual component restriction and untouched edge naming. -/
noncomputable def p1218_stageFour_isolated_output_edges
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (side : Bool) :
    (generalCutOutputData data wf Aᶜ side).incidence.Edge ↪ data.incidence.Edge := by
  let original := p1218_stageFour_isolated_edge_equiv wf.linePathWellFormed wf.parentAcyclic
    hbond A boundary
  let retained := generalCutOutputEdgeEquiv data wf Aᶜ side
  exact {
    toFun := fun edge => original.symm (retained edge).val
    inj' := fun _ _ equal => retained.injective (Subtype.ext (original.symm.injective equal)) }

/-- The native edge at every output port decodes to its literal original edge. -/
theorem p1218_stageFour_isolated_output_edges_port
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (side : Bool) (port : (generalCutOutputData data wf Aᶜ side).incidence.Port) :
    p1218_stageFour_isolated_output_edges data wf hbond A boundary side
      ((generalCutOutputData data wf Aᶜ side).incidence.portEdge port) =
        data.incidence.portEdge (generalCutOutputPortEquiv data wf Aᶜ side port).val := by
  let R := generalCutOutputRealization data wf Aᶜ side
  let original := p1218_stageFour_isolated_edge_equiv wf.linePathWellFormed wf.parentAcyclic
    hbond A boundary
  have incident : (generalCutOutputData data wf Aᶜ side).incidence.portEdge port =
      R.edgeEquiv (R.portEquiv.symm port).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm port)
  change original.symm (R.edgeEquiv.symm
    ((generalCutOutputData data wf Aᶜ side).incidence.portEdge port)).val = _
  rw [incident, Equiv.symm_apply_apply]
  apply original.symm_apply_eq.mpr
  exact (p1218_stageFour_isolated_edge_equiv_port wf.linePathWellFormed wf.parentAcyclic
    hbond A boundary (R.portEquiv.symm port).val).symm

/-- Every native edge retains its original form, on either output side. -/
theorem p1218_stageFour_isolated_output_edges_form
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (side : Bool) (edge : (generalCutOutputData data wf Aᶜ side).incidence.Edge) :
    (generalCutOutputData data wf Aᶜ side).incidence.edgeForm edge =
      data.incidence.edgeForm
        (p1218_stageFour_isolated_output_edges data wf hbond A boundary side edge) := by
  let R := generalCutOutputRealization data wf Aᶜ side
  let original := p1218_stageFour_isolated_edge_equiv wf.linePathWellFormed wf.parentAcyclic
    hbond A boundary
  have native := R.edgeForm_map (R.edgeEquiv.symm edge)
  rw [Equiv.apply_symm_apply] at native
  have form := p1218_stageFour_isolated_edge_equiv_form wf.linePathWellFormed wf.parentAcyclic
    hbond A boundary (original.symm (R.edgeEquiv.symm edge).val)
  rw [Equiv.apply_symm_apply] at form
  exact native.trans form

/-- Restrict the existing whole-cut physical reader to the exact edge
subtype allocated to this actual standalone output. -/
noncomputable def p1218_actual_output_phase_reader
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d data.incidence) :
    Definition73AllEdgePhaseConfiguration d (generalCutOutputData data wf selection side).incidence :=
  fun edge => generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d source
    (generalCutOutputEdgeEquiv data wf selection side edge).val

/-- On an isolated cut this actual output reader agrees at every native
edge with its literal original phase. No native phase certificate is assumed. -/
theorem p1218_stageFour_isolated_output_phase_reader
    (data : MoleculeData) (wf : data.WellFormed)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = ∅)
    (side : Bool) (d : ℕ) (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (edge : (generalCutOutputData data wf Aᶜ side).incidence.Edge) :
    p1218_actual_output_phase_reader data wf Aᶜ side d source edge =
      source (p1218_stageFour_isolated_output_edges data wf hbond A boundary side edge) := by
  let original := p1218_stageFour_isolated_edge_equiv wf.linePathWellFormed wf.parentAcyclic
    hbond A boundary
  have phase := p1218_stageFour_isolated_phase_reader_edge wf.linePathWellFormed wf.parentAcyclic
    hbond A boundary d source (original.symm (generalCutOutputEdgeEquiv data wf Aᶜ side edge).val)
  rw [Equiv.apply_symm_apply] at phase
  exact phase

end Boltzmann.Molecule.RawIncidence
