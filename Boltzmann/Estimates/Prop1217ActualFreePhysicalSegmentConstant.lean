module

public import Boltzmann.Molecule.ActualCutClassReflection
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData
public import Boltzmann.Molecule.Cutting.Prop122Four

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents OvSegment.GeneralCutPhaseReader

/-- The actual free output inherits the original physical segment
constraint through the existing all-edge cut reader. -/
theorem q1217_actual_free_physical_segment_constant
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    {d : ℕ} (D : data.incidence.SplittingData d) (agree : D.AgreesOnSegments) :
    let F := generalCutOutputData data wf A true
    let nativeD := p1218_actual_output_splittingData data wf A true D
    F.incidence.SegmentConstant
      {((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)} := by
  intro F nativeD z member e f same
  have point := Set.mem_singleton_iff.mp member
  subst z
  let R := generalCutOutputRealization data wf A true
  have phase (edge : F.incidence.Edge) :
      (nativeD.x edge, nativeD.v edge) =
        (D.x (ActualCutClassReflection.originalEdge wf.linePathWellFormed wf.parentAcyclic A
          (R.edgeEquiv.symm edge).val),
         D.v (ActualCutClassReflection.originalEdge wf.linePathWellFormed wf.parentAcyclic A
          (R.edgeEquiv.symm edge).val)) := by
    exact (p1218_actual_output_splittingData_phase data wf A true D edge).trans
      (ActualCutClassReflection.phaseReader_eq_original wf.linePathWellFormed wf.parentAcyclic
        A (R.edgeEquiv.symm edge).val d (fun a => (D.x a, D.v a)))
  have originalSame := ActualCutClassReflection.originalEdge_sameClass
    wf.linePathWellFormed wf.parentAcyclic A (R.sameMaximalOvSegment_reflect same)
  exact (phase e).trans ((Prod.ext (agree _ _ originalSame).1
    (agree _ _ originalSame).2).trans (phase f).symm)

end Boltzmann.HardSphere
