module

public import Boltzmann.Molecule.Definition73ResidualDiracRawBoundary
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure

/-!
# Joint assembly of the independent residual-Dirac fibers

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the fixed-bottom construction in Proposition 7.5, printed pages 64--67.
The kernel constructed here has the independent residual-Dirac measure as
its actual value at every bottom tuple. Its measurability is proved from
the established pointwise identification with the actual raw kernel's
output-history image. The defining function is not that sequential kernel.

Ordinary volume on every actual bottom phase is then composed with this
kernel, retaining the bottom tuple and the entire atom-output history.
The inverse of the exact all-edge history chart transports this dependent
joint measure to the existing scheduled regular joint measure. Both zero
fibers and actual total masses are preserved; no extension or unit mass
is assumed, and no almost-everywhere choice of a bottom parameter is made.

Only the original bottom volume is ordinary volume in this construction.
No incoming-position volume is substituted under a singular prefix measure.
All bottom ends, including empty ends, original atom kinds, shared edges,
real times and diameters, dimensions and empty atom carriers remain.
There is no epsilon prefactor, arbitrary fixed-end integral, full equation
(7.6), physical indicator, grazing nullity or endpoint replacement claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- The actual value of this measurable kernel is the independently defined
residual-Dirac measure. The schedule is used only to prove measurability. -/
def definition73ResidualDiracKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73BottomEndPhaseConfiguration d M)
      (M.Atom → Definition73LocalPhaseTimeOutput d) where
  toFun := definition73FixedBottomResidualDiracMeasure hpath presentations epsilon
  measurable' := by
    have hread : Measurable
        (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2) :=
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable.snd
    have hfunction :
        (fun bottom : Definition73BottomEndPhaseConfiguration d M ↦
          definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom) =
        (fun bottom ↦
          ((schedule.definition73RawBottomBoundaryKernel presentations epsilon).map
            (fun state ↦
              (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2))
            bottom) := by
      funext bottom
      rw [Kernel.map_apply _ hread]
      exact (schedule.definition73RawBottomBoundaryKernel_map_outputs_eq_residualDiracMeasure
        hpath presentations epsilon bottom).symm
    change Measurable (fun bottom : Definition73BottomEndPhaseConfiguration d M ↦
      definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)
    rw [hfunction]
    exact Kernel.measurable _

/-- The independently defined kernel is exactly the actual raw boundary
kernel's original output-history image, pointwise at every bottom tuple. -/
theorem definition73ResidualDiracKernel_eq_raw_map
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    schedule.definition73ResidualDiracKernel (d := d) hpath presentations epsilon =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon).map
        (fun state ↦
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2) := by
  apply Kernel.ext
  intro bottom
  rw [Kernel.map_apply _
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable.snd]
  exact (schedule.definition73RawBottomBoundaryKernel_map_outputs_eq_residualDiracMeasure
    hpath presentations epsilon bottom).symm

/-- S-finiteness is inherited through the proved exact kernel identity;
no probability or uniform-mass hypothesis is added. -/
theorem isSFiniteKernel_definition73ResidualDiracKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel
      (schedule.definition73ResidualDiracKernel (d := d) hpath presentations epsilon) := by
  letI : IsSFiniteKernel
      (schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon) :=
    schedule.isSFiniteKernel_definition73RawBottomBoundaryKernel presentations epsilon
  rw [schedule.definition73ResidualDiracKernel_eq_raw_map hpath presentations epsilon]
  infer_instance

-- Match the existing all-bottom volume's derived finite carrier exactly.
-- This is only an enumeration instance, not a new volume or Haar instance.
attribute [local instance 2000] Fintype.ofFinite

/-- Compose the ordinary volume of every bottom phase with the independent
residual-Dirac kernel, keeping both the bottom tuple and the whole history. -/
def definition73ResidualDiracJointHistoryMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Measure (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :=
  (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) ⊗ₘ
    schedule.definition73ResidualDiracKernel hpath presentations epsilon

/-- The exact inverse history chart sends the independent bottom-volume
assembly to the existing full all-edge/time regular joint measure. -/
theorem definition73ResidualDiracJointHistoryMeasure_map_inverse
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    (schedule.definition73ResidualDiracJointHistoryMeasure
      (d := d) hpath presentations epsilon).map
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm =
      schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel
      (schedule.definition73ResidualDiracKernel (d := d) hpath presentations epsilon) :=
    schedule.isSFiniteKernel_definition73ResidualDiracKernel hpath presentations epsilon
  apply Measure.ext_of_lintegral _
  intro test htest
  rw [definition73ResidualDiracJointHistoryMeasure,
    lintegral_map htest
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable,
    Measure.lintegral_compProd
      (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
      (κ := schedule.definition73ResidualDiracKernel hpath presentations epsilon)
      (f := fun history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
        test ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history))
      (htest.comp (definition73AtomOutputHistoryMeasurableEquiv
        hpath presentations).symm.measurable),
    schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon htest]
  apply lintegral_congr
  intro bottom
  have hdecode : Measurable
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)) :=
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      (measurable_const.prodMk measurable_id)
  rw [← schedule.definition73FixedBottomResidualDiracMeasure_map_state_eq_rawBottomBoundary
    hpath presentations epsilon bottom]
  exact (lintegral_map htest hdecode).symm

/-- The actual all-bottom volume is sigma-finite and the independent kernel
is s-finite, so their dependent joint assembly is genuinely s-finite. -/
theorem sFinite_definition73ResidualDiracJointHistoryMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    SFinite (schedule.definition73ResidualDiracJointHistoryMeasure
      (d := d) hpath presentations epsilon) := by
  letI : SigmaFinite (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : IsSFiniteKernel
      (schedule.definition73ResidualDiracKernel (d := d) hpath presentations epsilon) :=
    schedule.isSFiniteKernel_definition73ResidualDiracKernel hpath presentations epsilon
  change SFinite ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)) ⊗ₘ
    schedule.definition73ResidualDiracKernel hpath presentations epsilon)
  infer_instance

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
