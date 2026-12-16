module

public import Boltzmann.Molecule.SmallSoleComponentIso
public import Boltzmann.Molecule.RetainedTopIsoSource
public import Boltzmann.Molecule.Definition818ActualComponentProfileDensity

/-!
# The actual sole component has its own retained source

The existing complete-component restriction retains the whole small/noEmpty
leaf. Its literal rank and ordered-port alignments are proved internally,
then the existing every-input retained source covariance applies. The state
map is the actual component decoder, not a freely chosen same-size carrier.
No source, AE, volume or schedule/presentation matching premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SoleComponentRetainedSource

open Classical MeasureTheory ComponentRestrictionConstruction
open SmallSoleComponentIso ActualComponentProfileDensity ActualComponentCarrierPartition
open RetainedFixedTopDisintegration RetainedTopIsoSource FixedTopIsoVolume
open scoped ENNReal

noncomputable section

private theorem presentation_eq_of_ports {M : RawIncidence} {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom)
    (bottomFirst : first.bottomFirst = second.bottomFirst)
    (bottomSecond : first.bottomSecond = second.bottomSecond)
    (topFirst : first.topFirst = second.topFirst)
    (topSecond : first.topSecond = second.topSecond) : first = second := by
  cases first
  cases second
  dsimp only at bottomFirst bottomSecond topFirst topSecond
  cases bottomFirst
  cases bottomSecond
  cases topFirst
  cases topSecond
  rfl

variable (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (component : data.incidence.MoleculeComponent)

local notation "Part" => MoleculeData.incidence (componentRestrictionData data wf (Singleton.singleton component : Finset data.incidence.MoleculeComponent))
local notation "R" => canonicalComponentRestrictionRealization wf (Singleton.singleton component : Finset data.incidence.MoleculeComponent)
local notation "iso" => soleComponentIso data wf small noEmpty component

private theorem ranks
    (sourceSchedule : data.incidence.Definition73AtomLinearization)
    (targetSchedule : (Part).Definition73AtomLinearization)
    (atom : data.incidence.Atom) :
    (targetSchedule.indexOf ((iso).atomEquiv atom)).val =
      (sourceSchedule.indexOf atom).val := by
  have counts : (Part).atomCount = data.incidence.atomCount := by
    simpa only [Identity.card] using Fintype.card_congr (iso).atomEquiv.symm
  have sourceBound := (sourceSchedule.indexOf atom).isLt
  have targetBound := (targetSchedule.indexOf ((iso).atomEquiv atom)).isLt
  omega

private theorem decoded_ports
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (Part).Atom) :
    (iso).portEquiv.symm (componentPresentations data wf presentations component atom).bottomFirst =
        (presentations ((iso).atomEquiv.symm atom)).bottomFirst ∧
      (iso).portEquiv.symm (componentPresentations data wf presentations component atom).bottomSecond =
        (presentations ((iso).atomEquiv.symm atom)).bottomSecond ∧
      (iso).portEquiv.symm (componentPresentations data wf presentations component atom).topFirst =
        (presentations ((iso).atomEquiv.symm atom)).topFirst ∧
      (iso).portEquiv.symm (componentPresentations data wf presentations component atom).topSecond =
        (presentations ((iso).atomEquiv.symm atom)).topSecond := by
  have direct := (R).targetAtomBranchPresentation_source_direct
    (presentations ((R).atomEquiv.symm atom).val)
  simpa only [soleComponentIso_port, soleComponentIso_atom, componentPresentations,
    atomSigmaEquiv_apply, ComponentRestrictionRealization.sourceAtomBranchPresentation,
    RawIncidence.Definition73AtomBranchPresentation.Direct] using direct

private theorem presentations_align
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : data.incidence.Atom) :
    componentPresentations data wf presentations component ((iso).atomEquiv atom) =
      (iso).definition73TransportAtomBranchPresentation (presentations atom) := by
  have ports := decoded_ports data wf small noEmpty component presentations ((iso).atomEquiv atom)
  rw [Equiv.symm_apply_apply] at ports
  apply presentation_eq_of_ports
  · apply (iso).portEquiv.symm.injective
    change (iso).portEquiv.symm
      (componentPresentations data wf presentations component ((iso).atomEquiv atom)).bottomFirst =
      (iso).portEquiv.symm ((iso).portEquiv (presentations atom).bottomFirst)
    rw [Equiv.symm_apply_apply]
    exact ports.1
  · apply (iso).portEquiv.symm.injective
    change (iso).portEquiv.symm
      (componentPresentations data wf presentations component ((iso).atomEquiv atom)).bottomSecond =
      (iso).portEquiv.symm ((iso).portEquiv (presentations atom).bottomSecond)
    rw [Equiv.symm_apply_apply]
    exact ports.2.1
  · apply (iso).portEquiv.symm.injective
    change (iso).portEquiv.symm
      (componentPresentations data wf presentations component ((iso).atomEquiv atom)).topFirst =
      (iso).portEquiv.symm ((iso).portEquiv (presentations atom).topFirst)
    rw [Equiv.symm_apply_apply]
    exact ports.2.2.1
  · apply (iso).portEquiv.symm.injective
    change (iso).portEquiv.symm
      (componentPresentations data wf presentations component ((iso).atomEquiv atom)).topSecond =
      (iso).portEquiv.symm ((iso).portEquiv (presentations atom).topSecond)
    rw [Equiv.symm_apply_apply]
    exact ports.2.2.2

/-- The literal actual component pullback sends the original retained source
to the component's independently defined source, with all alignments proved. -/
theorem map_retained_sole_component
    (sourceSchedule : data.incidence.Definition73AtomLinearization)
    (targetSchedule : (Part).Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence) :
    (retainedFixedTopKernel sourceSchedule wf.linePathWellFormed presentations epsilon fixed).map
        (R).pullbackAllEdgeRealAssociatedState =
      retainedFixedTopKernel targetSchedule (R).targetWellFormed.linePathWellFormed
        (componentPresentations data wf presentations component) epsilon
        (fixedPhaseEquiv (iso) d fixed) := by
  have maps : (fun state => (iso).definition73RealStateMeasurableEquiv d state) =
      (R).pullbackAllEdgeRealAssociatedState (d := d) := by
    funext state
    exact soleComponentIso_rawState data wf small noEmpty component state
  rw [← maps]
  exact map_retainedFixedTopKernel_iso (iso) sourceSchedule wf.linePathWellFormed
    presentations targetSchedule (R).targetWellFormed.linePathWellFormed
    (componentPresentations data wf presentations component)
    (ranks data wf small noEmpty component sourceSchedule targetSchedule)
    (presentations_align data wf small noEmpty component presentations) epsilon fixed

/-- Complete original Q survives the independent component integral through
the inverse ACTUAL incidence map, for every boundary and possibly infinite mass. -/
theorem lintegral_retained_eq_sole_component
    (sourceSchedule : data.incidence.Definition73AtomLinearization)
    (targetSchedule : (Part).Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel sourceSchedule wf.linePathWellFormed
      presentations epsilon fixed) =
      ∫⁻ state, Q (((iso).definition73RealStateMeasurableEquiv d).symm state)
        ∂retainedFixedTopKernel targetSchedule (R).targetWellFormed.linePathWellFormed
          (componentPresentations data wf presentations component) epsilon
          (fixedPhaseEquiv (iso) d fixed) := by
  have identity := lintegral_retainedFixedTopKernel_iso (iso)
    sourceSchedule wf.linePathWellFormed presentations
    targetSchedule (R).targetWellFormed.linePathWellFormed
    (componentPresentations data wf presentations component)
    (ranks data wf small noEmpty component sourceSchedule targetSchedule)
    (presentations_align data wf small noEmpty component presentations) epsilon fixed
    (hQ.comp ((iso).definition73RealStateMeasurableEquiv d).symm.measurable)
  simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using identity

end

end Boltzmann.Molecule.SoleComponentRetainedSource
