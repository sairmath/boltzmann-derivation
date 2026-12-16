module

public import Boltzmann.HardSphere.Definition322323GeometricDynamicsIntegral
public import Boltzmann.HardSphere.ModifiedAEPhysicalCollisionWordCoverage
public import Boltzmann.Molecule.Definition73PhysicalInitialActualReductionGenericity

/-!
# Inject genuine geometric source flows into the actual ambient particles

The selected flow uses the actual geometric Definition-3.17 property and
its supplied complete O-deletion. An explicit particle embedding updates
exactly those particles and keeps the complement. Actual physical collision
words, their restricted volume preservation and their countable cover
prove conull pullback for the resulting genuine geometric update.
No old causal-replay trajectory or global measurability premise is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricFlowInjection
open Classical Boltzmann.Molecule MeasureTheory MeasureTheory.Measure Set
open Definition322323GeometricDynamicsIntegral Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

instance phase_sigmaFinite (d : ℕ) : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private theorem ae_selected_prod_preserves
    {R : Type*} [MeasureSpace R] [SFinite (volume : Measure R)]
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (governing : ModifiedGoverningProperty d data.incidence.lineCount epsilon)
    (property : Configuration d data.incidence.lineCount × R → Prop)
    (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ phases : Configuration d data.incidence.lineCount × R ∂volume,
      property ((alexanderModifiedDynamicsRegularRealization hd positive
        governing).trajectory phases.1 query, phases.2) := by
  let realization := alexanderModifiedDynamicsRegularRealization hd positive
    governing
  have each (word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}) :
      ∀ᵐ phases : Configuration d data.incidence.lineCount × R ∂volume,
        phases.1 ∈ (definition73PhysicalCollisionWordBranch positive labels 0 (query : ℝ) word).source →
          property (definition73PhysicalCollisionWordBranch positive labels 0 (query : ℝ) word phases.1,
            phases.2) := by
    let branch := definition73PhysicalCollisionWordBranch (d := d) positive labels 0 (query : ℝ) word
    have branchPreserving := (measurePreserving_definition73PhysicalCollisionWordBranch_restrict
      (lt_of_lt_of_le (by decide : 0 < 2) hd) positive labels 0 (query : ℝ) word).quasiMeasurePreserving
    have whole := MeasureTheory.QuasiMeasurePreserving.prodMap
      (branchPreserving.mono_right absolutelyContinuous_restrict)
      (MeasureTheory.QuasiMeasurePreserving.id (volume : Measure R))
    have pulled := whole.ae almost
    rw [restrict_prod_eq_prod_univ] at pulled
    have sourceMeasurable := (definition73PhysicalCollisionWordBranch_measurableData
      (d := d) positive labels 0 (query : ℝ) word).2.2.1
    have conditional := (ae_restrict_iff' (sourceMeasurable.prod MeasurableSet.univ)).mp pulled
    filter_upwards [conditional] with phases good
    exact fun admitted => good ⟨admitted, mem_univ _⟩
  have outside : ∀ᵐ phases : Configuration d data.incidence.lineCount × R ∂volume,
      phases.1 ∉ realization.exceptional :=
    quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null)
  filter_upwards [ae_all_iff.mpr each, outside] with phases words regular
  let certificate := realization.certificate phases.1 regular
  obtain ⟨word, _length, admitted, output⟩ :=
    certificate.physicalQuery_unrestrictedPhysicalCollisionWord_of_regularTrajectoryOn labels query
      (certificate.regularTrajectoryOn_of_notMem_exceptional regular query)
  have good := words word admitted
  change property (realization.trajectory phases.1 query, phases.2)
  rw [ModifiedDynamicsRegularRealization.trajectory,
    realization.extendTrajectory_eq_certificate _ regular, ← output]
  exact good

private theorem ae_injected_selected_preserves
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ≥0)
    (governing : ModifiedGoverningProperty d data.incidence.lineCount epsilon)
    (embedding : Fin data.incidence.lineCount ↪ Fin N)
    (update : Configuration d N → Configuration d N)
    (updated : ∀ phases particle, update phases (embedding particle) =
      (alexanderModifiedDynamicsRegularRealization hd positive
        governing).trajectory
        (fun p => phases (embedding p)) query particle)
    (unchanged : ∀ phases particle, particle ∉ range embedding → update phases particle = phases particle)
    (property : Configuration d N → Prop) (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ phases ∂volume, property (update phases) := by
  let selected : Fin N → Prop := fun particle => particle ∈ range embedding
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => PhasePoint d) selected
  letI : Fintype (range embedding) := Subtype.fintype selected
  let index := Equiv.ofInjective embedding embedding.injective
  let rename := MeasurableEquiv.piCongrLeft
    (fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm
  letI : Fintype {p : Fin N // ¬selected p} := Subtype.fintype (fun p => ¬selected p)
  letI : MeasureSpace ({p : Fin N // ¬selected p} → PhasePoint d) := MeasureSpace.pi
  letI : MeasureSpace (Configuration d data.incidence.lineCount × ({p : Fin N // ¬selected p} → PhasePoint d)) :=
    Measure.prod.measureSpace
  let chart := split.trans (rename.prodCongr (MeasurableEquiv.refl ({p : Fin N // ¬selected p} → PhasePoint d)))
  have splitPreserving := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin N => (volume : Measure (PhasePoint d))) selected
  have renamePreserving : MeasurePreserving rename volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm
  have chartPreserving : MeasurePreserving chart volume volume :=
    (renamePreserving.prod (MeasurePreserving.id (volume : Measure ({p : Fin N // ¬selected p} → PhasePoint d)))).comp splitPreserving
  have first (phases : Configuration d N) (particle : Fin data.incidence.lineCount) :
      (chart phases).1 particle = phases (embedding particle) := by
    have read := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin data.incidence.lineCount => PhasePoint d) index.symm ((split phases).1) (index particle)
    rw [Equiv.symm_apply_apply] at read
    exact read
  have chartUpdated (phases : Configuration d N) : chart (update phases) =
      ((alexanderModifiedDynamicsRegularRealization hd positive
        governing).trajectory (chart phases).1 query, (chart phases).2) := by
    apply Prod.ext
    · funext particle
      rw [first, updated]
      have inputEq : (fun p => phases (embedding p)) = (chart phases).1 := by
        funext p
        exact (first phases p).symm
      rw [inputEq]
    · funext particle
      exact unchanged phases particle.1 particle.2
  have inChart := (MeasurePreserving.symm chart chartPreserving).quasiMeasurePreserving.ae almost
  have evolved := ae_selected_prod_preserves labels hd positive query governing (fun phases => property (chart.symm phases)) inChart
  filter_upwards [chartPreserving.quasiMeasurePreserving.ae evolved] with phases good
  rw [← chartUpdated, MeasurableEquiv.symm_apply_apply] at good
  exact good

variable {data : MoleculeData} (deleted : AllODeletedCMolecule data)
  (labels : NormalizedLineLabeling data.incidence)
  {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (query : ℝ≥0)
  (embedding : Fin data.incidence.lineCount ↪ Fin N)

/-- Apply the genuine geometric mixed flow on the exact selected particles;
every ambient particle outside the actual embedding stays unchanged. -/
def injectedFlow (phases : Configuration d N) : Configuration d N := fun particle =>
  if present : particle ∈ range embedding then
    geometricAllOTrajectory deleted labels hd positive tau (fun p => phases (embedding p)) query
      ((Equiv.ofInjective embedding embedding.injective).symm ⟨particle, present⟩)
  else phases particle

/-- Every actual selected particle has precisely its original geometric
trajectory value, read through the SAME physical particle embedding. -/
theorem injectedFlow_on (phases : Configuration d N) (particle : Fin data.incidence.lineCount) :
    injectedFlow deleted labels hd positive tau query embedding phases (embedding particle) =
      geometricAllOTrajectory deleted labels hd positive tau (fun p => phases (embedding p)) query particle := by
  rw [injectedFlow, dite_eq_left ⟨particle, rfl⟩]
  exact congrArg (geometricAllOTrajectory deleted labels hd positive tau (fun p => phases (embedding p)) query)
    ((Equiv.ofInjective embedding embedding.injective).symm_apply_apply particle)

/-- The ACTUAL geometric update pulls any conull condition back to the
original ambient volume, retaining all untouched coordinates. The proof
uses physical collision-word branches on genuine source domains. -/
theorem ae_injectedFlow_preserves
    (property : Configuration d N → Prop) (almost : ∀ᵐ phases ∂volume, property phases) :
    ∀ᵐ phases ∂volume, property (injectedFlow deleted labels hd positive tau query embedding phases) := by
  apply ae_injected_selected_preserves labels hd positive query
    (allOGeometricGoverning deleted labels tau) embedding
    (injectedFlow deleted labels hd positive tau query embedding) _ _ property almost
  · intro phases particle
    have result := injectedFlow_on deleted labels hd positive tau query embedding phases particle
    rw [geometricAllOTrajectory_eq] at result
    exact result
  · intro phases particle absent
    exact dite_eq_right absent

end
end Boltzmann.HardSphere.Section5GeometricFlowInjection
