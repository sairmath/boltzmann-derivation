module

public import Boltzmann.HardSphere.Definition514TrajectoryRelativeLocalContext
public import Boltzmann.HardSphere.Definition514PhysicalLocalityFrontier

/-!
# A genuine component realization from the exact history-locality boundary

The abstract reduction oracle currently carried by
`CMoleculePrescriptionContext` is deliberately not known to be the paper's
history-local topological reduction.  This file isolates the precise dynamic
consequence needed at one Definition-5.14 component.

First, a generic certificate can change governing properties when the two
Booleans agree on that certificate's own admissible histories; no global
extensional equality of the properties is required.  Next, a local initial
configuration is inserted into its actual ambient component block while a
specified complement is frozen.  The ambient realization is evaluated there
and the trajectory-relative component map projects its certificate.  If the projected Boolean agrees on that
projected history with a supplied local molecule-prescribed Boolean, these
certificates assemble into a genuine total local realization whose flow is
literally the projected ambient flow.

The agreement predicate is explicit and is not proved here.  It is exactly
where semantic soundness/locality of the unresolved reduction oracle is
needed.  No all-oracle locality, complement independence, equation (5.59), or
Proposition 5.16 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

namespace ModifiedDynamicsCertificate

/-- Change the governing Boolean of a certificate when the two Booleans agree
on every history actually read by that certificate.  Values on unrelated
admissible histories are irrelevant. -/
def changeGoverningPropertyOnHistory
    {d N : ℕ} {epsilon : ℝ}
    {sourceProperty targetProperty : ModifiedGoverningProperty d N epsilon}
    {z0 : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon sourceProperty z0)
    (hproperty : ∀ (time : ℝ≥0) (pair : DistinctParticlePair N),
      sourceProperty time (source.history time) pair =
        targetProperty time (source.history time) pair) :
    ModifiedDynamicsCertificate epsilon targetProperty z0 where
  dimension_at_least_two := source.dimension_at_least_two
  diameter_positive := source.diameter_positive
  trajectory := source.trajectory
  admissible := source.admissible
  initial := source.initial
  collision_iff_enabled := by
    intro time pair
    change ParticlePairCollisionAt epsilon source.trajectory time pair ↔
      ParticlePairPrecollisionalAt epsilon source.trajectory time pair ∧
        targetProperty time (source.history time) pair = true
    rw [source.pairCollision_iff, hproperty time pair]
  freeFlight := by
    intro particle time htarget
    apply source.freeFlight particle time
    intro hsource
    apply htarget
    rcases hsource with ⟨other, hne, hpre, hsourceProperty⟩
    refine ⟨other, hne, hpre, ?_⟩
    change sourceProperty time (source.history time)
      (distinctParticlePair particle other hne) = true at hsourceProperty
    change targetProperty time (source.history time)
      (distinctParticlePair particle other hne) = true
    rw [← hproperty time (distinctParticlePair particle other hne)]
    exact hsourceProperty

@[simp]
theorem changeGoverningPropertyOnHistory_trajectory
    {d N : ℕ} {epsilon : ℝ}
    {sourceProperty targetProperty : ModifiedGoverningProperty d N epsilon}
    {z0 : Configuration d N}
    (source : ModifiedDynamicsCertificate epsilon sourceProperty z0)
    (hproperty : ∀ (time : ℝ≥0) (pair : DistinctParticlePair N),
      sourceProperty time (source.history time) pair =
        targetProperty time (source.history time) pair) :
    (source.changeGoverningPropertyOnHistory hproperty).trajectory =
      source.trajectory :=
  rfl

end ModifiedDynamicsCertificate

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)

/-- Insert one normalized component configuration into the actual ambient
particle block and keep the chosen ambient complement fixed. -/
def definition514ExtendComponentConfiguration
    (base : Configuration d M.1.data.incidence.lineCount)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    Configuration d M.1.data.incidence.lineCount :=
  definition51FullConfigurationEquiv d M.1.data.incidence.lineCount
    (definition514ReplaceComponentConfiguration M Hprev ambientLabels d part
      componentLabels localZ
      ((definition51FullConfigurationEquiv d M.1.data.incidence.lineCount).symm
        base))

/-- Projecting the inserted ambient initial configuration recovers the exact
local input, including empty component carriers. -/
theorem definition514ProjectedInitialConfiguration_extend
    (base : Configuration d M.1.data.incidence.lineCount)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    definition514ProjectedInitialConfiguration M Hprev ambientLabels part
        componentLabels
        (definition514ExtendComponentConfiguration M Hprev ambientLabels part
          componentLabels base localZ) =
      localZ := by
  funext index
  change
    definition514ReadComponentConfiguration M Hprev ambientLabels d part
      componentLabels
      (definition514ReplaceComponentConfiguration M Hprev ambientLabels d part
        componentLabels localZ
        ((definition51FullConfigurationEquiv d
          M.1.data.incidence.lineCount).symm base)) index = localZ index
  rw [definition514ReadComponentConfiguration_replace_self]

/-- The trajectory-relative component certificate obtained by evaluating the
ambient realization after inserting one local initial configuration. -/
def definition514ExtendedProjectedCertificate
    (base : Configuration d M.1.data.incidence.lineCount)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :=
  let ambientZ := definition514ExtendComponentConfiguration M Hprev
    ambientLabels part componentLabels base localZ
  definition514ProjectedDynamicsCertificate M Hprev context ambientLabels
    ambientZ (ambientRealization.certificate ambientZ) part componentLabels

/-- The exact unresolved history-locality requirement at one component.
Only Boolean values on each projected certificate's own history are compared;
no equality on arbitrary unrelated histories is demanded. -/
def Definition514ProjectedCertificatesAgreeWithLocalProperty
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau) : Prop :=
  ∀ (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (time : ℝ≥0)
    (pair : DistinctParticlePair
      (definition514ComponentPart M Hprev part).data.incidence.lineCount),
    let projected := definition514ExtendedProjectedCertificate M Hprev context
      ambientLabels ambientRealization part componentLabels base localZ
    definition514ProjectedGoverningProperty M Hprev context ambientLabels
        (definition514ExtendComponentConfiguration M Hprev ambientLabels part
          componentLabels base localZ)
        (ambientRealization.certificate
          (definition514ExtendComponentConfiguration M Hprev ambientLabels part
            componentLabels base localZ)) part componentLabels time
          (projected.history time) pair =
      moleculePrescribedGoverningProperty localContext componentLabels time
        (projected.history time) pair

/-- Under the explicit on-history agreement boundary, the projected ambient
certificates form a genuine total realization of the supplied local
molecule-prescribed governing property. -/
def definition514HistoryLocalComponentRealization
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hlocality : Definition514ProjectedCertificatesAgreeWithLocalProperty M
      Hprev context ambientLabels ambientRealization part componentLabels base
        localContext) :
    ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty localContext componentLabels) where
  certificate localZ := by
    let projected := definition514ExtendedProjectedCertificate M Hprev context
      ambientLabels ambientRealization part componentLabels base localZ
    let changed := projected.changeGoverningPropertyOnHistory
      (hlocality localZ)
    exact
      { changed with
        initial := changed.initial.trans
          (definition514ProjectedInitialConfiguration_extend M Hprev
            ambientLabels part componentLabels base localZ) }

/-- The selected local certificate trajectory is literally the canonical component projection
of the ambient certificate selected at the extended input. -/
theorem definition514HistoryLocalComponentRealization_certificate_trajectory
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hlocality : Definition514ProjectedCertificatesAgreeWithLocalProperty M
      Hprev context ambientLabels ambientRealization part componentLabels base
        localContext)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    ((definition514HistoryLocalComponentRealization M Hprev context ambientLabels
      ambientRealization part componentLabels base localContext hlocality
        ).certificate localZ).trajectory =
      definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels
        (ambientRealization.certificate
          (definition514ExtendComponentConfiguration M Hprev ambientLabels part
            componentLabels base localZ)).trajectory :=
  rfl

/-- Consequently the genuine local flow map is the exact projected ambient
flow at every time and local input. -/
theorem definition514HistoryLocalComponentRealization_flowMap
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : CMoleculePrescriptionContext d
      (definition514ComponentPart M Hprev part).data epsilon tau)
    (hlocality : Definition514ProjectedCertificatesAgreeWithLocalProperty M
      Hprev context ambientLabels ambientRealization part componentLabels base
        localContext)
    (time : ℝ≥0)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    modifiedFlowMap
        (definition514HistoryLocalComponentRealization M Hprev context
          ambientLabels ambientRealization part componentLabels base localContext
            hlocality) time localZ =
      definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels
        (ambientRealization.certificate
          (definition514ExtendComponentConfiguration M Hprev ambientLabels part
            componentLabels base localZ)).trajectory time :=
  rfl

end

end Boltzmann.HardSphere
