module

public import Boltzmann.HardSphere.Definition514TopologicalReductionCertificateSplit

/-!
# Remove the selected-local-flow representation from the reduction split

the topological-reduction certificate split expresses the remaining Definition-5.14 indicator compatibility as
restriction and gluing of `TopologicalReduction` certificates on the genuine
selected component flows.  The selected local realization is an implementation
detail: the component product-flow conjugacy's product-flow conjugacy proves that, at the exact component read
of an ambient input, its full trajectory is the literal particle-coordinate
projection of the ambient trajectory.

This file proves that trajectory equality and uses dependent transport to
replace both the topological-reduction certificate split interfaces by purely geometric interfaces on projected
ambient trajectories.  Thus the unresolved certificate work no longer has to
reason about the local oracle-selected realization.

Universal semantic restriction closure and pointwise local well-definedness
remain explicit because they are exactly what identifies the selected local
flow with the projection.  The projected certificate restriction and gluing
interfaces remain unconstructed.  No equation (5.59), equation (5.60), or
Proposition 5.16 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (context : CMoleculePrescriptionContext d M.1.data epsilon layerWidth.1)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth.1)
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)

include hwellDefined

/-- At the exact component read of an ambient input, the complete selected
local trajectory is the literal coordinate projection of the ambient selected
trajectory.  This is equality of raw trajectories, not only equality at one
time. -/
theorem definition514ComponentCertifiedPrescribedFlow_trajectory_eq_projected
    (z : Configuration d M.1.data.incidence.lineCount)
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentCertifiedPrescribedFlow M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part).trajectory
        (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
          part (componentLabels part) z) =
      definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) (ambientRealization.certificate z).trajectory := by
  funext time
  have hflow := congrFun
    (definition514ComponentProductFlowMap_conjugacy M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined time z) part
  exact hflow.symm

/-- Purely geometric forward obligation: restrict an ambient certificate to
each literal component on the projected ambient trajectory. -/
def Definition514AmbientTopologicalReductionRestrictsToProjectedComponents :
    Type :=
  ∀ z : Configuration d M.1.data.incidence.lineCount,
    TopologicalReduction M.1.data epsilon
        (ambientRealization.certificate z).trajectory layerWidth.1 →
      ∀ part,
        TopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
            (componentLabels part) (ambientRealization.certificate z).trajectory)
          layerWidth.1

/-- Purely geometric reverse obligation: glue certificates on every projected
component trajectory into an ambient certificate. -/
def Definition514ProjectedComponentTopologicalReductionsGlueToAmbient : Type :=
  ∀ z : Configuration d M.1.data.incidence.lineCount,
    (∀ part,
      TopologicalReduction
        (definition514ComponentPart M Hprev part).data epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          (componentLabels part) (ambientRealization.certificate z).trajectory)
        layerWidth.1) →
      TopologicalReduction M.1.data epsilon
        (ambientRealization.certificate z).trajectory layerWidth.1

/-- A projected-trajectory restriction constructor yields the topological-reduction certificate split's restriction
constructor on the genuine selected local component flows. -/
def definition514AmbientTopologicalReductionRestrictsToComponents_of_projected
    (restrictsProjected :
      Definition514AmbientTopologicalReductionRestrictsToProjectedComponents
        M Hprev layerWidth context ambientLabels ambientRealization
          componentLabels) :
    Definition514AmbientTopologicalReductionRestrictsToComponents M Hprev
      layerWidth context ambientLabels ambientRealization componentLabels base
        localContext (fun p => hclosure p base) := by
  intro z ambientReduction part
  have projectedReduction := restrictsProjected z ambientReduction part
  rw [definition514ComponentCertifiedPrescribedFlow_trajectory_eq_projected
    M Hprev layerWidth context ambientLabels ambientRealization componentLabels
      base localContext hclosure hwellDefined z part]
  exact projectedReduction

/-- A projected-trajectory gluing constructor yields the topological-reduction certificate split's gluing
constructor on the genuine selected local component flows. -/
def definition514ComponentTopologicalReductionsGlueToAmbient_of_projected
    (gluesProjected :
      Definition514ProjectedComponentTopologicalReductionsGlueToAmbient M Hprev
        layerWidth context ambientLabels ambientRealization componentLabels) :
    Definition514ComponentTopologicalReductionsGlueToAmbient M Hprev layerWidth
      context ambientLabels ambientRealization componentLabels base localContext
        (fun p => hclosure p base) := by
  intro z componentReductions
  apply gluesProjected z
  intro part
  rw [← definition514ComponentCertifiedPrescribedFlow_trajectory_eq_projected
    M Hprev layerWidth context ambientLabels ambientRealization componentLabels
      base localContext hclosure hwellDefined z part]
  exact componentReductions part

/-- Projected-trajectory restriction and gluing discharge the exact
Definition-3.8 reduction-factorization proposition used by the ambient reduction-indicator factorization. -/
theorem definition514MoleculeReductionFactorizesOverComponents_of_projected_certificates
    (restrictsProjected :
      Definition514AmbientTopologicalReductionRestrictsToProjectedComponents
        M Hprev layerWidth context ambientLabels ambientRealization
          componentLabels)
    (gluesProjected :
      Definition514ProjectedComponentTopologicalReductionsGlueToAmbient M Hprev
        layerWidth context ambientLabels ambientRealization componentLabels) :
    Definition514MoleculeReductionFactorizesOverComponents M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        (fun p => hclosure p base)
        (reducesByTopologicalReductionCertificate d M.1.data epsilon layerWidth)
        (fun part => reducesByTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth) :=
  definition514MoleculeReductionFactorizesOverComponents_of_certificates M Hprev
    layerWidth context ambientLabels ambientRealization componentLabels base
      localContext (fun p => hclosure p base)
      (definition514AmbientTopologicalReductionRestrictsToComponents_of_projected
        M Hprev layerWidth context ambientLabels ambientRealization
          componentLabels base localContext hclosure hwellDefined
            restrictsProjected)
      (definition514ComponentTopologicalReductionsGlueToAmbient_of_projected
        M Hprev layerWidth context ambientLabels ambientRealization
          componentLabels base localContext hclosure hwellDefined gluesProjected)

end

end Boltzmann.HardSphere
