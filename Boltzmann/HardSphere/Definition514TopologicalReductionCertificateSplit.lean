module

public import Boltzmann.HardSphere.Definition514AmbientSummableIndicatorFactorization

/-!
# Certificate-level split of the Definition-5.14 reduction proposition

the ambient reduction-indicator factorization names the exact trajectory-level proposition needed to identify the
product of component molecule indicators with the ambient molecule indicator.
For the source-facing Definition-3.8 predicate, that proposition is an
equivalence between nonemptiness of actual `TopologicalReduction` certificate
types.

This file splits the construction into its two precise directions.  The
restriction interface maps one ambient certificate to a certificate for every
actual residual/single component on the literal projected trajectory.  The
gluing interface maps a family of those component certificates back to one
ambient certificate.  Supplying both interfaces proves the ambient reduction-indicator factorization's trajectory-level
factorization for `reducesByTopologicalReductionCertificate`.

Neither interface is constructed here.  In particular, all maximal-segment,
event, incidence, parent-order, particle, admissibility, and layer-window
fields still have to be transported.  This is an exact decomposition of the
remaining semantic obstruction, not equation (5.59), equation (5.60), or
Proposition 5.16.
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
    (baseClosure : ∀ part,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) base
          (localContext part))

/-- The exact forward construction obligation: restrict one ambient
Definition-3.8 certificate to every literal Definition-5.14 component. -/
def Definition514AmbientTopologicalReductionRestrictsToComponents : Type :=
  ∀ z : Configuration d M.1.data.incidence.lineCount,
    TopologicalReduction M.1.data epsilon
        ((definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization).trajectory z) layerWidth.1 →
      ∀ part,
        TopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          ((definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              baseClosure part).trajectory
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels part (componentLabels part) z)) layerWidth.1

/-- The exact reverse construction obligation: glue a family of genuine
component Definition-3.8 certificates into one ambient certificate. -/
def Definition514ComponentTopologicalReductionsGlueToAmbient : Type :=
  ∀ z : Configuration d M.1.data.incidence.lineCount,
    (∀ part,
      TopologicalReduction
        (definition514ComponentPart M Hprev part).data epsilon
        ((definition514ComponentCertifiedPrescribedFlow M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            baseClosure part).trajectory
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) z)) layerWidth.1) →
      TopologicalReduction M.1.data epsilon
        ((definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization).trajectory z) layerWidth.1

/-- Restriction and gluing give the exact nonempty-certificate equivalence at
every ambient initial configuration. -/
theorem definition514TopologicalReductionCertificates_nonempty_iff_components
    (restricts : Definition514AmbientTopologicalReductionRestrictsToComponents
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext baseClosure)
    (glues : Definition514ComponentTopologicalReductionsGlueToAmbient M Hprev
      layerWidth context ambientLabels ambientRealization componentLabels base
        localContext baseClosure)
    (z : Configuration d M.1.data.incidence.lineCount) :
    Nonempty (TopologicalReduction M.1.data epsilon
        ((definition514AmbientCertifiedPrescribedFlow M context ambientLabels
          ambientRealization).trajectory z) layerWidth.1) ↔
      ∀ part,
        Nonempty (TopologicalReduction
          (definition514ComponentPart M Hprev part).data epsilon
          ((definition514ComponentCertifiedPrescribedFlow M Hprev context
            ambientLabels ambientRealization componentLabels base localContext
              baseClosure part).trajectory
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels part (componentLabels part) z)) layerWidth.1) := by
  constructor
  · rintro ⟨ambientCertificate⟩ part
    exact ⟨restricts z ambientCertificate part⟩
  · intro componentCertificates
    exact ⟨glues z (fun part => Classical.choice (componentCertificates part))⟩

/-- The two certificate constructors discharge the ambient reduction-indicator factorization's exact trajectory-level
factorization for the source-facing Definition-3.8 reduction predicate. -/
theorem definition514MoleculeReductionFactorizesOverComponents_of_certificates
    (restricts : Definition514AmbientTopologicalReductionRestrictsToComponents
      M Hprev layerWidth context ambientLabels ambientRealization
        componentLabels base localContext baseClosure)
    (glues : Definition514ComponentTopologicalReductionsGlueToAmbient M Hprev
      layerWidth context ambientLabels ambientRealization componentLabels base
        localContext baseClosure) :
    Definition514MoleculeReductionFactorizesOverComponents M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        baseClosure
        (reducesByTopologicalReductionCertificate d M.1.data epsilon layerWidth)
        (fun part => reducesByTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth) := by
  intro z
  exact definition514TopologicalReductionCertificates_nonempty_iff_components
    M Hprev layerWidth context ambientLabels ambientRealization componentLabels
      base localContext baseClosure restricts glues z

end

end Boltzmann.HardSphere
