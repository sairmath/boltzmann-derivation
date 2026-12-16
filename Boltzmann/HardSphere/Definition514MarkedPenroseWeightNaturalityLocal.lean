module

public import Boltzmann.HardSphere.Definition514MarkedLabelPreservingIso

/-!
# The (5.42) weight naturality from equation (5.15) at one pair

Locked source: arXiv:2408.07818v3, Definition 5.7(2c) and equation (5.15),
printed page 41; equation (5.42), printed page 50.

The naturality theorems of `Definition514MarkedPenroseSummandNaturality.lean`
take equation (5.15) for every pair of one-layer molecules, but use it only
at the one pair being related.  Equation (5.15) is proved on the full bounded
domain (`ExactPenroseEquation529FullBoundedEquation515.lean`), not on the
domain of all one-layer molecules, where it is false.  This file restates the
chain with the single instance of (5.15) as its hypothesis, so that the
full-bounded theorem can feed it.  The proofs are those of the global
versions with the instance substituted for the quantifier.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

/-- Equation (5.15) at one pair of molecules and one relabeling. -/
def Definition57Equation515AtPair {d ell : ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) : Prop :=
  definition57ConjugateLinearOperator
      (definition57MoleculeDataIsoConfigurationEquiv relabeling.dataIso)
      (penrose target) =
    penrose source

theorem Definition57Equation515CarrierExact.atPair {d ell : ℕ}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    {source target : Definition57OneLayerMolecule ell}
    (relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule) :
    Definition57Equation515AtPair penrose relabeling :=
  equation515 source target relabeling

/-- Pointwise form of (5.15) at one pair. -/
theorem Definition57Equation515AtPair.apply {d ell : ℕ}
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {source target : Definition57OneLayerMolecule ell}
    {relabeling : Definition57OrderPreservingNonrootRelabeling
      source.molecule target.molecule}
    (h : Definition57Equation515AtPair penrose relabeling)
    (f : Definition57Function
      (Boltzmann.Configuration d source.molecule.data.incidence.lineCount))
    (targetZ : Boltzmann.Configuration d
      target.molecule.data.incidence.lineCount) :
    penrose target
        (definition57RenameFunctionByMoleculeDataIso relabeling.dataIso f)
        targetZ =
      penrose source f
        (definition57MoleculeDataIsoConfigurationEquiv
          relabeling.dataIso targetZ) := by
  have hpoint := congrArg
    (fun operator : Definition57LinearOperator
        (Boltzmann.Configuration d
          source.molecule.data.incidence.lineCount) =>
      operator f
        (definition57MoleculeDataIsoConfigurationEquiv
          relabeling.dataIso targetZ)) h
  simpa [definition57RenameFunctionByMoleculeDataIso] using hpoint

namespace Definition514MarkedOrderPreservingIso

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {source target : Definition514MarkedExactFAtRoot parameters ell Q}
  (iso : Definition514MarkedOrderPreservingIso source target)
  {penrose : Definition57CarrierExactPenroseFamily d ell}

/-- The instance of (5.15) a marked order-preserving isomorphism needs. -/
abbrev Equation515Instance : Prop :=
  Definition57Equation515AtPair penrose
    (source := definition514MarkedOneLayerMolecule source)
    (target := definition514MarkedOneLayerMolecule target)
    iso.toDefinition57OrderPreservingNonrootRelabeling

theorem equation515Instance_of_global
    (equation515 : Definition57Equation515CarrierExact d ell penrose) :
    iso.Equation515Instance (penrose := penrose) :=
  equation515.atPair _

theorem markedEquation542Integrand_natural_ofPair
    (h515 : iso.Equation515Instance (penrose := penrose))
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (root : MoleculeRootConfiguration d target.molecule.1.data)
    (nonroot : MoleculeNonrootConfiguration d target.molecule.1.data) :
    penrose (definition514MarkedOneLayerMolecule target)
        (definition514MarkedEquation542Input d target fA
          (iso.pullbackCumulant d EH))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            target.molecule.1.data)
          (root, nonroot)) =
      penrose (definition514MarkedOneLayerMolecule source)
        (definition514MarkedEquation542Input d source fA EH)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            source.molecule.1.data)
          (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
              d root,
            iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv
              d nonroot)) := by
  let targetFull := assembleMoleculeConfiguration
    (MoleculeDataIso.canonicalNormalizedLineLabeling
      target.molecule.1.data) (root, nonroot)
  have hoperator := h515.apply
    (definition514MarkedEquation542Input d source fA EH) targetFull
  have hcoordinate :
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          iso.markedIso.moleculeIso.dataIso =
        iso.markedIso.moleculeIso.dataIso.configurationEquiv d := by
    apply Equiv.ext
    intro z
    funext index
    rw [definition57MoleculeDataIsoConfigurationEquiv_apply,
      MoleculeDataIso.configurationEquiv_apply,
      MoleculeDataIso.lineFinEquiv_apply]
  have hinput :
      definition57RenameFunctionByMoleculeDataIso
          iso.markedIso.moleculeIso.dataIso
          (definition514MarkedEquation542Input d source fA EH) =
        definition514MarkedEquation542Input d target fA
          (iso.pullbackCumulant d EH) := by
    funext targetZ
    rw [definition57RenameFunctionByMoleculeDataIso_apply, hcoordinate]
    exact (iso.markedEquation542Input_natural d fA EH targetZ).symm
  change
    penrose (definition514MarkedOneLayerMolecule target)
        (definition57RenameFunctionByMoleculeDataIso
          iso.markedIso.moleculeIso.dataIso
          (definition514MarkedEquation542Input d source fA EH)) targetFull =
      penrose (definition514MarkedOneLayerMolecule source)
        (definition514MarkedEquation542Input d source fA EH)
        (definition57MoleculeDataIsoConfigurationEquiv
          iso.markedIso.moleculeIso.dataIso targetFull) at hoperator
  dsimp only [definition514MarkedOneLayerMolecule] at hoperator
  rw [hinput] at hoperator
  rw [hcoordinate,
    iso.markedIso.moleculeIso.dataIso.configurationEquiv_assemble_canonical_target]
    at hoperator
  exact hoperator

theorem markedEquation542Integrable_natural_ofPair
    (h515 : iso.Equation515Instance (penrose := penrose))
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable
      penrose source fA EH) :
    Definition514MarkedEquation542Integrable penrose target fA
      (iso.pullbackCumulant d EH) := by
  intro root
  let sourceRoot :=
    iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.1.data → ℝ :=
    fun nonroot ↦
      penrose (definition514MarkedOneLayerMolecule source)
        (definition514MarkedEquation542Input d source fA EH)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            source.molecule.1.data)
          (sourceRoot, nonroot))
  have transportedIntegrable : Integrable
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.1.data ↦
        sourceIntegrand
          (iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv
            d nonroot)) :=
    (iso.markedIso.moleculeIso.dataIso
      |>.integrable_comp_nonrootConfigurationMeasurableEquiv_iff
        d sourceIntegrand).2 (sourceIntegrable sourceRoot)
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.1.data ↦
        penrose (definition514MarkedOneLayerMolecule target)
          (definition514MarkedEquation542Input d target fA
            (iso.pullbackCumulant d EH))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              target.molecule.1.data)
            (root, nonroot))) =
        (fun nonroot : MoleculeNonrootConfiguration d target.molecule.1.data ↦
          sourceIntegrand
            (iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv
              d nonroot)) := by
    funext nonroot
    exact iso.markedEquation542Integrand_natural_ofPair h515 fA EH root nonroot
  rw [integrandEquality]
  exact transportedIntegrable

theorem markedEquation542PenroseSummand_natural_ofPair
    (h515 : iso.Equation515Instance (penrose := penrose))
    (epsilon : ℝ)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable
      penrose source fA EH)
    (root : MoleculeRootConfiguration d target.molecule.1.data) :
    definition514MarkedEquation542PenroseSummand penrose target epsilon fA
        (iso.pullbackCumulant d EH)
        (iso.markedEquation542Integrable_natural_ofPair h515 fA EH
          sourceIntegrable)
        root =
      definition514MarkedEquation542PenroseSummand penrose source epsilon fA
        EH sourceIntegrable
        (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
          d root) := by
  unfold definition514MarkedEquation542PenroseSummand
  rw [iso.markedIso.moleculeIso.dataIso.associatedIntegralEpsilonFactor_eq
    d epsilon]
  congr 1
  calc
    (∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule target)
          (definition514MarkedEquation542Input d target fA
            (iso.pullbackCumulant d EH))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              target.molecule.1.data)
            (root, nonroot)) ∂volume) =
      ∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule source)
          (definition514MarkedEquation542Input d source fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              source.molecule.1.data)
            (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
                d root,
              iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv
                d nonroot)) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with nonroot
        exact iso.markedEquation542Integrand_natural_ofPair h515 fA EH root nonroot
    _ = ∫ nonroot : MoleculeNonrootConfiguration d source.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule source)
          (definition514MarkedEquation542Input d source fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              source.molecule.1.data)
            (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
              d root,
              nonroot)) ∂volume :=
      by
        let sourceIntegrand :
            MoleculeNonrootConfiguration d source.molecule.1.data → ℝ :=
          fun sourceNonroot ↦
            penrose (definition514MarkedOneLayerMolecule source)
              (definition514MarkedEquation542Input d source fA EH)
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling
                  source.molecule.1.data)
                (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
                    d root,
                  sourceNonroot))
        simpa only [sourceIntegrand] using
          (iso.markedIso.moleculeIso.dataIso
            |>.integral_comp_nonrootConfigurationMeasurableEquiv
              d sourceIntegrand)

/-- **The (5.42) weight is invariant from one instance of (5.15).** -/
theorem markedEquation542PenroseWeight_natural_ofPair
    (h515 : iso.Equation515Instance (penrose := penrose))
    (epsilon : ℝ)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable
      penrose source fA EH)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542PenroseWeight penrose target epsilon fA
        (iso.pullbackCumulant d EH)
        (iso.markedEquation542Integrable_natural_ofPair h515 fA EH
          sourceIntegrable)
        z =
      definition514MarkedEquation542PenroseWeight penrose source epsilon fA EH
        sourceIntegrable z := by
  unfold definition514MarkedEquation542PenroseWeight
  have h := iso.markedEquation542PenroseSummand_natural_ofPair h515 epsilon
    fA EH sourceIntegrable
      (definition514RootConfigurationOfLabels d target z)
  rw [iso.rootConfigurationOfLabels_natural d z] at h
  exact h

end Definition514MarkedOrderPreservingIso

/-- The label-preserving corollary of CYCLE 332, from one instance of
(5.15). -/
theorem Definition514MarkedExactFAtRootIso.markedEquation542PenroseWeight_eq_ofPair
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (hlabels : iso.LabelPreserving)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (h515 : (iso.toOrderPreserving hlabels).Equation515Instance (penrose := penrose))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable penrose source fA EH)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542PenroseWeight penrose target epsilon fA
        ((iso.toOrderPreserving hlabels).pullbackCumulant d EH)
        ((iso.toOrderPreserving hlabels).markedEquation542Integrable_natural_ofPair h515 fA EH
          sourceIntegrable)
        z =
      definition514MarkedEquation542PenroseWeight penrose source epsilon fA EH
        sourceIntegrable z :=
  (iso.toOrderPreserving hlabels).markedEquation542PenroseWeight_natural_ofPair h515 epsilon fA
    EH sourceIntegrable z

end

end Boltzmann.HardSphere
