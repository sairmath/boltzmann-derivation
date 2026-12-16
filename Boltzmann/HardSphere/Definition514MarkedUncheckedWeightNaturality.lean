module

public import Boltzmann.HardSphere.ExactPenroseEquation529FullBoundedExtension
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage

/-!
# Naturality of the unchecked (5.42) weight, with no integrability premise

Locked source: arXiv:2408.07818v3, Definition 5.7(2c) and equation (5.15),
printed page 41; equation (5.42), printed page 50.

The orbit sums of the (5.61) chain are built from the unchecked (5.42)
weight, the Bochner integral with no stored integrability proof.  The
naturality of the checked weight carries an integrability premise only to
transport that stored proof; the Bochner integral itself transforms under a
measure-preserving equivalence for every integrand.  This file proves the
naturality of the unchecked weight from one instance of equation (5.15)
alone, so the pointwise integrability premises carried by the class-average
descent modules are not needed for the invariance they use.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

namespace Definition514MarkedOrderPreservingIso

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {source target : Definition514MarkedExactFAtRoot parameters ell Q}
  (iso : Definition514MarkedOrderPreservingIso source target)
  {penrose : Definition57CarrierExactPenroseFamily d ell}

/-- **The unchecked (5.42) weight is invariant from one instance of (5.15).** -/
theorem uncheckedPenroseWeight_natural_ofPair
    (h515 : iso.Equation515Instance (penrose := penrose))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
        (iso.pullbackCumulant d EH) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose source epsilon fA EH z := by
  unfold definition514MarkedEquation542UncheckedPenroseWeight
  rw [iso.markedIso.moleculeIso.dataIso.associatedIntegralEpsilonFactor_eq d epsilon]
  congr 1
  let root := definition514RootConfigurationOfLabels d target z
  have hroot := iso.rootConfigurationOfLabels_natural d z
  calc
    (∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule target)
          (definition514MarkedEquation542Input d target fA (iso.pullbackCumulant d EH))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling target.molecule.1.data)
            (root, nonroot)) ∂volume) =
      ∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule source)
          (definition514MarkedEquation542Input d source fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling source.molecule.1.data)
            (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root,
              iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot))
          ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with nonroot
        exact iso.markedEquation542Integrand_natural_ofPair h515 fA EH root nonroot
    _ = ∫ nonroot : MoleculeNonrootConfiguration d source.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule source)
          (definition514MarkedEquation542Input d source fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling source.molecule.1.data)
            (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root,
              nonroot)) ∂volume := by
        let sourceIntegrand : MoleculeNonrootConfiguration d source.molecule.1.data → ℝ :=
          fun sourceNonroot ↦
            penrose (definition514MarkedOneLayerMolecule source)
              (definition514MarkedEquation542Input d source fA EH)
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling source.molecule.1.data)
                (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root,
                  sourceNonroot))
        simpa only [sourceIntegrand] using
          (iso.markedIso.moleculeIso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv
            d sourceIntegrand)
    _ = _ := by rw [hroot]

/-- The same, from the global equation (5.15). -/
theorem uncheckedPenroseWeight_natural
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
        (iso.pullbackCumulant d EH) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose source epsilon fA EH z :=
  iso.uncheckedPenroseWeight_natural_ofPair (iso.equation515Instance_of_global equation515)
    epsilon fA EH z

end Definition514MarkedOrderPreservingIso

/-- The label-preserving corollary for the unchecked weight. -/
theorem Definition514MarkedExactFAtRootIso.uncheckedPenroseWeight_eq_ofPair
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (hlabels : iso.LabelPreserving)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (h515 : (iso.toOrderPreserving hlabels).Equation515Instance (penrose := penrose))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
        ((iso.toOrderPreserving hlabels).pullbackCumulant d EH) z =
      definition514MarkedEquation542UncheckedPenroseWeight penrose source epsilon fA EH z :=
  (iso.toOrderPreserving hlabels).uncheckedPenroseWeight_natural_ofPair h515 epsilon fA EH z

/-- The unchecked weight of the actual full-bounded (5.29) operator is
invariant under marked order-preserving isomorphisms of full bounded marked
molecules. -/
theorem Definition514MarkedOrderPreservingIso.uncheckedPenroseWeight_natural_ofFullBounded
    {d N ell : ℕ} {parameters : Definition57Parameters} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {penrose : Definition57SubdomainCarrierExactPenroseFamily d
      (definition57FullBoundedEmbedding N ell)}
    (h515 : Definition57FullBoundedEquation515CarrierExact d N ell penrose)
    (hsource : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule source))
    (htarget : Definition57IsFullBounded N (definition514MarkedOneLayerMolecule target))
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542UncheckedPenroseWeight
        (definition57FullBoundedPenroseExtend penrose) target epsilon fA
        (iso.pullbackCumulant d EH) z =
      definition514MarkedEquation542UncheckedPenroseWeight
        (definition57FullBoundedPenroseExtend penrose) source epsilon fA EH z :=
  iso.uncheckedPenroseWeight_natural_ofPair
    (iso.equation515Instance_ofFullBounded h515 hsource htarget) epsilon fA EH z

end

end Boltzmann.HardSphere
