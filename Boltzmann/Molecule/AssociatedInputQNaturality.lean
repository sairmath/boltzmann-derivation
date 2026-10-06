module

public import Boltzmann.Molecule.InitialLinkFactorNaturality
public import Boltzmann.Molecule.AssociatedInputLineNaturality

/-!
# Exact naturality of the literal associated input Q

Source: locked arXiv:2408.07818v3, complete printed pages 25--27 and
32--34, Definitions 3.1, 3.22--3.23 and equations (3.9), (3.12)--(3.13).

The actual link-distance proof and exact finite line-product reindexing
together identify the COMPLETE input Q under a molecule-data isomorphism.
No desired input equality is a premise. Arbitrary compatible normalized
charts are allowed; the canonical charts satisfy that existing condition.

The target initial-link convention is the actual pullback of the source
convention along the inverse link equivalence. This preserves the selected
branch at separation=epsilon, where the printed inequalities overlap.
Unrelated admissible witnesses are not identified. The SAME fA, epsilon,
positive tau, start times and free-flight shifts occur on both sides.

Taking absolute values gives the literal unsigned input used in (3.12).
This is a finite-factor identity, not a theorem about prescribed flow,
associated-integral convergence, quotient descent or weighted (5.88).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

noncomputable section

/-- The literal equation-(3.13) input is preserved by exact molecule-data
transport and compatible charts, with boundary choices genuinely transported. -/
theorem associatedInputQ_ofBoundary_comp_configurationEquiv
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (hLo : 1 ≤ source.layers.bounds.ellLo)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (tau : PositiveLayerWidth) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d)
    (boundary : source.incidence.Link → InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    associatedInputQ hLo sourceLabels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary sourceWF sourceLabels epsilon boundary)
        (iso.configurationEquiv d z) =
      associatedInputQ (iso.ellLo_eq ▸ hLo) targetLabels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary targetWF targetLabels epsilon
          (fun link ↦ boundary (iso.incidenceIso.linkEquiv.symm link))) z := by
  exact congrArg₂ (fun a b : ℝ ↦ a * b)
    (iso.initialLinkFactor_comp_configurationEquiv sourceWF targetWF
      sourceLabels targetLabels compatible boundary epsilon z)
    (iso.associatedInputLineProduct_eq_of_compatible d hLo
      sourceLabels targetLabels compatible tau fA z)

/-- The absolute value used as the unsigned transport input in (3.12)
has the SAME exact covariance; no sign or integral premise is required. -/
theorem absoluteAssociatedInputQ_ofBoundary_comp_configurationEquiv
    {d : ℕ} {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed)
    (hLo : 1 ≤ source.layers.bounds.ellLo)
    (sourceLabels : NormalizedLineLabeling source.incidence)
    (targetLabels : NormalizedLineLabeling target.incidence)
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    (tau : PositiveLayerWidth) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d)
    (boundary : source.incidence.Link → InitialLinkBoundaryConvention)
    (z : Boltzmann.Configuration d target.incidence.lineCount) :
    absoluteAssociatedInputQ hLo sourceLabels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary sourceWF sourceLabels epsilon boundary)
        (iso.configurationEquiv d z) =
      absoluteAssociatedInputQ (iso.ellLo_eq ▸ hLo) targetLabels tau fA
        (AdmissibleInitialLinkFactor.ofBoundary targetWF targetLabels epsilon
          (fun link ↦ boundary (iso.incidenceIso.linkEquiv.symm link))) z :=
  congrArg abs (iso.associatedInputQ_ofBoundary_comp_configurationEquiv
    sourceWF targetWF hLo sourceLabels targetLabels compatible tau epsilon fA boundary z)

end

end Boltzmann.Molecule.MoleculeDataIso
