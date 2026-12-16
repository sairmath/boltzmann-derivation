module

public import Boltzmann.HardSphere.Definition514CoherentCumulantNormalization
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# The equation-(5.42) integrability premise at almost every root configuration

Locked source: arXiv:2408.07818v3, equation (5.42) and Proposition 5.16,
printed pages 49-50; Definition 3.23, printed page 33.

`Definition514MarkedEquation542Integrable` asks that the non-root section of
the equation-(5.42) integrand be integrable at *every* root configuration,
and the orbit and normalized-orbit premises of the equation-(5.61) chain
repeat that for every relabeling.  The paper's `f^A` and `E_H` are `L^1`
functions, and its integrals are `L^1` in all variables; Fubini then gives
integrability of the non-root section at almost every root configuration,
and no more.

This file states the three premises in that almost-everywhere form and
proves each from joint integrability of the corresponding integrand over the
full configuration, by `Integrable.ae_integrable_nonroot_of_assemble`.  The
pointwise premises imply the almost-everywhere ones trivially.  Joint
integrability of the (5.42) integrand itself is not derived here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The equation-(5.42) integrand on the full configuration carrier. -/
def definition514MarkedEquation542FullIntegrand
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ) :
    Boltzmann.Configuration d marked.molecule.1.data.incidence.lineCount → ℝ :=
  penrose (definition514MarkedOneLayerMolecule marked)
    (definition514MarkedEquation542Input d marked fA EH)

/-- The equation-(5.42) integrability premise at almost every root
configuration. -/
def Definition514MarkedEquation542IntegrableAE
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ) : Prop :=
  ∀ᵐ root : MoleculeRootConfiguration d marked.molecule.1.data,
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data ↦
        definition514MarkedEquation542FullIntegrand penrose marked fA EH
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
            (root, nonroot)))

/-- The pointwise premise implies the almost-everywhere one. -/
theorem Definition514MarkedEquation542Integrable.toAE
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {fA : Boltzmann.PhasePoint d → ℝ}
    {EH : Definition514MarkedLabelConfiguration d marked → ℝ}
    (h : Definition514MarkedEquation542Integrable penrose marked fA EH) :
    Definition514MarkedEquation542IntegrableAE penrose marked fA EH :=
  Filter.Eventually.of_forall h

/-- **Fubini.**  Joint integrability of the equation-(5.42) integrand gives
the almost-everywhere premise. -/
theorem definition514MarkedEquation542IntegrableAE_of_integrable
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (h : Integrable (definition514MarkedEquation542FullIntegrand penrose marked fA EH)) :
    Definition514MarkedEquation542IntegrableAE penrose marked fA EH :=
  Integrable.ae_integrable_nonroot_of_assemble d marked.molecule.1.data
    (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data) h

/-- The orbit premise at almost every root configuration. -/
def Definition514MarkedOrbitIntegrableAE
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d) : Prop :=
  ∀ permutation : NonrootLinePermutation marked.molecule.1,
    Definition514MarkedEquation542IntegrableAE penrose
      (definition514MarkedRelabelByNonrootPermutation marked permutation) fA
      (cumulant.value
        (definition514MarkedRelabelByNonrootPermutation marked permutation).previousLabels)

theorem Definition514MarkedOrbitIntegrable.toAE
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {marked : Definition514MarkedExactFAtRoot parameters ell Q}
    {fA : Boltzmann.PhasePoint d → ℝ}
    {cumulant : Definition514RelabelingCoherentCumulant d}
    (h : Definition514MarkedOrbitIntegrable penrose marked fA cumulant) :
    Definition514MarkedOrbitIntegrableAE penrose marked fA cumulant :=
  fun permutation ↦ (h permutation).toAE

theorem definition514MarkedOrbitIntegrableAE_of_integrable
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (h : ∀ permutation : NonrootLinePermutation marked.molecule.1,
      Integrable (definition514MarkedEquation542FullIntegrand penrose
        (definition514MarkedRelabelByNonrootPermutation marked permutation) fA
        (cumulant.value
          (definition514MarkedRelabelByNonrootPermutation marked permutation).previousLabels))) :
    Definition514MarkedOrbitIntegrableAE penrose marked fA cumulant :=
  fun permutation ↦
    definition514MarkedEquation542IntegrableAE_of_integrable penrose _ fA _ (h permutation)

/-- The normalized-orbit premise at almost every root configuration. -/
def Definition514MarkedNormalizedOrbitIntegrableAE
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d) : Prop :=
  ∀ marked : Definition514MarkedExactFAtRoot parameters ell Q,
    Definition514MarkedOrbitIntegrableAE penrose
      (definition514QNormalizedMarkedExactFAtRoot marked) fA cumulant

theorem Definition514MarkedNormalizedOrbitIntegrable.toAE
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    {fA : Boltzmann.PhasePoint d → ℝ}
    {cumulant : Definition514RelabelingCoherentCumulant d}
    (h : Definition514MarkedNormalizedOrbitIntegrable (parameters := parameters) (ell := ell)
      (Q := Q) penrose fA cumulant) :
    Definition514MarkedNormalizedOrbitIntegrableAE (parameters := parameters) (ell := ell)
      (Q := Q) penrose fA cumulant :=
  fun marked ↦ (h marked).toAE

end

end Boltzmann.HardSphere
