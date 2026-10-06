module

public import Boltzmann.HardSphere.Section5TopologicalNormalizedPartition
public import Boltzmann.HardSphere.Remark513Equation532BoundedSingleLayerNormalizedFiniteCode

/-!
# Countability of the original fixed-marking physical classes

The previous bounded raw-incidence code already contains every normalized
single-layer labeled molecule. Taking its countable union over the five
natural bounds allows a common conull set for ALL original classes.
No new molecule encoding or equivalence relation is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

private abbrev ClassCode (N ell : ℕ) :=
  Σ bounds : ℕ × ℕ × ℕ × ℕ × ℕ,
    BoundedSingleLayerNormalizedLabeledMolecule bounds.1 bounds.2.1 bounds.2.2.1
      bounds.2.2.2.1 bounds.2.2.2.2 ell N

private def representativeCode {N ell Lambda Gamma : ℕ}
    (M : NormalizedPhysicalCRepresentative N ell Lambda Gamma) : ClassCode N ell := by
  let labeled := definition55BoundedFullPhysicalOneLayerCMoleculeLabeled M.1
  have labels : labeled.labels.labelSet = Finset.Icc 1 N :=
    definition510BaseLineLabeling_labelSet M.1.1.toFullOneLayerCMolecule
  have particles : labeled.data.incidence.particleLineNumber = N := by
    rw [← labeled.labels.card_labelSet, labels]
    simp
  refine ⟨⟨labeled.data.incidence.atomCount, labeled.data.incidence.edgeCount,
    labeled.data.incidence.portCount, labeled.data.incidence.lineCount,
    labeled.data.incidence.linkCount⟩, labeled, ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    ⟨M.1.1.1.1.lowestLayer_eq, M.1.1.1.1.highestLayer_eq⟩, particles, ?_⟩
  change labeled.labels.labelSet = Finset.Icc 1 labeled.data.incidence.particleLineNumber
  rw [particles, labels]

/-- The EXISTING physical quotient is countable. The already proved finite
raw code is reused; equality of coded representatives gives a genuine
physical isomorphism, hence equality in the ORIGINAL quotient. -/
theorem normalizedPhysicalCClass_countable (N ell Lambda Gamma : ℕ) :
    Countable (NormalizedPhysicalCClass N ell Lambda Gamma) := by
  letI (bounds : ℕ × ℕ × ℕ × ℕ × ℕ) : Finite
      (BoundedSingleLayerNormalizedLabeledMolecule bounds.1 bounds.2.1 bounds.2.2.1
        bounds.2.2.2.1 bounds.2.2.2.2 ell N) :=
    boundedSingleLayerNormalizedLabeledMolecule_finite _ _ _ _ _ _ _
  let encode : NormalizedPhysicalCClass N ell Lambda Gamma → ClassCode N ell :=
    fun cls => representativeCode cls.out
  apply Function.Injective.countable (f := encode)
  intro first second equal
  have same : definition55BoundedFullPhysicalOneLayerCMoleculeLabeled first.out.1 =
      definition55BoundedFullPhysicalOneLayerCMoleculeLabeled second.out.1 :=
    congrArg (fun code : ClassCode N ell => code.2.1) equal
  have physical : Nonempty (PhysicalLabeledMoleculeIso
      (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled first.out.1)
      (definition55BoundedFullPhysicalOneLayerCMoleculeLabeled second.out.1)) := by
    rw [same]
    exact ⟨PhysicalLabeledMoleculeIso.refl _⟩
  have quotientEq : Quotient.mk (normalizedPhysicalCSetoid N ell Lambda Gamma) first.out =
      Quotient.mk (normalizedPhysicalCSetoid N ell Lambda Gamma) second.out := Quotient.sound physical
  simpa only [Quotient.out_eq] using quotientEq

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
