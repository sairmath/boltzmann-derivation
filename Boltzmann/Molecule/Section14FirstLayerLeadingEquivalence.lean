module

public import Boltzmann.Molecule.Section14RestoreLeadingLayer

/-! # The original leading quotient is unchanged by the paper's layer normalization -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- Every first-layer leading class is the normalization of an actual
original-layer leading class with the identical cutoff parameters. -/
theorem section14LeadingClassFirstLayer_surjective
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :
    Function.Surjective (section14LeadingClassFirstLayer parameters (n := n)) := by
  intro C
  refine Quotient.inductionOn C ?_
  intro M
  refine ⟨Quotient.mk (representativeSetoid (Section14ActualLeadingRepresentative parameters n))
    ⟨M.1.section14RestoreLeadingLayer parameters M.2.exactT.2.2.1, M.2.restoreLayer⟩, ?_⟩
  exact Quotient.sound ⟨M.1.section14RestoreLeadingLayer_firstLayerIso parameters M.2.exactT.2.2.1
    M.2.exactT.1 M.2.exactT.2.1⟩

/-- The actual layer change in (14.2) is a genuine equivalence of the
original leading quotients, with all original end decorations retained. -/
def section14LeadingClassFirstLayerEquiv
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :
    Section14ActualLeadingClass parameters n ≃
      Section14ActualLeadingClass parameters.section14FirstLayer n :=
  Equiv.ofBijective (section14LeadingClassFirstLayer parameters)
    ⟨section14LeadingClassFirstLayer_injective parameters n,
      section14LeadingClassFirstLayer_surjective parameters n⟩

/-- Sums transport through the original layer change with coefficient one.
The function is evaluated on the normalized original class, as required by
the already proved retained integral clock identity. -/
theorem section14LeadingClassFirstLayer_sum (parameters : MoleculeData.Definition320TParameters)
    (n : ℕ) (f : Section14ActualLeadingClass parameters.section14FirstLayer n → ℝ) :
    letI := section14ActualLeadingClass_finite parameters n
    letI := section14ActualLeadingClass_finite parameters.section14FirstLayer n
    letI := Fintype.ofFinite (Section14ActualLeadingClass parameters n)
    letI := Fintype.ofFinite (Section14ActualLeadingClass parameters.section14FirstLayer n)
    (∑ C : Section14ActualLeadingClass parameters n, f (section14LeadingClassFirstLayer parameters C)) =
      ∑ C : Section14ActualLeadingClass parameters.section14FirstLayer n, f C := by
  letI := section14ActualLeadingClass_finite parameters n
  letI := section14ActualLeadingClass_finite parameters.section14FirstLayer n
  letI := Fintype.ofFinite (Section14ActualLeadingClass parameters n)
  letI := Fintype.ofFinite (Section14ActualLeadingClass parameters.section14FirstLayer n)
  exact (section14LeadingClassFirstLayerEquiv parameters n).sum_comp f

end
end Boltzmann.Molecule
