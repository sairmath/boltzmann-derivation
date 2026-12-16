module

public import Boltzmann.Molecule.ActualOffLayerComponentRank
public import Boltzmann.Estimates.ActualRefiningOriginalLayerBudget

/-!
# A SAME refining prefix preserves every other actual layer's component cap

Definition 12.8 and Proposition 12.9, full proof Parts 1--3,
printed137--139 of the locked arXiv:2408.07818v3 paper. After one layer
has its component cap, refining another layer must preserve that cap
on the SAME final molecule. Induct over the existing actual prefix;
the refining predicate derives every surgery's off-layer fact.

The only quantitative input is the ORIGINAL queried actual-cut cap.
Intermediate caps follow from the proved one-step component equality.
No new target, arbitrary cap error, successful block, forest or fullness
premise is introduced. Empty prefixes and empty-line components remain.
Final per-member finite-layer assembly and thin indices are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

noncomputable section

private theorem c2652_cap_cast (data : MoleculeData) (wf : data.WellFormed)
    {first second : AtomLayer data.layers.bounds} (same : first = second) (Gamma : ℤ)
    (cap : ∀ component : (data.layerCutMoleculeData wf first).incidence.MoleculeComponent,
      (data.layerCutMoleculeData wf first).incidence.moleculeComponentRecollisionNumber
        (data.layerCutMoleculeData_wellFormed wf first).bondOrientation component ≤ Gamma) :
    ∀ component : (data.layerCutMoleculeData wf second).incidence.MoleculeComponent,
      (data.layerCutMoleculeData wf second).incidence.moleculeComponentRecollisionNumber
        (data.layerCutMoleculeData_wellFormed wf second).bondOrientation component ≤ Gamma := by
  cases same
  exact cap

/-- The SAME actual refining prefix in a different physical layer preserves
the original all-complete-component INTEGER cap on the queried actual cut.
The queried layer is transported by this prefix's literal bounds equality;
all intermediate caps and off-layer surgery conditions are derived. -/
theorem componentRecollisionNumber_le_of_refining_ne
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ (refined query : AtomLayer source.layers.bounds),
      trace.IsExactLayerRefining refined → refined ≠ query →
      ∀ (Gamma : ℤ),
      (∀ component :
          (source.layerCutMoleculeData trace.source_wellFormed query).incidence.MoleculeComponent,
        (source.layerCutMoleculeData trace.source_wellFormed query).incidence.moleculeComponentRecollisionNumber
          (source.layerCutMoleculeData_wellFormed trace.source_wellFormed query).bondOrientation
            component ≤ Gamma) →
      ∀ component : (target.layerCutMoleculeData trace.target_wellFormed
          (AtomLayer.cast trace.bounds_eq query)).incidence.MoleculeComponent,
        (target.layerCutMoleculeData trace.target_wellFormed
            (AtomLayer.cast trace.bounds_eq query)).incidence.moleculeComponentRecollisionNumber
          (target.layerCutMoleculeData_wellFormed trace.target_wellFormed
            (AtomLayer.cast trace.bounds_eq query)).bondOrientation component ≤ Gamma := by
  induction trace with
  | done _ _ =>
      intro refined query _ _ Gamma sourceCap
      exact sourceCap
  | @step source middle target first rest ih =>
      intro refined query refining distinct Gamma sourceCap
      have outside : source.layers.atomLayer first.site.atom ≠ query :=
        fun equal => distinct (refining.1.symm.trans equal)
      have nextDistinct : AtomLayer.cast first.bounds_eq refined ≠
          AtomLayer.cast first.bounds_eq query := by
        intro equal
        apply distinct
        apply Subtype.ext
        simpa only [AtomLayer.val_cast] using congrArg Subtype.val equal
      have next := first.offLayer_componentRecollisionNumber_le
        query outside Gamma sourceCap
      have final := ih (AtomLayer.cast first.bounds_eq refined)
        (AtomLayer.cast first.bounds_eq query) refining.2.2 nextDistinct Gamma next
      have sameLayer : AtomLayer.cast rest.bounds_eq (AtomLayer.cast first.bounds_eq query) =
          AtomLayer.cast (ODeletionPrefix.step first rest).bounds_eq query := by
        apply Subtype.ext
        simp only [AtomLayer.val_cast]
      exact c2652_cap_cast target rest.target_wellFormed sameLayer Gamma final

end
end Boltzmann.Molecule.ODeletionPrefix
