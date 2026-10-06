module

public import Boltzmann.Molecule.Section14FirstLayerIsomorphism
public import Boltzmann.Molecule.Section14FirstLayerTreeMembership
public import Boltzmann.Molecule.Section14ActualLeadingFamily

/-!
# The actual leading-class inclusion under the first-layer change

Only the physical layer index is reset; all original cutoff parameters
are retained. The actual leading representative is reconstructed from
the exact T component clause and the unchanged finite data. The original
isomorphism transport and reflection prove the quotient inclusion is
injective, preserving one summand per original class in (14.2)-(14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- Reset only the physical layer index after the clock change in (14.2).
The original cutoff and recollision parameters remain literal. -/
def MoleculeData.Definition320TParameters.section14FirstLayer
    (parameters : MoleculeData.Definition320TParameters) : MoleculeData.Definition320TParameters :=
  { parameters with
    ell := 1
    ell_positive := le_rfl
    ell_le_L := parameters.ell_positive.trans parameters.ell_le_L }

/-- Every actual original leading T representative enters the corresponding
first-layer leading family, with all original incidence and boundary data. -/
theorem Section14ActualLeadingRepresentative.firstLayer
    {parameters : MoleculeData.Definition320TParameters} {n : ℕ} {M : LabeledMolecule}
    (leading : Section14ActualLeadingRepresentative parameters n M) :
    Section14ActualLeadingRepresentative parameters.section14FirstLayer n
      (M.section14FirstLayer leading.exactT.2.2.1) where
  exactT := section14_tree_is_exact_T parameters.section14FirstLayer
    (M.section14FirstLayer leading.exactT.2.2.1) rfl rfl leading.exactT.2.2.1
    (M.section14FirstLayer_uniqueRoot leading.exactT.2.2.1 leading.exactT.2.2.2.1)
    (M.section14FirstLayer_connected leading.exactT.2.2.1 leading.exactT.2.2.2.1
      (section14_exact_T_connected leading.exactT)) leading.rhoZero leading.particleCap
  rhoZero := leading.rhoZero
  particleCap := leading.particleCap
  atomCount := leading.atomCount
  hasAtom := leading.hasAtom
  fixedRootEnd := by
    intro edge
    change M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
      edge = (M.wellFormed.lineEndWellFormed.topEndOf
        ((M.section14FirstLayer leading.exactT.2.2.1).section14RootLine
          (M.section14FirstLayer_uniqueRoot leading.exactT.2.2.1 leading.exactT.2.2.2.1))).val
    rw [M.section14FirstLayer_rootLine leading.exactT.2.2.1 leading.exactT.2.2.2.1]
    exact leading.fixedRootEnd edge

/-- The literal first-layer change on the original leading T quotient. -/
def section14LeadingClassFirstLayer
    (parameters : MoleculeData.Definition320TParameters) {n : ℕ} :
    Section14ActualLeadingClass parameters n → Section14ActualLeadingClass parameters.section14FirstLayer n :=
  Quotient.map (fun M => ⟨M.1.section14FirstLayer M.2.exactT.2.2.1, M.2.firstLayer⟩)
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      exact ⟨iso.section14FirstLayer source.2.exactT.2.2.1 target.2.exactT.2.2.1⟩)

/-- Distinct original leading classes stay distinct after the numerical
layer change; no end-decoration quotient or multiplicity is introduced. -/
theorem section14LeadingClassFirstLayer_injective
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :
    Function.Injective (section14LeadingClassFirstLayer parameters (n := n)) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  obtain ⟨iso⟩ : LabeledMoleculeEquivalent
      (source.1.section14FirstLayer source.2.exactT.2.2.1)
      (target.1.section14FirstLayer target.2.exactT.2.2.1) :=
    @Quotient.exact {M : LabeledMolecule //
      Section14ActualLeadingRepresentative parameters.section14FirstLayer n M}
      (representativeSetoid (Section14ActualLeadingRepresentative parameters.section14FirstLayer n)) _ _ equal
  exact Quotient.sound ⟨LabeledMoleculeIso.section14FromFirstLayer
    source.2.exactT.2.2.1 target.2.exactT.2.2.1
    (source.2.exactT.1.trans source.2.exactT.2.1.symm)
    (target.2.exactT.1.trans target.2.exactT.2.1.symm)
    (LayerBounds.ext' (source.2.exactT.1.trans target.2.exactT.1.symm)
      (source.2.exactT.2.1.trans target.2.exactT.2.1.symm)) iso⟩

end
end Boltzmann.Molecule
