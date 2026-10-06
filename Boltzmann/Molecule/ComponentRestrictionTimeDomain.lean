module

public import Boltzmann.Molecule.ComponentRestrictionPrecedes
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# The exact associated time domain under complete component restriction

Locked source: arXiv:2408.07818v3, Definition 7.3(3), equation (7.5),
with the original layers and parent orientation of Definitions 3.1--3.5.

The strict real associated-time domain on the target is exactly the
original strict layer inequalities and original parent inequalities on
ALL retained source atoms. No parent constraint or boundary inequality is
dropped inside the selected components. The full source domain therefore
restricts to the target domain for arbitrary real atom clocks and either
atom kind. This does not assert a converse for omitted source components,
a measure factorization, or a dynamics/reduction acceptance statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ComponentRestrictionRealization

variable {source target : MoleculeData}
  {components : Finset source.incidence.MoleculeComponent}

/-- Exact source-facing characterization of the target's strict real
domain: every retained source atom keeps its original layer, and every
parent relation between retained atoms keeps its original time order. -/
theorem pullbackRealAtomTimes_mem_realAssociatedTimeDomain_iff
    (restriction : ComponentRestrictionRealization source target components)
    (tau : PositiveLayerWidth) (times : Definition73RealAtomTimes source.incidence) :
    (fun atom => times (restriction.atomEquiv.symm atom).1) ∈
        definition73RealAssociatedTimeDomain target.layers tau ↔
      (∀ atom : ComponentRestrictionAtom source components,
        (((source.layers.atomLayer atom.1).1 : ℝ) - 1) * (tau.1 : ℝ) < times atom.1 ∧
          times atom.1 < ((source.layers.atomLayer atom.1).1 : ℝ) * (tau.1 : ℝ)) ∧
      ∀ parent child : ComponentRestrictionAtom source components,
        source.incidence.Parent parent.1 child.1 → times child.1 < times parent.1 := by
  have layers (atom : ComponentRestrictionAtom source components) :
      (target.layers.atomLayer (restriction.atomEquiv atom)).1 =
        (source.layers.atomLayer atom.1).1 := by
    simpa only [AtomLayer.val_cast] using
      congrArg Subtype.val (restriction.atomLayer_map atom)
  constructor
  · intro member
    constructor
    · intro atom
      have result := member.1 (restriction.atomEquiv atom)
      simpa only [layers, Equiv.symm_apply_apply] using result
    · intro parent child related
      have result := member.2 (restriction.atomEquiv parent) (restriction.atomEquiv child)
        ((restriction.parent_iff parent child).mpr related)
      simpa only [Equiv.symm_apply_apply] using result
  · rintro ⟨layerBounds, parentOrder⟩
    constructor
    · intro atom
      have result := layerBounds (restriction.atomEquiv.symm atom)
      have layer := layers (restriction.atomEquiv.symm atom)
      simp only [Equiv.apply_symm_apply] at layer
      simpa only [layer] using result
    · intro parent child related
      have retainedRelated :
          source.incidence.Parent (restriction.atomEquiv.symm parent).1
            (restriction.atomEquiv.symm child).1 :=
        (restriction.parent_iff (restriction.atomEquiv.symm parent)
          (restriction.atomEquiv.symm child)).mp (by
            simpa only [Equiv.apply_symm_apply] using related)
      exact parentOrder _ _ retainedRelated

/-- The literal strict source domain restricts to the exact target domain,
without changing clocks, layer endpoints, widths or parent orientation. -/
theorem pullbackRealAtomTimes_mem_realAssociatedTimeDomain
    (restriction : ComponentRestrictionRealization source target components)
    (tau : PositiveLayerWidth) (times : Definition73RealAtomTimes source.incidence)
    (member : times ∈ definition73RealAssociatedTimeDomain source.layers tau) :
    (fun atom => times (restriction.atomEquiv.symm atom).1) ∈
      definition73RealAssociatedTimeDomain target.layers tau := by
  apply (restriction.pullbackRealAtomTimes_mem_realAssociatedTimeDomain_iff tau times).mpr
  exact ⟨fun atom => member.1 atom.1,
    fun parent child related => member.2 parent.1 child.1 related⟩

end Boltzmann.Molecule.ComponentRestrictionRealization
