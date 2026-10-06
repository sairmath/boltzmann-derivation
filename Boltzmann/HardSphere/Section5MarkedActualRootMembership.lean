module

public import Boltzmann.HardSphere.Section5MarkedActualSignedOperator

/-!
# Actual external-root membership for marked components

The original retained owner has root labels exactly `[1,s]`. Its actual
component restrictions preserve both root-line status and literal labels.
Thus a data isomorphism between actual marked components automatically
transports the external-root predicate, including between different root
thresholds. No additional root-membership premise is needed for (5.61).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
noncomputable section

private theorem component_root_iff
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot M Hprev))
    (line : (definition514ComponentPart M Hprev part).data.incidence.Line) :
    (definition514ComponentPart M Hprev part).data.layers.IsRootLine line ↔
      (definition514ComponentPart M Hprev part).labels line ∈ Q := by
  let restriction := definition514ActualComponentRestriction M Hprev part
  have inherited := restriction.isRootLine_iff (restriction.lineEquiv.symm line)
  rw [Equiv.apply_symm_apply, definition514ActualComponentRestriction_line_source] at inherited
  rw [← definition514ComponentLineEmbedding_label M Hprev part line]
  refine inherited.trans ?_
  let original := definition514ComponentLineEmbedding M Hprev part line
  change M.1.data.layers.IsRootLine original ↔ M.1.labels original ∈ Q
  constructor
  · intro root
    have member := (M.1.labels.mem_rootLabelSet M.1.data.layers (M.1.labels original)).mpr
      ⟨original, root, rfl⟩
    simpa only [definition57ExactFAtRoot_rootLabelSet_eq] using member
  · intro member
    have inRoots : M.1.labels original ∈ M.1.labels.rootLabelSet M.1.data.layers := by
      rw [definition57ExactFAtRoot_rootLabelSet_eq]
      exact member
    obtain ⟨rootLine, isRoot, sameLabel⟩ :=
      (M.1.labels.mem_rootLabelSet M.1.data.layers (M.1.labels original)).mp inRoots
    have sameLine := M.1.labels.injective sameLabel
    simpa only [sameLine] using isRoot

/-- On every original marked component, being a root line is exactly having
its inherited physical label in the original root interval. -/
theorem markedActualComponent_isRootLine_iff_label_mem
    {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev))
    (line : (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev part).molecule.data.incidence.Line) :
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev part).molecule.data.layers.IsRootLine line ↔
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev part).molecule.labels line ∈ Finset.Icc 1 s :=
  component_root_iff ((canonicalSourceSplit split).retainedOwnerMolecule small) Hprev part line

/-- The actual component data map supplies the external-root membership law
even when the original ambient root intervals have different endpoints. -/
theorem markedActualComponent_rootMembership_of_dataIso
    {N K ell s t : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N} {t_le_K : t ≤ K}
    {first : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
    {second : Definition510Equation525526PhysicalSplitBoundary K ell t parameters t_le_K}
    (firstSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal first) s_le_N).AllRootComponentsSmall
      parameters.Lambda first.source.2.1.1)
    (secondSmall : (definition510RootedTruncatedPenroseData (retainedBaseOriginal second) t_le_K).AllRootComponentsSmall
      parameters.Lambda second.source.2.1.1)
    (firstH secondH : Finset ℕ)
    (firstPart : Option (Definition514SingleRoot ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH))
    (secondPart : Option (Definition514SingleRoot ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH))
    (iso : MoleculeDataIso
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.data)
    (line : (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.data.incidence.Line) :
    (definition514ActualComponentOneLayerMolecule
      ((canonicalSourceSplit second).retainedOwnerMolecule secondSmall) secondH secondPart).molecule.labels
        (iso.incidenceIso.lineEquiv line) ∈ Finset.Icc 1 t ↔
      (definition514ActualComponentOneLayerMolecule
        ((canonicalSourceSplit first).retainedOwnerMolecule firstSmall) firstH firstPart).molecule.labels line ∈ Finset.Icc 1 s :=
  (markedActualComponent_isRootLine_iff_label_mem second secondSmall secondH secondPart
    (iso.incidenceIso.lineEquiv line)).symm.trans
      ((iso.isRootLine_iff line).trans
        (markedActualComponent_isRootLine_iff_label_mem first firstSmall firstH firstPart line))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
