module

public import Boltzmann.Molecule.Section14TreeMembership
public import Boltzmann.Molecule.Section15RootPaddingCore

/-!
# An actual original representative of the free source term

Reuse the already constructed empty-word spectator on the original label
{1}. Its original single layer, complete connectedness and zero bond rank
produce every exact T clause below the strict particle cutoff.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- The original empty-word molecule on the sole root has zero rho. -/
theorem section14_zeroOrder_canonical_rho (ell : ℕ) :
    (section15RootSpectators ell {1}).data.incidence.recollisionNumber
      (section15RootSpectators ell {1}).wellFormed.bondOrientation Finset.univ = 0 := by
  let M := section15RootSpectators ell {1}
  letI : IsEmpty M.data.incidence.Atom := ⟨fun atom => Fin.elim0 atom.val⟩
  letI : IsEmpty M.data.incidence.BondEdge :=
    ⟨fun bond => isEmptyElim (M.wellFormed.bondOrientation.parentAtom bond)⟩
  change M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0
  simp [RawIncidence.recollisionNumber, RawIncidence.bondNumberWithin,
    RawIncidence.bondsWithin, RawIncidence.bondComponentNumber]

/-- The existing empty-word construction is a genuine member of the
original exact T family, with every printed cluster clause proved. -/
theorem section14_zeroOrder_canonical_T
    (parameters : MoleculeData.Definition320TParameters) (particleCap : 1 < parameters.clusterCap) :
    MoleculeData.ExactIsTRepresentative parameters (section15RootSpectators parameters.ell {1}) := by
  let M := section15RootSpectators parameters.ell {1}
  have count : M.data.incidence.lineCount = 1 := by
    simpa only [Finset.card_singleton] using (section15RootSpectators_counts parameters.ell {1}).2.1
  letI : Unique M.data.incidence.Line := Classical.choice
    (Fintype.card_eq_one_iff_nonempty_unique.mp (by simpa only [Identity.card] using count))
  have label (line : M.data.incidence.Line) : M.labels line = 1 := by
    have member := M.labels.mem_labelSet (M.labels line) |>.mpr ⟨line, rfl⟩
    rw [section15RootSpectators_labelSet, Finset.mem_singleton] at member
    exact member
  have root (line : M.data.incidence.Line) : M.data.layers.IsRootLine line := by
    apply (section15RootLayerMolecule_root_iff (section15EmptyWordMolecule {1}) parameters.ell {1} rfl line).mpr
    exact Finset.mem_singleton.mpr (label line)
  have uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M :=
    ⟨⟨default, root default, fun _ _ => Subsingleton.elim _ _⟩, fun line _ => label line⟩
  apply section14_tree_is_exact_T parameters M rfl rfl rfl uniqueRoot
  · intro line
    exact congrArg (HardSphere.definition57ExactComponentOfLine M) (Subsingleton.elim _ line)
  · exact section14_zeroOrder_canonical_rho parameters.ell
  · exact count ▸ particleCap

end
end Boltzmann.Molecule
