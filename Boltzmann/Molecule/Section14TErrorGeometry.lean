module

public import Boltzmann.Molecule.ExactDefinition320TError
public import Boltzmann.Molecule.ODeletionSelectedComponentCarriers
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.Section14RegularizedPairCount
public import Boltzmann.Molecule.Section14TreeClassEmbedding

/-!
# The actual one-O error input in Section 14.3 Point 5

The exact creation certificate preserves the unique root and all particle
lines, retains connectivity, and adds exactly one atom. Thus the original
rho increases by exactly one. These are the actual inputs needed to apply
the existing whole-molecule DOWN tree when the source rho is zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ExactDefinition320TErrorGeneration
open Classical HardSphere LabeledMolecule
noncomputable section

variable {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (generation : ExactDefinition320TErrorGeneration p M)

include generation

/-- The actual error creation preserves the sole original root labeled one. -/
theorem section14_unique_root : MoleculeData.HasUniqueRootLabeledOne M := by
  let c := generation.created.creation
  have root := generation.source_isExactT.2.2.2.1
  obtain ⟨line, isRoot, unique⟩ := root.1
  constructor
  · refine ⟨c.lineEquiv.symm line, ?_, ?_⟩
    · exact (c.isRootLine_iff _).mpr (by simpa only [Equiv.apply_symm_apply] using isRoot)
    · intro other hother
      apply c.lineEquiv.injective
      exact (unique _ ((c.isRootLine_iff _).mp hother)).trans (c.lineEquiv.apply_symm_apply line).symm
  · intro line isRoot
    exact (generation.label_map line).trans (root.2 _ ((c.isRootLine_iff _).mp isRoot))

/-- Every target line remains connected to the retained root. -/
theorem section14_connected :
    ∀ line : M.data.incidence.Line,
      definition57ExactComponentOfLine M (M.section14RootLine generation.section14_unique_root) =
        definition57ExactComponentOfLine M line := by
  let c := generation.created.creation
  have connected := section14_exact_T_connected generation.source_isExactT
  intro line
  let first := (M.wellFormed.lineEndWellFormed.bottomEndOf
    (M.section14RootLine generation.section14_unique_root)).val
  let second := (M.wellFormed.lineEndWellFormed.bottomEndOf line).val
  apply (M.data.incidence.moleculeComponentOfEdge_eq_iff first second).mpr
  apply c.sameMoleculeComponent_of_edgeMap
  apply (generation.source.data.incidence.moleculeComponentOfEdge_eq_iff _ _).mp
  exact (generation.source.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    generation.source.wellFormed.linePathWellFormed _ _ rfl).trans
    (((connected _).symm.trans (connected _)).trans
      (generation.source.data.incidence.moleculeComponentOfEdge_eq_componentOfLine_of_owner
        generation.source.wellFormed.linePathWellFormed _ _ rfl).symm)

/-- The certified added O produces the actual nonempty, no-link error
input and raises its original recollision number by exactly one. -/
theorem section14_data :
    Nonempty M.data.incidence.Atom ∧ M.data.incidence.linkCount = 0 ∧
      M.data.incidence.atomCount = generation.source.data.incidence.atomCount + 1 ∧
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ =
        generation.source.data.incidence.recollisionNumber
          generation.source.wellFormed.bondOrientation Finset.univ + 1 := by
  let c := generation.created.creation
  have atoms : M.data.incidence.atomCount = generation.source.data.incidence.atomCount + 1 := by
    have equiv := Fintype.card_congr c.atomEquiv
    have card : Fintype.card (RetainedODeletionAtom c.site) =
        Fintype.card M.data.incidence.Atom - 1 := by
      simpa only [RetainedODeletionAtom, Fintype.card_subtype_eq] using
        Fintype.card_subtype_compl (fun atom : M.data.incidence.Atom => atom = c.site.atom)
    have positive : 0 < Fintype.card M.data.incidence.Atom :=
      Fintype.card_pos_iff.mpr ⟨c.site.atom⟩
    simpa only [RawIncidence.atomCount, Identity.card] using (show Fintype.card M.data.incidence.Atom = Fintype.card generation.source.data.incidence.Atom + 1 by omega)
  have links : M.data.incidence.linkCount = generation.source.data.incidence.linkCount :=
    by simpa only [RawIncidence.linkCount, Identity.card] using Fintype.card_congr c.linkEquiv
  refine ⟨⟨c.site.atom⟩, links.trans generation.source_isExactT.2.2.1, atoms, ?_⟩
  rw [section14_connected_rho_card M _ generation.section14_connected,
    section14_connected_rho_card generation.source _
      (section14_exact_T_connected generation.source_isExactT), atoms]
  have lines : M.data.incidence.lineCount = generation.source.data.incidence.lineCount :=
    by simpa only [RawIncidence.lineCount, Identity.card] using Fintype.card_congr c.lineEquiv
  rw [lines, Nat.cast_add, Nat.cast_one]
  ring

end
end Boltzmann.Molecule.ExactDefinition320TErrorGeneration
