module

public import Boltzmann.HardSphere.AllODeletionComponentRestrictionChain

/-!
# Actual complete-deletion chains for the Definition-5.14 components

The residual and each single-root part are the already constructed actual
Definition-5.14 component molecules, with their original line embeddings.
Applying the proved whole-union localization to the supplied ambient chain
constructs an actual complete deletion of each such molecule.

The terminal comparison uses the original-slot inverse-cluster selection,
not a new component set. The proved equality with the iterated selection
justifies transport of the full terminal isomorphism and its literal line
reader. It also identifies the composite line map with the previously
proved actual line-carrier square. No count-based equivalence is used.

This is a structural surgery statement for the complete residual union and
the actual single-root components, including empty residuals and atom-free
lines. It supplies neither prescribed-flow compatibility nor the physical
operator identity (5.59).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

/-- Transport along equality of the literal selected component finsets.
This changes no restriction data and makes no isomorphism-equality claim. -/
private def retargetRestrictionIso
    {ambient localTarget : MoleculeData} (wellFormed : ambient.WellFormed)
    {first second : Finset ambient.incidence.MoleculeComponent}
    (equality : first = second)
    (iso : MoleculeDataIso localTarget
      (componentRestrictionData ambient wellFormed first)) :
    MoleculeDataIso localTarget
      (componentRestrictionData ambient wellFormed second) := by
  cases equality
  exact iso

/-- The exact ambient line reader is unchanged by equality transport of the
literal selected component finset. -/
private theorem retargetRestrictionIso_line_source
    {ambient localTarget : MoleculeData} (wellFormed : ambient.WellFormed)
    {first second : Finset ambient.incidence.MoleculeComponent}
    (equality : first = second)
    (iso : MoleculeDataIso localTarget
      (componentRestrictionData ambient wellFormed first))
    (line : localTarget.incidence.Line) :
    ((canonicalComponentRestrictionRealization wellFormed second).lineEquiv.symm
      ((retargetRestrictionIso wellFormed equality iso).incidenceIso.lineEquiv line)).1 =
      ((canonicalComponentRestrictionRealization wellFormed first).lineEquiv.symm
        (iso.incidenceIso.lineEquiv line)).1 := by
  cases equality
  rfl

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q)
    {target : MoleculeData} (deletion : AllODeletion M.1.data target)
    (Hprev : Finset ℕ) (part : Option (Definition514SingleRoot M Hprev))

/-- An actual complete deletion of the ORIGINAL component part, with a full
terminal isomorphism to the restriction selected by original cluster owners. -/
structure Definition514AllODeletionComponentRestrictionChainWitness where
  localTarget : MoleculeData
  localDeletion : AllODeletion (definition514ComponentPart M Hprev part).data localTarget
  targetIso : MoleculeDataIso localTarget
    (componentRestrictionData target deletion.target_wellFormed
      (definition514AllODeletionTargetComponentSet M deletion Hprev part))
  line_source : ∀ line : (definition514ComponentPart M Hprev part).data.incidence.Line,
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)).lineEquiv.symm
      (targetIso.incidenceIso.lineEquiv (localDeletion.lineEquiv line))).1 =
      deletion.lineEquiv (definition514ComponentLineEmbedding M Hprev part line)

/-- Construct the genuine complete-deletion square for each actual residual
or single-root component. Only the original ambient deletion is supplied;
the local chain and full terminal comparison are constructed. -/
def definition514AllODeletionComponentRestrictionChain :
    Definition514AllODeletionComponentRestrictionChainWitness M deletion Hprev part := by
  cases part with
  | none =>
      let base := deletion.componentRestrictionChain
        (definition514ActualComponentSet M Hprev none)
      let equality := definition514AllODeletion_selectedComponentSet_eq
        M deletion Hprev none
      refine {
        localTarget := base.localTarget
        localDeletion := base.localDeletion
        targetIso := retargetRestrictionIso deletion.target_wellFormed equality base.targetIso
        line_source := ?_
      }
      intro line
      rw [retargetRestrictionIso_line_source]
      exact (base.line_source line).trans
        (congrArg deletion.lineEquiv
          (definition514ActualComponentRestriction_line_source M Hprev none line))
  | some root =>
      let base := deletion.componentRestrictionChain
        (definition514ActualComponentSet M Hprev (some root))
      let equality := definition514AllODeletion_selectedComponentSet_eq
        M deletion Hprev (some root)
      refine {
        localTarget := base.localTarget
        localDeletion := base.localDeletion
        targetIso := retargetRestrictionIso deletion.target_wellFormed equality base.targetIso
        line_source := ?_
      }
      intro line
      rw [retargetRestrictionIso_line_source]
      exact (base.line_source line).trans
        (congrArg deletion.lineEquiv
          (definition514ActualComponentRestriction_line_source M Hprev (some root) line))

/-- Literal ambient line identity for the constructed actual component chain. -/
theorem definition514AllODeletionComponentRestrictionChain_line_source
    (line : (definition514ComponentPart M Hprev part).data.incidence.Line) :
    ((canonicalComponentRestrictionRealization deletion.target_wellFormed
        (definition514AllODeletionTargetComponentSet M deletion Hprev part)).lineEquiv.symm
      ((definition514AllODeletionComponentRestrictionChain M deletion Hprev part
        ).targetIso.incidenceIso.lineEquiv
          ((definition514AllODeletionComponentRestrictionChain M deletion Hprev part
            ).localDeletion.lineEquiv line))).1 =
      deletion.lineEquiv (definition514ComponentLineEmbedding M Hprev part line) :=
  (definition514AllODeletionComponentRestrictionChain M deletion Hprev part).line_source line

/-- The full constructed chain and terminal isomorphism realize EXACTLY the
previously proved actual line-carrier square, not merely an equinumerous map. -/
theorem definition514AllODeletionComponentRestrictionChain_line_eq
    (line : (definition514ComponentPart M Hprev part).data.incidence.Line) :
    (definition514AllODeletionComponentRestrictionChain M deletion Hprev part
      ).targetIso.incidenceIso.lineEquiv
        ((definition514AllODeletionComponentRestrictionChain M deletion Hprev part
          ).localDeletion.lineEquiv line) =
      definition514AllODeletionComponentLineEquiv M deletion Hprev part line := by
  apply (canonicalComponentRestrictionRealization deletion.target_wellFormed
    (definition514AllODeletionTargetComponentSet M deletion Hprev part)).lineEquiv.symm.injective
  apply Subtype.ext
  rw [definition514AllODeletionComponentRestrictionChain_line_source,
    definition514AllODeletionComponentLineEquiv_target_source]

end

end Boltzmann.HardSphere
