module

public import Boltzmann.HardSphere.RootedPenroseComponentExtraction

/-!
# Initial-link preservation in exact Penrose creation traces

Definition 3.10 O-surgery changes the atom and edge carriers but carries the
initial-link carrier by an explicit equivalence.  Consequently one certified
O-deletion, its reverse O-creation, and every finite labeled creation chain
preserve the number of initial links exactly.

This observation isolates the no-cross-initial-link condition used by the
retained/discarded split in Proposition 5.10.  If the creation base has no
initial links, then neither does the target, so the required partition of
initial links is automatic for any two component families.  Restricting a
no-link molecule to complete components also produces a no-link target.

The statements below are preservation and implication theorems only.  They
do not assert that an O-surgery, a creation trace, or a component-restriction
realization exists.  In particular, on the initial layer `ell = 1`, absence
of initial links remains an explicit hypothesis; well-formedness supplies it
automatically only away from that layer.
-/

@[expose] public section

namespace Boltzmann.Molecule

noncomputable section

namespace ODeletion

/-- Definition 3.10 O-deletion preserves the initial-link count exactly.
The proof uses the link-carrier equivalence stored in the certified surgery,
so it makes no assumption about how the other carriers are presented. -/
theorem linkCount_eq {source target : MoleculeData}
    (deletion : ODeletion source target) :
    source.incidence.linkCount = target.incidence.linkCount := by
  calc
    source.incidence.linkCount =
        Fintype.card source.incidence.Link := by
      symm
      exact Identity.card
    _ = Fintype.card target.incidence.Link :=
      Fintype.card_congr deletion.linkEquiv
    _ = target.incidence.linkCount := Identity.card

end ODeletion

namespace OCreation

/-- Definition 3.10 O-creation preserves the initial-link count exactly.
An O-creation is the reverse certified O-deletion, so the deletion equality
is used in the reverse direction. -/
theorem linkCount_eq {source target : MoleculeData}
    (creation : OCreation source target) :
    source.incidence.linkCount = target.incidence.linkCount :=
  (ODeletion.linkCount_eq creation).symm

end OCreation

namespace MoleculeData

/-- If a molecule has no initial links, every proposed pair of component
families satisfies the initial-link partition equation used by the
retained/discarded realization boundary.  No component cover or disjointness
hypothesis is needed because the entire link carrier is empty. -/
theorem initialLinkPartition_of_linkCount_eq_zero
    (target : MoleculeData)
    (retained discarded : Finset target.incidence.MoleculeComponent)
    (targetNoInitialLinks : target.incidence.linkCount = 0) :
    target.initialLinksInternalToMoleculeComponents retained ∪
          target.initialLinksInternalToMoleculeComponents discarded =
        target.incidence.linkFinset := by
  have hlinks : target.incidence.linkFinset = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa using targetNoInitialLinks
  simp [MoleculeData.initialLinksInternalToMoleculeComponents, hlinks]

end MoleculeData

namespace ComponentRestrictionRealization

/-- A realized restriction to complete components cannot create initial
links: a no-link source has a no-link standalone target. -/
theorem target_linkCount_eq_zero_of_source
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction :
      ComponentRestrictionRealization source target components)
    (sourceNoInitialLinks : source.incidence.linkCount = 0) :
    target.incidence.linkCount = 0 := by
  rw [restriction.linkCount_eq_card]
  have hlinks : source.incidence.linkFinset = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa using sourceNoInitialLinks
  simp [MoleculeData.initialLinksInternalToMoleculeComponents, hlinks]

end ComponentRestrictionRealization

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace LabeledOCreationChain

/-- A finite chain of certified label-preserving O-creations preserves the
initial-link count from its labeled start molecule to its target. -/
theorem linkCount_eq_start {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target) :
    target.data.incidence.linkCount = start.data.incidence.linkCount := by
  induction chain with
  | nil => rfl
  | snoc prior created ih =>
      exact created.creation.linkCount_eq.symm.trans ih

/-- A finite creation chain starting from a no-link molecule has a no-link
target. -/
theorem target_linkCount_eq_zero
    {start target : LabeledMolecule}
    (chain : LabeledOCreationChain start target)
    (startNoInitialLinks : start.data.incidence.linkCount = 0) :
    target.data.incidence.linkCount = 0 :=
  chain.linkCount_eq_start.trans startNoInitialLinks

end LabeledOCreationChain

/-- A well-formed one-layer C-molecule away from the initial layer has no
initial links.  This is the layer-specialized form of Definition 3.1's rule
that initial links may occur only when the lowest layer is `1`. -/
theorem definition53OneLayerCMolecule_linkCount_eq_zero_of_layer_ne_one
    {N ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell)
    (ell_ne_one : ell ≠ 1) :
    M.data.incidence.linkCount = 0 := by
  apply M.wellFormed.initialLinkWellFormed.linkCount_eq_zero_of_ellLo_ne_one
  simpa [M.lowestLayer_eq] using ell_ne_one

namespace Definition510CreationTrace

variable {N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- A Proposition-5.10 creation trace preserves the exact initial-link count
of its fixed one-layer C-molecule base. -/
theorem target_linkCount_eq_base
    (trace : Definition510CreationTrace base G schedule target) :
    target.data.incidence.linkCount = base.1.data.incidence.linkCount :=
  trace.chain.linkCount_eq_start

/-- A Proposition-5.10 creation trace with a no-link base has a no-link
target.  The absence of base links is an explicit premise. -/
theorem target_linkCount_eq_zero
    (trace : Definition510CreationTrace base G schedule target)
    (baseNoInitialLinks : base.1.data.incidence.linkCount = 0) :
    target.data.incidence.linkCount = 0 :=
  trace.target_linkCount_eq_base.trans baseNoInitialLinks

/-- Away from the initial layer, the creation target has no initial links by
well-formedness of the one-layer base and exact preservation along the trace.
-/
theorem target_linkCount_eq_zero_of_layer_ne_one
    (trace : Definition510CreationTrace base G schedule target)
    (ell_ne_one : ell ≠ 1) :
    target.data.incidence.linkCount = 0 :=
  trace.target_linkCount_eq_zero
    (definition53OneLayerCMolecule_linkCount_eq_zero_of_layer_ne_one
      base.1 ell_ne_one)

/-- Under the explicit no-link base hypothesis, the precise
retained/discarded initial-link partition required in Proposition 5.10 is
automatic for the component families selected by the trace. -/
theorem targetRetainedDiscarded_initialLinkPartition
    {s : ℕ} (trace : Definition510CreationTrace base G schedule target)
    (s_le_N : s ≤ N)
    (baseNoInitialLinks : base.1.data.incidence.linkCount = 0) :
    target.data.initialLinksInternalToMoleculeComponents
          (trace.targetRetainedComponents s_le_N) ∪
        target.data.initialLinksInternalToMoleculeComponents
          (trace.targetDiscardedComponents s_le_N) =
      target.data.incidence.linkFinset :=
  target.data.initialLinkPartition_of_linkCount_eq_zero
    (trace.targetRetainedComponents s_le_N)
    (trace.targetDiscardedComponents s_le_N)
    (trace.target_linkCount_eq_zero baseNoInitialLinks)

end Definition510CreationTrace

end

end Boltzmann.HardSphere
