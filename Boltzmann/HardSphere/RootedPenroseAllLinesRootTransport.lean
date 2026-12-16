module

public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.HardSphere.SingleLayerRerootingRecovery

/-!
# Transport of the all-lines-root normalization

The all-lines-root condition is the exact additional normalization needed to
reverse a rerooting by the full physical label set.  This file proves that
the condition is stable under the structural transports used by the rooted
Penrose construction: physical labeled-molecule isomorphisms, certified
O-creation traces, and restrictions to complete molecule components.

Every result is conditional on an explicitly supplied all-lines-root source.
No base molecule, creation target, or restriction carrier is asserted to
satisfy that source condition.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- A physical-label-preserving molecule isomorphism preserves and reflects
the all-lines-root normalization. -/
theorem definition57AllLinesRoot_iff_of_physicalLabeledMoleculeIso
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Definition57AllLinesRoot target ↔ Definition57AllLinesRoot source := by
  unfold Definition57AllLinesRoot
  rw [iso.rootLabelSet_eq, iso.labelSet_eq]

namespace Definition510CreationTrace

variable {N ell : ℕ}
  {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- A certified Definition-5.10 creation trace preserves and reflects the
all-lines-root normalization of its base labeled molecule. -/
theorem target_allLinesRoot_iff_base
    (trace : Definition510CreationTrace base G schedule target) :
    Definition57AllLinesRoot target ↔
      Definition57AllLinesRoot (definition510BaseLabeledMolecule base) := by
  unfold Definition57AllLinesRoot
  rw [trace.chain.rootLabelSet_eq_start, trace.chain.labelSet_eq_start]

end Definition510CreationTrace

/-- Any exact restriction to complete components inherits the all-lines-root
condition.  Labels need not be mentioned in the realization: once every
retained finish is the transported root sentinel, injectivity of the target
labeling identifies its root-label set with its complete label set. -/
theorem definition57AllLinesRoot_of_componentRestrictionRealization
    (source target : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (realization : ComponentRestrictionRealization source.data target.data
      components)
    (hsource : Definition57AllLinesRoot source) :
    Definition57AllLinesRoot target := by
  apply (definition57AllLinesRoot_iff target).mpr
  intro targetLine
  let restrictedLine := realization.lineEquiv.symm targetLine
  have hsourceRoot :
      source.data.layers.IsRootLine restrictedLine.1 :=
    (definition57AllLinesRoot_iff source).mp hsource restrictedLine.1
  have hfinish := realization.finishLayer_map restrictedLine
  rw [realization.lineEquiv.apply_symm_apply] at hfinish
  unfold LayerData.IsRootLine
  exact hfinish.trans
    ((FinishLayer.cast_eq_rootSentinel_iff realization.bounds_eq
      (source.data.layers.finishLayer restrictedLine.1)).mpr hsourceRoot)

/-- The unconditional canonical complete-component restriction of an
all-lines-root labeled molecule is again all-lines-root. -/
theorem definition57CanonicalComponentRestriction_allLinesRoot
    (source : LabeledMolecule)
    (components : Finset source.data.incidence.MoleculeComponent)
    (hsource : Definition57AllLinesRoot source) :
    Definition57AllLinesRoot
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        source components) := by
  apply definition57AllLinesRoot_of_componentRestrictionRealization source
    (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
      source components)
    components
      (ComponentRestrictionConstruction.canonicalRestrictionRealization
        source.wellFormed components)
    hsource

end

end Boltzmann.HardSphere
