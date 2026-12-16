module

public import Boltzmann.Molecule.Section14RootAtom

/-!
# Proposition 14.2: the twist with the intrinsic original root

Use the original unique root line to produce n_rt and the common shape
class to select the highest outsider. The resulting C/O change depends on
no additional pointing and respects the original labeled isomorphisms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace LabeledMolecule

/-- The identity carrier maps identify the twice-twisted molecule with its
original representative in the existing Definition 3.3 equivalence. -/
def section14TwistAt_twiceIso (M : LabeledMolecule) (current : M.data.incidence.Atom) :
    LabeledMoleculeIso ((M.section14TwistAt current).section14TwistAt current) M where
  dataIso :=
    { incidenceIso :=
        { atomEquiv := Equiv.refl _
          edgeEquiv := Equiv.refl _
          portEquiv := Equiv.refl _
          lineEquiv := Equiv.refl _
          linkEquiv := Equiv.refl _
          atomKind_map atom := by
            change M.data.incidence.atomKind atom =
              ((M.data.incidence.section14TwistAt current).section14TwistAt current).atomKind atom
            dsimp only [RawIncidence.section14TwistAt]
            split_ifs <;> cases M.data.incidence.atomKind atom <;> rfl
          edgeForm_map := fun _ => rfl
          portEdge_map := fun _ => rfl
          portAtom_map := fun _ => rfl
          portSide_map := fun _ => rfl
          lineOfEdge_map := fun _ => rfl }
      bounds_eq := rfl
      atomLayer_map := fun _ => rfl
      startLayer_map := fun _ => rfl
      finishLayer_map := fun _ => rfl
      linkEnds_map link := by
        change M.data.links.linkEnds link = Sym2.map id (M.data.links.linkEnds link)
        simp only [Sym2.map_id]
        rfl }
  rootLabel_map := fun _ _ => rfl

/-- The actual twist uses the root atom intrinsic to the unique root line. -/
def section14IntrinsicTwist (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (outside : (M.data.incidence.atomFinset \
      M.data.incidence.descendantsOf (M.section14RootAtom uniqueRoot connected hasAtom)).Nonempty) :
    LabeledMolecule :=
  M.section14TwistAt
    (M.section14CanonicalHighestOutside (M.section14RootAtom uniqueRoot connected hasAtom) outside)

/-- The intrinsic choice is unchanged on the second application, restoring
the original unpointed molecule class by the identity carrier maps. -/
theorem section14IntrinsicTwist_involution (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (outside : (M.data.incidence.atomFinset \
      M.data.incidence.descendantsOf (M.section14RootAtom uniqueRoot connected hasAtom)).Nonempty) :
    LabeledMoleculeEquivalent
      ((M.section14IntrinsicTwist uniqueRoot connected hasAtom outside).section14IntrinsicTwist
        uniqueRoot connected hasAtom outside) M := by
  change Nonempty (LabeledMoleculeIso
    ((M.section14TwistAt
      (M.section14CanonicalHighestOutside (M.section14RootAtom uniqueRoot connected hasAtom) outside)
    ).section14TwistAt
      (M.section14CanonicalHighestOutside (M.section14RootAtom uniqueRoot connected hasAtom) outside)) M)
  exact ⟨M.section14TwistAt_twiceIso _⟩

end LabeledMolecule

namespace LabeledMoleculeIso

/-- Corresponding intrinsic twists are isomorphic by the same five original
carrier maps. No invariant selector or identified root atom is assumed. -/
def section14IntrinsicTwist {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target)
    (sourceRoot : MoleculeData.HasUniqueRootLabeledOne source)
    (targetRoot : MoleculeData.HasUniqueRootLabeledOne target)
    (sourceConnected : ∀ line : source.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine source (source.section14RootLine sourceRoot) =
        HardSphere.definition57ExactComponentOfLine source line)
    (targetConnected : ∀ line : target.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine target (target.section14RootLine targetRoot) =
        HardSphere.definition57ExactComponentOfLine target line)
    (sourceHasAtom : Nonempty source.data.incidence.Atom)
    (targetHasAtom : Nonempty target.data.incidence.Atom)
    (sourceOutside : (source.data.incidence.atomFinset \ source.data.incidence.descendantsOf
      (source.section14RootAtom sourceRoot sourceConnected sourceHasAtom)).Nonempty)
    (targetOutside : (target.data.incidence.atomFinset \ target.data.incidence.descendantsOf
      (target.section14RootAtom targetRoot targetConnected targetHasAtom)).Nonempty) :
    LabeledMoleculeIso (source.section14IntrinsicTwist sourceRoot sourceConnected sourceHasAtom sourceOutside)
      (target.section14IntrinsicTwist targetRoot targetConnected targetHasAtom targetOutside) := by
  have rootMap := iso.section14RootAtom_map sourceRoot targetRoot
    sourceConnected targetConnected sourceHasAtom targetHasAtom
  have targetOutside' : (target.data.incidence.atomFinset \ target.data.incidence.descendantsOf
      (iso.dataIso.incidenceIso.atomEquiv
        (source.section14RootAtom sourceRoot sourceConnected sourceHasAtom))).Nonempty := by
    rw [rootMap]
    exact targetOutside
  have selectedMap := iso.section14CanonicalHighestOutside_map
    (source.section14RootLine sourceRoot) (source.section14RootLine_isRoot sourceRoot)
    sourceConnected (source.section14RootAtom sourceRoot sourceConnected sourceHasAtom)
    sourceOutside targetOutside'
  have selectedMap' : iso.dataIso.incidenceIso.atomEquiv
      (source.section14CanonicalHighestOutside
        (source.section14RootAtom sourceRoot sourceConnected sourceHasAtom) sourceOutside) =
      target.section14CanonicalHighestOutside
        (target.section14RootAtom targetRoot targetConnected targetHasAtom) targetOutside := by
    simpa only [rootMap] using selectedMap
  have twisted := iso.section14TwistAt (source.section14CanonicalHighestOutside
    (source.section14RootAtom sourceRoot sourceConnected sourceHasAtom) sourceOutside)
  rw [selectedMap'] at twisted
  exact twisted

end LabeledMoleculeIso

end

end Boltzmann.Molecule
