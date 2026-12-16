module

public import Boltzmann.HardSphere.Section5PhysicalCreatedComponentCaps
public import Boltzmann.Molecule.CanonicalComponentRestrictionFlatteningPhysical
public import Boltzmann.Molecule.ComponentRestrictionNaturality
public import Boltzmann.Molecule.DisjointUnionPhysicalCanonicalRecovery

/-!
# Original component bounds under restriction and complementary gluing

Use the existing singleton line-graph isomorphism and canonical restriction
flattening. Both the particle-line count and the recollision number are
preserved on the same complete component, including atom-free components.
The final union theorem supplies the bounded C-base needed in (5.30).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
noncomputable section

/-- The original particle and recollision bounds on one complete component. -/
def physicalComponentBound (M : LabeledMolecule) (Lambda Gamma : ℕ)
    (component : M.data.incidence.MoleculeComponent) : Prop :=
  M.data.incidence.moleculeComponentParticleLineNumber M.wellFormed.lineEndWellFormed component ≤ Lambda ∧
    M.data.incidence.moleculeComponentRecollisionNumber M.wellFormed.bondOrientation component ≤ (Gamma : ℤ)

private def wholeGraphBound (M : LabeledMolecule) (Lambda Gamma : ℕ) : Prop :=
  Fintype.card M.data.incidence.Line ≤ Lambda ∧
    (M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts).circuitRank ≤ (Gamma : ℤ)

private theorem wholeGraphBound_iso {first second : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso first second) (Lambda Gamma : ℕ) :
    wholeGraphBound first Lambda Gamma ↔ wholeGraphBound second Lambda Gamma := by
  have size := Fintype.card_congr iso.dataIso.incidenceIso.lineEquiv
  have rank := (lineGraphIso first.wellFormed second.wellFormed iso.dataIso).circuitRank_eq
  unfold wholeGraphBound
  rw [size, rank]

/-- The singleton restriction has exactly the original component counts. -/
private theorem physicalComponentBound_iff_singleton
    (M : LabeledMolecule) (Lambda Gamma : ℕ) (component : M.data.incidence.MoleculeComponent) :
    physicalComponentBound M Lambda Gamma component ↔
      wholeGraphBound (canonicalComponentRestrictionLabeledMolecule M {component}) Lambda Gamma := by
  let restriction := canonicalComponentRestrictionRealization M.wellFormed {component}
  have size := Fintype.card_congr restriction.lineEquivComponentVertex
  have rank := restriction.lineCollisionGraph_circuitRank_eq_component
  unfold physicalComponentBound wholeGraphBound
  rw [M.wellFormed.moleculeComponentParticleLineNumber_eq_lineGraphComponentVertex_card,
    M.wellFormed.moleculeComponentRecollisionNumber_eq_lineCollisionComponent_circuitRank]
  exact and_congr (by rw [size]) (by rw [rank])

/-- A complete physical isomorphism preserves both original component bounds. -/
theorem physicalComponentBound_iso {first second : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso first second) (Lambda Gamma : ℕ)
    (component : first.data.incidence.MoleculeComponent) :
    physicalComponentBound first Lambda Gamma component ↔
      physicalComponentBound second Lambda Gamma (iso.exactComponentEquiv component) := by
  rw [physicalComponentBound_iff_singleton, physicalComponentBound_iff_singleton]
  exact wholeGraphBound_iso
    (iso.canonicalComponentRestrictionPhysicalIsoOfMapEq {component} {iso.exactComponentEquiv component}
      (Finset.map_singleton _ _)) Lambda Gamma

/-- Restricting any complete-component region preserves the exact bounds
of each surviving original component; no connectivity premise is needed. -/
theorem physicalComponentBound_restriction
    (M : LabeledMolecule) (selected : Finset M.data.incidence.MoleculeComponent)
    (Lambda Gamma : ℕ)
    (component : (canonicalComponentRestrictionLabeledMolecule M selected).data.incidence.MoleculeComponent) :
    physicalComponentBound (canonicalComponentRestrictionLabeledMolecule M selected) Lambda Gamma component ↔
      physicalComponentBound M Lambda Gamma
        ((canonicalComponentRestrictionRealization M.wellFormed selected).moleculeComponentEquivSelectedSource component).1 := by
  rw [physicalComponentBound_iff_singleton, physicalComponentBound_iff_singleton]
  have comparison := wholeGraphBound_iso
    (canonicalComponentRestrictionFlatteningPhysicalIso M selected {component}) Lambda Gamma
  have singleton : canonicalComponentRestrictionFlatteningComponents M.wellFormed selected {component} =
      {((canonicalComponentRestrictionRealization M.wellFormed selected).moleculeComponentEquivSelectedSource component).1} := by
    rw [canonicalComponentRestrictionFlatteningComponents, Finset.map_singleton]
    rfl
  rw [singleton] at comparison
  exact comparison

/-- Every surviving component inherits its original particle and recollision caps. -/
theorem physicalComponentBounds_restriction
    (M : LabeledMolecule) (selected : Finset M.data.incidence.MoleculeComponent)
    (Lambda Gamma : ℕ) (bounds : ∀ component, physicalComponentBound M Lambda Gamma component) :
    ∀ component, physicalComponentBound (canonicalComponentRestrictionLabeledMolecule M selected)
      Lambda Gamma component := by
  intro component
  exact (physicalComponentBound_restriction M selected Lambda Gamma component).mpr (bounds _)

private theorem physicalComponentBounds_of_restriction
    (M : LabeledMolecule) (selected : Finset M.data.incidence.MoleculeComponent)
    (Lambda Gamma : ℕ)
    (bounds : ∀ component, physicalComponentBound (canonicalComponentRestrictionLabeledMolecule M selected)
      Lambda Gamma component) :
    ∀ component ∈ selected, physicalComponentBound M Lambda Gamma component := by
  intro component member
  let localComponent :=
    (canonicalComponentRestrictionRealization M.wellFormed selected).moleculeComponentEquivSelectedSource.symm
      ⟨component, member⟩
  have bound := (physicalComponentBound_restriction M selected Lambda Gamma localComponent).mp (bounds _)
  simpa only [localComponent, Equiv.apply_symm_apply] using bound

/-- Adjoining an independent bounded C complement preserves every original
component bound. This includes empty summands and isolated particle lines. -/
theorem physicalComponentBounds_disjointUnion
    (left right : LabeledMolecule)
    (sameBounds : left.data.layers.bounds = right.data.layers.bounds)
    (disjoint : Disjoint left.labels.labelSet right.labels.labelSet)
    (Lambda Gamma : ℕ)
    (leftBounds : ∀ component, physicalComponentBound left Lambda Gamma component)
    (rightBounds : ∀ component, physicalComponentBound right Lambda Gamma component) :
    ∀ component, physicalComponentBound
      (LabeledMolecule.disjointUnion left right sameBounds disjoint) Lambda Gamma component := by
  let glued := LabeledMolecule.disjointUnion left right sameBounds disjoint
  let leftComponents := MoleculeData.disjointUnionDataLeftComponents left.data right.data sameBounds
  let rightComponents := MoleculeData.disjointUnionDataRightComponents left.data right.data sameBounds
  let leftIso := LabeledMolecule.disjointUnionLeftCanonicalRestrictionPhysicalIso left right sameBounds disjoint
  let rightIso := LabeledMolecule.disjointUnionRightCanonicalRestrictionPhysicalIso left right sameBounds disjoint
  have leftLocal : ∀ component, physicalComponentBound
      (canonicalComponentRestrictionLabeledMolecule glued leftComponents) Lambda Gamma component := by
    intro component
    obtain ⟨original, rfl⟩ := leftIso.exactComponentEquiv.surjective component
    exact (physicalComponentBound_iso leftIso Lambda Gamma original).mp (leftBounds original)
  have rightLocal : ∀ component, physicalComponentBound
      (canonicalComponentRestrictionLabeledMolecule glued rightComponents) Lambda Gamma component := by
    intro component
    obtain ⟨original, rfl⟩ := rightIso.exactComponentEquiv.surjective component
    exact (physicalComponentBound_iso rightIso Lambda Gamma original).mp (rightBounds original)
  intro component
  rcases RawIncidence.disjointUnion_component_mem_left_or_right left.data.incidence right.data.incidence component with
    kept | dropped
  · exact physicalComponentBounds_of_restriction glued leftComponents Lambda Gamma leftLocal component kept
  · exact physicalComponentBounds_of_restriction glued rightComponents Lambda Gamma rightLocal component dropped

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
