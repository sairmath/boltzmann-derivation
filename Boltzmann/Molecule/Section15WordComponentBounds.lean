module

public import Boltzmann.Molecule.PhysicalCollisionWordGraph
public import Boltzmann.Molecule.PhysicalCollisionWordLayers
public import Boltzmann.Molecule.ComponentRecollisionLineGraphRank

/-!
# Actual word-component particle and recollision counts

Source: the first bad collision in (5.96)--(5.97), and the source window
for Proposition 15.1. The component is constructed from the original
physical word, keeping its event and particle identities. Its particle
count and ORIGINAL integer recollision number equal the corresponding
word-component quantities. The proof restricts the actual graph
isomorphism to that same component; no equality of aggregate ranks is
used to infer equality of individual components.

The supplied event clocks only form the unchanged closed-layer molecule.
This does not assert a physical reduction at a selected collision time,
strict time-domain membership, or any exact-root (3.20) factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open ComponentRestrictionConstruction
open scoped NNReal
noncomputable section
open Classical

variable {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (eventTime : Fin word.length → ℝ≥0)
  (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)
  (chronological : StrictMono eventTime) (particle : Fin N)

local notation "source" => physicalCollisionWordMoleculeData word ell ellPositive tau eventTime bounded
local notation "wf" => physicalCollisionWordMoleculeData_wellFormed word ell ellPositive tau eventTime bounded chronological
local notation "line" => physicalCollisionWordLineEquivIdentity word particle
local notation "owner" => RawIncidence.moleculeComponentOfLine (physicalCollisionWordRawIncidence word)
  (MoleculeData.WellFormed.lineEndWellFormed wf) line
local notation "actual" => canonicalComponentRestrictionRealization wf (Singleton.singleton owner)

/-- The genuine complete component containing the SAME original particle. -/
def section15WordComponentData : MoleculeData :=
  componentRestrictionData source wf {owner}

theorem section15WordComponentData_wellFormed :
    (section15WordComponentData word ell ellPositive tau eventTime bounded chronological particle).WellFormed :=
  (actual).targetWellFormed

private theorem lineComponent_owner :
    (source).incidence.lineCollisionComponentOfMoleculeComponent
        (wf).atomsHaveTwoBottomPorts owner =
      ((source).incidence.lineCollisionGraph (wf).atomsHaveTwoBottomPorts).componentOf line := by
  exact ((source).incidence.componentOf_eq_lineCollisionComponent_iff
    (wf).linePathWellFormed (wf).atomsHaveTwoTopPorts (wf).atomsHaveTwoBottomPorts
    owner line).mpr rfl |>.symm

/-- Every particle of this actual molecule is exactly a vertex in the
original selected word component, including the atomless case. -/
theorem section15WordComponentData_particle_count :
    (section15WordComponentData word ell ellPositive tau eventTime bounded chronological particle).incidence.particleLineNumber =
      Fintype.card ((orderedPhysicalCollisionWordGraph word).ComponentVertex
        ((orderedPhysicalCollisionWordGraph word).componentOf particle)) := by
  have retained := Fintype.card_congr (actual).lineEquivComponentVertex
  rw [lineComponent_owner word ell ellPositive tau eventTime bounded chronological particle] at retained
  let iso := physicalCollisionWordRawIncidence_graphIso word
  have mapped := Fintype.card_congr (iso.componentSubgraphVertexEquiv
    (((physicalCollisionWordRawIncidence word).lineCollisionGraph
      (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word)).componentOf line))
  rw [iso.componentEquiv_componentOf, physicalCollisionWordRawIncidence_graphIso_vertex_naming] at mapped
  exact retained.trans mapped

/-- The selected actual molecule has the rank of the SAME word component,
not the rank of the entire collision history. -/
theorem section15WordComponentData_recollision :
    (section15WordComponentData word ell ellPositive tau eventTime bounded chronological particle).incidence.recollisionNumber
        (section15WordComponentData_wellFormed word ell ellPositive tau eventTime bounded chronological particle).bondOrientation
        Finset.univ =
      ((orderedPhysicalCollisionWordGraph word).componentSubgraph
        ((orderedPhysicalCollisionWordGraph word).componentOf particle)).circuitRank := by
  let target := section15WordComponentData word ell ellPositive tau eventTime bounded chronological particle
  have rank := (actual).atomBondMultigraph_circuitRank_eq_moleculeComponentRecollisionNumber
  have sourceRank := (wf).moleculeComponentRecollisionNumber_componentOfLine_eq_lineGraphRank line
  let iso := physicalCollisionWordRawIncidence_graphIso word
  have mapped := iso.componentSubgraph_circuitRank_eq
    (((physicalCollisionWordRawIncidence word).lineCollisionGraph
      (physicalCollisionWordRawIncidence_atomsHaveTwoBottomPorts word)).componentOf line)
  rw [iso.componentEquiv_componentOf, physicalCollisionWordRawIncidence_graphIso_vertex_naming] at mapped
  have whole : (target.incidence.atomBondMultigraph
      (actual).targetWellFormed.bondOrientation).circuitRank =
      target.incidence.recollisionNumber (actual).targetWellFormed.bondOrientation Finset.univ := by
    let h := (actual).targetWellFormed.bondOrientation
    let comparison : Boltzmann.Combinatorics.FiniteUndirectedMultigraphIso
        (target.incidence.atomBondMultigraph h)
        (target.incidence.inducedBondMultigraph h Finset.univ) :=
      { vertexEquiv :=
          { toFun := fun atom => ⟨atom, Finset.mem_univ atom⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        edgeEquiv :=
          { toFun := fun bond => ⟨bond, (target.incidence.mem_bondsWithin h Finset.univ bond).mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        endpoints_map := fun _ => rfl }
    exact comparison.circuitRank_eq.trans
      (target.incidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber h Finset.univ)
  exact whole.symm.trans (rank.trans (sourceRank.trans mapped))

end
end Boltzmann.Molecule
