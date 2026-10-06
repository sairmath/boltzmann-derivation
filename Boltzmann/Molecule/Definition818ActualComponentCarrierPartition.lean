module

public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Boltzmann.Molecule.DisjointUnionComponents
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Actual singleton-component carrier partition

Locked arXiv:2408.07818v3, Definition 8.16 and (8.7), printed page 74.
The actual canonical singleton complete-component restrictions partition
the original atom and edge carriers through their literal finite-name
decoders. Restriction to integrated star edges retains every empty edge
and excludes exactly the original fixed ends. Atom-free components remain
in the index; no connectivity or nonemptiness assumption is imposed.

These are finite-carrier equivalences, not a linked disjoint-union,
profile-kernel factorization, or native singular composition assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentCarrierPartition

open Classical ComponentRestrictionConstruction

noncomputable section

private theorem atom_mem_singleton_iff
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent) (atom : data.incidence.Atom) :
    atom ∈ data.atomsInMoleculeComponents {component} ↔
      data.incidence.moleculeComponentOfAtom wellFormed.atomsHaveTwoBottomPorts atom =
        component := by
  rw [data.mem_atomsInMoleculeComponents_iff]
  constructor
  · rintro ⟨edge, side, retained, incident⟩
    have owner : data.incidence.moleculeComponentOfEdge edge = component := by
      simpa only [MoleculeData.EdgeInMoleculeComponents, Finset.mem_singleton] using retained
    exact (data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      wellFormed.atomsHaveTwoBottomPorts atom side edge incident).symm.trans owner
  · intro owner
    let pair := data.incidence.bottomPortPair wellFormed.atomsHaveTwoBottomPorts atom
    refine ⟨data.incidence.portEdge pair.first, .bottom, ?_,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
    simpa only [MoleculeData.EdgeInMoleculeComponents, Finset.mem_singleton,
      RawIncidence.moleculeComponentOfAtom, pair] using owner

/-- All actual singleton component atoms recover the original atom carrier,
with membership determined by actual incidence rather than cardinality. -/
def atomSigmaEquiv (data : MoleculeData) (wellFormed : data.WellFormed) :
    (Σ component : data.incidence.MoleculeComponent,
      (componentRestrictionData data wellFormed {component}).incidence.Atom) ≃
      data.incidence.Atom :=
  (Equiv.sigmaCongrRight fun component =>
    (canonicalComponentRestrictionRealization wellFormed {component}).atomEquiv.symm.trans
      (Equiv.subtypeEquivRight fun atom =>
        atom_mem_singleton_iff data wellFormed component atom)).trans
    (Equiv.sigmaFiberEquiv
      (data.incidence.moleculeComponentOfAtom wellFormed.atomsHaveTwoBottomPorts))

/-- The atom partition uses the SAME canonical restriction's inverse name. -/
theorem atomSigmaEquiv_apply (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (atom : (componentRestrictionData data wellFormed {component}).incidence.Atom) :
    atomSigmaEquiv data wellFormed ⟨component, atom⟩ =
      ((canonicalComponentRestrictionRealization wellFormed {component}).atomEquiv.symm
        atom).val := rfl

/-- Original C/O kinds are read through the literal atom decoder. -/
theorem atomSigmaEquiv_kind (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (atom : (componentRestrictionData data wellFormed {component}).incidence.Atom) :
    data.incidence.atomKind (atomSigmaEquiv data wellFormed ⟨component, atom⟩) =
      (componentRestrictionData data wellFormed {component}).incidence.atomKind atom := by
  rw [atomSigmaEquiv_apply]
  have kind := (canonicalComponentRestrictionRealization wellFormed {component}).atomKind_map
    ((canonicalComponentRestrictionRealization wellFormed {component}).atomEquiv.symm atom)
  simpa only [Equiv.apply_symm_apply] using kind.symm

/-- All actual singleton component edges recover every original edge once,
including isolated empty edges in components with no atoms. -/
def edgeSigmaEquiv (data : MoleculeData) (wellFormed : data.WellFormed) :
    (Σ component : data.incidence.MoleculeComponent,
      (componentRestrictionData data wellFormed {component}).incidence.Edge) ≃
      data.incidence.Edge :=
  (Equiv.sigmaCongrRight fun component =>
    (canonicalComponentRestrictionRealization wellFormed {component}).edgeEquiv.symm.trans
      (Equiv.subtypeEquivRight fun edge => by
        show edge ∈ data.edgesInMoleculeComponents {component} ↔
          data.incidence.moleculeComponentOfEdge edge = component
        simp only [data.mem_edgesInMoleculeComponents_iff,
          MoleculeData.EdgeInMoleculeComponents, Finset.mem_singleton])).trans
    (Equiv.sigmaFiberEquiv data.incidence.moleculeComponentOfEdge)

/-- Edge recovery is the literal original edge, not a chosen component representative. -/
theorem edgeSigmaEquiv_apply (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (edge : (componentRestrictionData data wellFormed {component}).incidence.Edge) :
    edgeSigmaEquiv data wellFormed ⟨component, edge⟩ =
      ((canonicalComponentRestrictionRealization wellFormed {component}).edgeEquiv.symm
        edge).val := rfl

/-- Bonds, fixed/free nonempty ends, and empty ends retain their exact stored form. -/
theorem edgeSigmaEquiv_form (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (edge : (componentRestrictionData data wellFormed {component}).incidence.Edge) :
    data.incidence.edgeForm (edgeSigmaEquiv data wellFormed ⟨component, edge⟩) =
      (componentRestrictionData data wellFormed {component}).incidence.edgeForm edge := by
  rw [edgeSigmaEquiv_apply]
  have form := (canonicalComponentRestrictionRealization wellFormed {component}).edgeForm_map
    ((canonicalComponentRestrictionRealization wellFormed {component}).edgeEquiv.symm edge)
  simpa only [Equiv.apply_symm_apply] using form.symm

private def sigmaSubtypeEquiv {ι : Type*} (β : ι → Type*)
    (predicate : ∀ index, β index → Prop) :
    (Σ index, {value : β index // predicate index value}) ≃
      {point : Σ index, β index // predicate point.1 point.2} where
  toFun point := ⟨⟨point.1, point.2.val⟩, point.2.property⟩
  invFun point := ⟨point.val.1, ⟨point.val.2, point.property⟩⟩
  left_inv point := by rcases point with ⟨index, value, property⟩; rfl
  right_inv point := by rcases point with ⟨⟨index, value⟩, property⟩; rfl

/-- The literal integrated-edge partition, including every isolated empty
edge and excluding every fixed end without a fixed-orientation premise. -/
def starSigmaEquiv (data : MoleculeData) (wellFormed : data.WellFormed) :
    (Σ component : data.incidence.MoleculeComponent,
      Definition73StarEdge
        (componentRestrictionData data wellFormed {component}).incidence) ≃
      Definition73StarEdge data.incidence :=
  (sigmaSubtypeEquiv
    (fun component : data.incidence.MoleculeComponent =>
      (componentRestrictionData data wellFormed {component}).incidence.Edge)
    (fun component edge =>
      edge ∈ (componentRestrictionData data wellFormed {component}).incidence.starEdges)).trans
    ((edgeSigmaEquiv data wellFormed).subtypeEquiv (by
      intro point
      rcases point with ⟨component, edge⟩
      rw [RawIncidence.mem_starEdges, RawIncidence.mem_starEdges,
        edgeSigmaEquiv_form]))

/-- The integrated-edge reader retains the very same original raw edge. -/
theorem starSigmaEquiv_apply (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent)
    (edge : Definition73StarEdge
      (componentRestrictionData data wellFormed {component}).incidence) :
    (starSigmaEquiv data wellFormed ⟨component, edge⟩).val =
      ((canonicalComponentRestrictionRealization wellFormed {component}).edgeEquiv.symm
        edge.val).val := rfl

end

end Boltzmann.Molecule.ActualComponentCarrierPartition
