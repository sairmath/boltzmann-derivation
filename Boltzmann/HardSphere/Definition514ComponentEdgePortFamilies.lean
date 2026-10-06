module

public import Boltzmann.HardSphere.Definition514AssociatedAtomCarrierGluing

/-!
# Exact source edge and port families in the canonical component partition

For the decomposition preceding (5.58) and used in (5.61), printed
pp. 52--53, the residual and single component slots partition every
complete edge-incidence component. The actual canonical restriction
decoders therefore identify the dependent edge and port families with
the entire original carriers. Empty particle-line edges remain included.

The proof uses the unique actual component owner, not cardinalities.
Primitive edge forms and port sides are read from the genuine restriction
realizations. Initial links are deliberately separate: their two endpoints
may require a further same-slot law. No full ambient reassembly, initial-link
coverage, outer injectivity or Penrose factorization is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open ComponentRestrictionConstruction

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

private def actualOwnerFiberFamilyEquiv {Carrier : Type}
    (owner : Carrier → M.1.data.incidence.MoleculeComponent) :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      {value : Carrier // owner value ∈ definition514ActualComponentSet M Hprev part}) ≃
      Carrier :=
  Equiv.ofBijective (fun entry => entry.2.1) ⟨by
    rintro ⟨first, firstValue⟩ ⟨second, secondValue⟩ equal
    change firstValue.1 = secondValue.1 at equal
    have partEq : first = second :=
      definition514ActualComponentSet_owner_unique M Hprev firstValue.2 (by
        rw [equal]
        exact secondValue.2)
    subst second
    have valueEq : firstValue = secondValue := Subtype.ext equal
    cases valueEq
    rfl,
    by
      intro value
      obtain ⟨part, member⟩ :=
        definition514ActualComponentSet_owner_exists M Hprev (owner value)
      exact ⟨⟨part, ⟨value, member⟩⟩, rfl⟩⟩

private def componentEdgeEquivOwnerFiber
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.Edge ≃
      {edge : M.1.data.incidence.Edge //
        M.1.data.incidence.moleculeComponentOfEdge edge ∈
          definition514ActualComponentSet M Hprev part} :=
  (definition514ActualComponentRestriction M Hprev part).edgeEquiv.symm.trans
    { toFun := fun edge => ⟨edge.1,
        (M.1.data.mem_edgesInMoleculeComponents_iff _ edge.1).mp edge.2⟩
      invFun := fun edge => ⟨edge.1,
        (M.1.data.mem_edgesInMoleculeComponents_iff _ edge.1).mpr edge.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

private def componentPortEquivOwnerFiber
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ComponentPart M Hprev part).data.incidence.Port ≃
      {port : M.1.data.incidence.Port //
        M.1.data.incidence.moleculeComponentOfEdge
          (M.1.data.incidence.portEdge port) ∈
            definition514ActualComponentSet M Hprev part} :=
  (definition514ActualComponentRestriction M Hprev part).portEquiv.symm.trans
    { toFun := fun port => ⟨port.1,
        (M.1.data.mem_portsInMoleculeComponents_iff _ port.1).mp port.2⟩
      invFun := fun port => ⟨port.1,
        (M.1.data.mem_portsInMoleculeComponents_iff _ port.1).mpr port.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

/-- The actual component edge family recovers every original edge exactly,
including edges of atom-free particle lines. -/
def definition514ComponentEdgeFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Edge) ≃
      M.1.data.incidence.Edge :=
  (Equiv.sigmaCongrRight (componentEdgeEquivOwnerFiber M Hprev)).trans
    (actualOwnerFiberFamilyEquiv M Hprev M.1.data.incidence.moleculeComponentOfEdge)

/-- Edge-family recovery is literally the original-edge canonical decoder. -/
@[simp]
theorem definition514ComponentEdgeFamilyEquiv_apply
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Edge) :
    definition514ComponentEdgeFamilyEquiv M Hprev entry =
      ((definition514ActualComponentRestriction M Hprev entry.1).edgeEquiv.symm
        entry.2).1 :=
  rfl

/-- Every original port is recovered by its actual unique component slot. -/
def definition514ComponentPortFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Port) ≃
      M.1.data.incidence.Port :=
  (Equiv.sigmaCongrRight (componentPortEquivOwnerFiber M Hprev)).trans
    (actualOwnerFiberFamilyEquiv M Hprev
      (fun port => M.1.data.incidence.moleculeComponentOfEdge
        (M.1.data.incidence.portEdge port)))

/-- Port-family recovery is literally the original-port canonical decoder. -/
@[simp]
theorem definition514ComponentPortFamilyEquiv_apply
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Port) :
    definition514ComponentPortFamilyEquiv M Hprev entry =
      ((definition514ActualComponentRestriction M Hprev entry.1).portEquiv.symm
        entry.2).1 :=
  rfl

/-- The reconstructed original edge has exactly the local primitive form. -/
theorem definition514ComponentEdgeFamilyEquiv_edgeForm
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Edge) :
    M.1.data.incidence.edgeForm (definition514ComponentEdgeFamilyEquiv M Hprev entry) =
      (definition514ComponentPart M Hprev entry.1).data.incidence.edgeForm entry.2 := by
  rcases entry with ⟨part, edge⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  have original := restriction.edgeForm_map (restriction.edgeEquiv.symm edge)
  rw [restriction.edgeEquiv.apply_symm_apply] at original
  exact original.symm

/-- The reconstructed original port retains its literal top/bottom side. -/
theorem definition514ComponentPortFamilyEquiv_portSide
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Port) :
    M.1.data.incidence.portSide (definition514ComponentPortFamilyEquiv M Hprev entry) =
      (definition514ComponentPart M Hprev entry.1).data.incidence.portSide entry.2 := by
  rcases entry with ⟨part, port⟩
  let restriction := definition514ActualComponentRestriction M Hprev part
  have original := restriction.portSide_map (restriction.portEquiv.symm port)
  rw [restriction.portEquiv.apply_symm_apply] at original
  exact original.symm

end

end Boltzmann.HardSphere
