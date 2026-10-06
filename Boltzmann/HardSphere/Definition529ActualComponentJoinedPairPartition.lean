module

public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairFiber
public import Boltzmann.HardSphere.Definition529ActualComponentClusterProduct

/-!
# Actual component partition of the original joined-pair carrier

Every endpoint of an O-atom's full unordered cluster-edge pair belongs to
the atom's actual complete component. Hence both endpoints of an original
joined pair belong to exactly one residual or single-root component slot.
This is proved from the actual bottom-port incidences, without assumptions
on initial links or an artificial choice of joining-atom multiplicity.

The existing literal selected-fiber equivalence therefore assembles into
an equivalence from the dependent sum of ACTUAL local joined-pair indices
onto the ORIGINAL retained joined-pair indices. Its forward map is exactly
the existing component-restriction embedding. The final theorem reindexes
an arbitrary real factor; no physical interaction, certified order factor,
local forest, or operator-factorization assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

/-- Each endpoint of the COMPLETE O-atom cluster-edge pair has the same
actual complete-component owner as the joining atom. This includes loops. -/
theorem definition57ExactOAtomClusterEdgePair_endpoint_component
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M)
    (endpoint : Definition57ExactClusterEdge M)
    (hendpoint : endpoint ∈ definition57ExactOAtomClusterEdgePair M atom) :
    M.molecule.data.incidence.deletedClusterToMoleculeComponent endpoint.1 =
      M.molecule.data.incidence.moleculeComponentOfAtom
        M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1 := by
  let ports := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  rw [definition57ExactOAtomClusterEdgePair_eq_pair M atom ports] at hendpoint
  rcases Sym2.mem_iff.mp hendpoint with rfl | rfl
  · change M.molecule.data.incidence.moleculeComponentOfEdge
      (M.molecule.data.incidence.portEdge ports.first) = _
    exact M.molecule.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1 .bottom _
      (RawIncidence.edgeAtAtomOnBottom_portEdge ports.first_mem)
  · change M.molecule.data.incidence.moleculeComponentOfEdge
      (M.molecule.data.incidence.portEdge ports.second) = _
    exact M.molecule.data.incidence.moleculeComponentOfEdge_eq_componentOfAtom_of_incidence
      M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1 .bottom _
      (RawIncidence.edgeAtAtomOnBottom_portEdge ports.second_mem)

/-- Both endpoints of an original joined pair lie in the same COMPLETE
component, although their deleted-cluster owners are distinct. The proof
uses an actual joining O-atom only as a witness, not as an index. -/
theorem definition57ExactJoinedClusterEdgePair_endpoint_components_eq
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (pair : Definition57ExactJoinedClusterEdgePair M)
    (first second : Definition57ExactClusterEdge M)
    (hfirst : first ∈ pair.1) (hsecond : second ∈ pair.1) :
    M.molecule.data.incidence.deletedClusterToMoleculeComponent first.1 =
      M.molecule.data.incidence.deletedClusterToMoleculeComponent second.1 := by
  obtain ⟨atom, hatom⟩ := pair.2.2
  change definition57ExactOAtomClusterEdgePair M atom = pair.1 at hatom
  have hfirstAtom : first ∈ definition57ExactOAtomClusterEdgePair M atom := by
    rw [hatom]
    exact hfirst
  have hsecondAtom : second ∈ definition57ExactOAtomClusterEdgePair M atom := by
    rw [hatom]
    exact hsecond
  exact (definition57ExactOAtomClusterEdgePair_endpoint_component M atom first
    hfirstAtom).trans
      (definition57ExactOAtomClusterEdgePair_endpoint_component M atom second
        hsecondAtom).symm

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)

/-- Every ORIGINAL joined pair belongs to exactly one literal selected
component fiber, including the residual slot when it contains its owner. -/
theorem retainedActualComponentJoinedPair_part_existsUnique
    (pair : Definition57ExactJoinedClusterEdgePair realization.retained) :
    ∃! part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      Definition57ExactJoinedClusterEdgePairInComponents realization.retained
        (definition514ActualComponentSet realization.retainedExactFAtRoot Hprev part) pair := by
  let endpoint := pair.1.out.1
  have hendpoint : endpoint ∈ pair.1 := Sym2.out_fst_mem pair.1
  obtain ⟨part, hpart⟩ :=
    definition514ActualComponentSet_owner_exists realization.retainedExactFAtRoot Hprev
      (realization.retained.molecule.data.incidence.deletedClusterToMoleculeComponent endpoint.1)
  refine ⟨part, ?_, ?_⟩
  · intro other hother
    rw [definition57ExactJoinedClusterEdgePair_endpoint_components_eq
      realization.retained pair other endpoint hother hendpoint]
    exact hpart
  · intro other hother
    exact definition514ActualComponentSet_owner_unique realization.retainedExactFAtRoot Hprev
      (hother endpoint hendpoint) hpart

/-- The dependent union of the actual component joined-pair carriers is
the ORIGINAL retained multiplicity-free joined-pair carrier. Each forward
map is exactly the pre-existing actual restriction embedding. -/
def retainedActualComponentJoinedPairFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      Definition57ExactJoinedClusterEdgePair (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) ≃
      Definition57ExactJoinedClusterEdgePair realization.retained :=
  Equiv.ofBijective
    (fun entry => definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
      (source := realization.retained)
      (target := definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev entry.1)
      (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev entry.1)
      entry.2)
    ⟨by
      rintro ⟨first, firstPair⟩ ⟨second, secondPair⟩ heq
      change definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
          (source := realization.retained)
          (target := definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev first)
          (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev first)
          firstPair =
        definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
          (source := realization.retained)
          (target := definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev second)
          (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev second)
          secondPair at heq
      have hfirst := definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_inComponents
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev first)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev first)
        firstPair
      have hsecond := definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource_inComponents
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev second)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev second)
        secondPair
      have hpart : first = second :=
        (realization.retainedActualComponentJoinedPair_part_existsUnique Hprev
          (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
            (source := realization.retained)
            (target := definition514ActualComponentOneLayerMolecule
              realization.retainedExactFAtRoot Hprev first)
            (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev first)
            firstPair)).unique hfirst (by rw [heq]; exact hsecond)
      subst second
      have hpairs :=
        (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
          (source := realization.retained)
          (target := definition514ActualComponentOneLayerMolecule
            realization.retainedExactFAtRoot Hprev first)
          (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev first)
          ).injective heq
      cases hpairs
      rfl,
    by
      intro pair
      obtain ⟨part, hpart, _hunique⟩ :=
        realization.retainedActualComponentJoinedPair_part_existsUnique Hprev pair
      let restriction := definition514ActualComponentRestriction
        realization.retainedExactFAtRoot Hprev part
      let fiberEquiv := definition57ExactJoinedClusterEdgePairEquivSelectedSource
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part) restriction
      refine ⟨⟨part, fiberEquiv.symm ⟨pair, hpart⟩⟩, ?_⟩
      exact congrArg Subtype.val (fiberEquiv.apply_symm_apply ⟨pair, hpart⟩)⟩

/-- Literal forward reader for the actual joined-pair family equivalence. -/
@[simp]
theorem retainedActualComponentJoinedPairFamilyEquiv_apply
    (entry : Σ part : Option
        (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      Definition57ExactJoinedClusterEdgePair (definition514ActualComponentOneLayerMolecule
        realization.retainedExactFAtRoot Hprev part)) :
    realization.retainedActualComponentJoinedPairFamilyEquiv Hprev entry =
      definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
        (source := realization.retained)
        (target := definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev entry.1)
        (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev entry.1)
        entry.2 := rfl

/-- Reindex an arbitrary real factor through the exact actual joined-pair
partition. No local physical-factor identification is presumed. -/
theorem retainedActualComponentJoinedPairFamily_product
    (factor : Definition57ExactJoinedClusterEdgePair realization.retained → ℝ) :
    (∏ pair, factor pair) =
      ∏ part : Option (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        ∏ pair : Definition57ExactJoinedClusterEdgePair (definition514ActualComponentOneLayerMolecule
          realization.retainedExactFAtRoot Hprev part),
          factor (definition57ExactJoinedClusterEdgePairEmbeddingSelectedSource
            (source := realization.retained)
            (target := definition514ActualComponentOneLayerMolecule
              realization.retainedExactFAtRoot Hprev part)
            (definition514ActualComponentRestriction realization.retainedExactFAtRoot Hprev part)
            pair) := by
  have hproduct :=
    (realization.retainedActualComponentJoinedPairFamilyEquiv Hprev).prod_comp factor
  rw [Fintype.prod_sigma] at hproduct
  simpa only [retainedActualComponentJoinedPairFamilyEquiv_apply] using hproduct.symm

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
