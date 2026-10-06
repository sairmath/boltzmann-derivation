module

public import Boltzmann.HardSphere.Definition514FiniteAssemblyLinkFamilyEquiv
public import Boltzmann.HardSphere.Definition514AssembledComponentSelections
public import Boltzmann.HardSphere.Definition514AssembledLinkRecovery
public import Boltzmann.HardSphere.Definition514ActualPermutationRobustReconstruction

/-!
# Initial-link coverage of the actual reconstructed assembly

Initial links are an original carrier in Definition 3.1(3), printed p. 26.
The component reconstruction preceding (5.58) and used in (5.61), printed
pp. 52--53, assembles the actual allocated components by finite coproducts.
Every original link of this particular assembly therefore comes from an
actual allocated link. Its literal original-link recovery places both
unordered endpoints in that allocated component's complete owner image.
The proved canonical selection equality identifies that image with the
corresponding residual or single-component slot.

This proves coverage on the actual assembled exact representative and its
existing reconstruction ambient, including layer one, diagonal links,
shared endpoints, and empty component link fibers. No layer restriction,
marking-coverage assumption, or supplied assembly coherence is needed.
It does not assert coverage for arbitrary marked exact representatives,
nor an unrestricted outer-decoder injectivity theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- Every original initial link of the actual assembled exact molecule is
internal to one of its genuine canonical residual/single component slots.
The structural certificate and component selection are already proved. -/
theorem definition514Equation561Assembled_links_internal_canonicalParts
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let M := definition514Equation561AssembledExactFAtRoot realization
      (definition514Equation561FiniteAssembly_structuralClosure realization)
    let previous := definition514Equation561AssembledPreviousLabels realization
    ∀ link : M.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot M previous),
        M.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet M previous part) link := by
  dsimp only
  intro link
  let family := definition514Equation561FiniteAssemblyLinkFamilyEquiv realization
    rhs.componentOrder (definition514Equation561ComponentOrder_nonempty rhs)
    rhs.componentOrder_nodup
  obtain ⟨entry, image⟩ := family.surjective link
  rcases entry with ⟨⟨part, _member⟩, original⟩
  change definition514Equation561AssembledComponentLinkEmbedding
    realization part original = link at image
  obtain ⟨canonicalPart, rfl⟩ :=
    (Equiv.optionCongr
      (definition514Equation561AssembledDiscardedRootEquiv realization)).surjective part
  refine ⟨canonicalPart, ?_⟩
  rw [definition514Equation561Assembled_canonicalComponentSet_eq_componentImage,
    ← image]
  exact definition514Equation561AssembledComponentLinkEmbedding_internal
    realization _ original

/-- The existing actual permutation-robust reconstruction has complete
initial-link coverage in its own original ambient carrier. This is a
property of the constructed ambient, not an additional decoder premise. -/
theorem definition514Equation561ActualPermutationRobustReconstruction_links_internal
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    let ambient :=
      (definition514Equation561ActualPermutationRobustReconstruction realization).ambient
    ∀ link : ambient.molecule.1.data.incidence.Link,
      ∃ part : Option
        (Definition514SingleRoot ambient.molecule ambient.previousLabels),
        ambient.molecule.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet ambient.molecule ambient.previousLabels part)
          link := by
  exact definition514Equation561Assembled_links_internal_canonicalParts realization

end

end Boltzmann.HardSphere
