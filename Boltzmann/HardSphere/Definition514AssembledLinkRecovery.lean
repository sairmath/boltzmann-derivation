module

public import Boltzmann.HardSphere.Definition514FiniteAssemblyLinkLines
public import Boltzmann.Molecule.ComponentRestrictionLinkLines
public import Boltzmann.HardSphere.Definition514FiniteAssemblyComponentPhysicalRecovery

/-!
# Literal original-link recovery in actual assembled components

The component correspondence preceding (5.58), printed p. 52, must retain
the actual original initial-link identities. The existing full physical
component recovery already decodes every original line through its actual
embedding. The actual finite fold now also transports full link-line pairs.

These two routes give the same unordered pair for the recovered link and
the recorded link embedding. Original well-formed endpoint injectivity,
together with the genuine bottom-end/line pair equivalence, identifies the
links themselves. No identity is inferred from equal counts or from an
arbitrary assembly-state coherence premise. The actual restriction then
proves that each such embedded link is internal to its allocated owner
image, including diagonal links, shared endpoints and atom-free lines.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open ComponentRestrictionConstruction
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
variable {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- The physical recovery's decoded original link is literally the recorded
link embedding of the actual finite assembly. -/
theorem definition514Equation561AssembledComponentPhysicalIso_link_source
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (link : (definition514Equation561AllocatedComponent realization part).data.incidence.Link) :
    ((componentRestrictionLinkNaming
      (definition514Equation561AssembledMolecule realization).data
      ((definition514Equation561AllocatedComponent realization part
        ).data.incidence.lineFinset.image
        (fun line => definition57ExactComponentOfLine
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledComponentLineEmbedding realization part line)))
      ).symm
      ((definition514Equation561AssembledComponentPhysicalIso realization part
        ).dataIso.incidenceIso.linkEquiv link)).1 =
      definition514Equation561AssembledComponentLinkEmbedding realization part link := by
  let assembled := definition514Equation561AssembledMolecule realization
  let allocated := definition514Equation561AllocatedComponent realization part
  let components := allocated.data.incidence.lineFinset.image
    (fun line => definition57ExactComponentOfLine assembled
      (definition514Equation561AssembledComponentLineEmbedding realization part line))
  let restriction := canonicalComponentRestrictionRealization assembled.wellFormed components
  let recovery := definition514Equation561AssembledComponentPhysicalIso realization part
  apply assembled.wellFormed.initialLinkWellFormed.linkEnds_injective
  apply assembled.wellFormed.lineEndWellFormed.bottomEndPairEquivLinePair.injective
  change assembled.data.links.linkLines assembled.wellFormed.lineEndWellFormed
      (restriction.linkEquiv.symm (recovery.dataIso.incidenceIso.linkEquiv link)).1 =
    assembled.data.links.linkLines assembled.wellFormed.lineEndWellFormed
      (definition514Equation561AssembledComponentLinkEmbedding realization part link)
  calc
    _ = Sym2.map (fun line =>
          (restriction.lineEquiv.symm (recovery.dataIso.incidenceIso.lineEquiv line)).1)
        (allocated.data.links.linkLines allocated.wellFormed.lineEndWellFormed link) :=
      restriction.linkLines_decode_comp_dataIso recovery.dataIso allocated.wellFormed link
    _ = Sym2.map (definition514Equation561AssembledComponentLineEmbedding realization part)
        (allocated.data.links.linkLines allocated.wellFormed.lineEndWellFormed link) := by
      apply congrArg (fun mapping => Sym2.map mapping
        (allocated.data.links.linkLines allocated.wellFormed.lineEndWellFormed link))
      funext line
      exact definition514Equation561AssembledComponentPhysicalIso_line_source realization part line
    _ = assembled.data.links.linkLines assembled.wellFormed.lineEndWellFormed
        (definition514Equation561AssembledComponentLinkEmbedding realization part link) :=
      (definition514Equation561AssembledComponentLinkEmbedding_linkLines
        realization part link).symm

/-- Each recorded allocated link is genuinely internal to the complete
original owner image of that allocated part. -/
theorem definition514Equation561AssembledComponentLinkEmbedding_internal
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (link : (definition514Equation561AllocatedComponent realization part).data.incidence.Link) :
    (definition514Equation561AssembledMolecule realization).data.InitialLinkInternalToMoleculeComponents
      ((definition514Equation561AllocatedComponent realization part
        ).data.incidence.lineFinset.image
        (fun line => definition57ExactComponentOfLine
          (definition514Equation561AssembledMolecule realization)
          (definition514Equation561AssembledComponentLineEmbedding realization part line)))
      (definition514Equation561AssembledComponentLinkEmbedding realization part link) := by
  let assembled := definition514Equation561AssembledMolecule realization
  let components := (definition514Equation561AllocatedComponent realization part
    ).data.incidence.lineFinset.image
    (fun line => definition57ExactComponentOfLine assembled
      (definition514Equation561AssembledComponentLineEmbedding realization part line))
  let restriction := canonicalComponentRestrictionRealization assembled.wellFormed components
  have internal := restriction.targetLink_isInternal
    ((definition514Equation561AssembledComponentPhysicalIso realization part
      ).dataIso.incidenceIso.linkEquiv link)
  exact (definition514Equation561AssembledComponentPhysicalIso_link_source
    realization part link) ▸ internal

end

end Boltzmann.HardSphere
