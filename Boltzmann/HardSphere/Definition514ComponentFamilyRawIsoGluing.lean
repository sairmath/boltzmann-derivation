module

public import Boltzmann.HardSphere.Definition514ComponentRawIncidenceReaders
public import Boltzmann.HardSphere.Definition514ComponentInternalLinkFamily

/-!
# Raw incidence gluing with explicit original-link coverage

The component correspondence preceding (5.58) and used in (5.61), printed
pp. 52--53 of the locked paper, requires recovery of the original carriers.
Here a bijection of the actual residual/single slots and genuine molecule
data isomorphisms of their canonical restrictions give a raw incidence
isomorphism of the original exact-F representatives.

Every carrier map is conjugated through the actual dependent-sum family
equivalences. All six primitive incidence laws follow from the same local
data isomorphisms and the actual restriction readers, not supplied alignment.
The initial-link family covers only links internal to some canonical part.
Accordingly each original molecule explicitly supplies precisely that
coverage law for every one of its links. This boundary is not inferred from
arbitrary previous marking or from the exact-F predicate. Empty slots,
atom-free lines, diagonal links and shared endpoints are not excluded.

The result is a RawIncidenceIso, not yet a MoleculeDataIso: global layers and
the unordered link-endpoint law are separate fields to be proved later.
No outer decoder injectivity or operator factorization is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

private def gluedCarrierEquiv
    {First Second : Type} {FirstFiber : First → Type} {SecondFiber : Second → Type}
    {Source Target : Type}
    (sourceFamily : (Σ part, FirstFiber part) ≃ Source)
    (targetFamily : (Σ part, SecondFiber part) ≃ Target)
    (parts : First ≃ Second)
    (fibers : ∀ part, FirstFiber part ≃ SecondFiber (parts part)) :
    Source ≃ Target :=
  sourceFamily.symm.trans ((Equiv.sigmaCongr parts fibers).trans targetFamily)

private theorem gluedCarrierEquiv_apply
    {First Second : Type} {FirstFiber : First → Type} {SecondFiber : Second → Type}
    {Source Target : Type}
    (sourceFamily : (Σ part, FirstFiber part) ≃ Source)
    (targetFamily : (Σ part, SecondFiber part) ≃ Target)
    (parts : First ≃ Second)
    (fibers : ∀ part, FirstFiber part ≃ SecondFiber (parts part))
    (part : First) (value : FirstFiber part) :
    gluedCarrierEquiv sourceFamily targetFamily parts fibers
        (sourceFamily ⟨part, value⟩) =
      targetFamily ⟨parts part, fibers part value⟩ := by
  change targetFamily ((Equiv.sigmaCongr parts fibers)
    (sourceFamily.symm (sourceFamily ⟨part, value⟩))) = _
  rw [sourceFamily.symm_apply_apply]
  rfl

private def coveredLinkFamilyEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (linksInternal : ∀ link : M.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot M Hprev),
        M.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet M Hprev part) link) :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Link) ≃
      M.1.data.incidence.Link :=
  (definition514ComponentInternalLinkFamilyEquiv M Hprev).trans
    { toFun := Subtype.val
      invFun := fun link => ⟨link, linksInternal link⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }

variable {parameters : Definition57Parameters} {ell : ℕ}
    {sourceRoots targetRoots : Finset ℕ}
    (source : Definition57ExactFAtRoot parameters ell sourceRoots)
    (target : Definition57ExactFAtRoot parameters ell targetRoots)
    (sourcePrevious targetPrevious : Finset ℕ)
    (partEquiv : Option (Definition514SingleRoot source sourcePrevious) ≃
      Option (Definition514SingleRoot target targetPrevious))
    (componentIso : ∀ part : Option (Definition514SingleRoot source sourcePrevious),
      MoleculeDataIso (definition514ComponentPart source sourcePrevious part).data
        (definition514ComponentPart target targetPrevious (partEquiv part)).data)
    (sourceLinksInternal : ∀ link : source.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot source sourcePrevious),
        source.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet source sourcePrevious part) link)
    (targetLinksInternal : ∀ link : target.1.data.incidence.Link,
      ∃ part : Option (Definition514SingleRoot target targetPrevious),
        target.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet target targetPrevious part) link)

/-- Genuine five-carrier raw gluing from actual canonical component data.
The explicit source and target link-coverage premises are the sole extension
from the internal-link subtype to each complete original link carrier. -/
def definition514ComponentFamilyRawIsoOfInternalLinkCoverage :
    RawIncidenceIso source.1.data.incidence target.1.data.incidence := by
  let atoms := gluedCarrierEquiv
    (definition514ComponentAtomFamilyEquiv source sourcePrevious)
    (definition514ComponentAtomFamilyEquiv target targetPrevious) partEquiv
    (fun part => (componentIso part).incidenceIso.atomEquiv)
  let edges := gluedCarrierEquiv
    (definition514ComponentEdgeFamilyEquiv source sourcePrevious)
    (definition514ComponentEdgeFamilyEquiv target targetPrevious) partEquiv
    (fun part => (componentIso part).incidenceIso.edgeEquiv)
  let ports := gluedCarrierEquiv
    (definition514ComponentPortFamilyEquiv source sourcePrevious)
    (definition514ComponentPortFamilyEquiv target targetPrevious) partEquiv
    (fun part => (componentIso part).incidenceIso.portEquiv)
  let lines := gluedCarrierEquiv
    (definition514ComponentLinesEquiv source sourcePrevious)
    (definition514ComponentLinesEquiv target targetPrevious) partEquiv
    (fun part => (componentIso part).incidenceIso.lineEquiv)
  let links := gluedCarrierEquiv
    (coveredLinkFamilyEquiv source sourcePrevious sourceLinksInternal)
    (coveredLinkFamilyEquiv target targetPrevious targetLinksInternal) partEquiv
    (fun part => (componentIso part).incidenceIso.linkEquiv)
  refine {
    atomEquiv := atoms
    edgeEquiv := edges
    portEquiv := ports
    lineEquiv := lines
    linkEquiv := links
    atomKind_map := ?_
    edgeForm_map := ?_
    portEdge_map := ?_
    portAtom_map := ?_
    portSide_map := ?_
    lineOfEdge_map := ?_ }
  · intro atom
    obtain ⟨⟨part, localAtom⟩, rfl⟩ :=
      (definition514ComponentAtomFamilyEquiv source sourcePrevious).surjective atom
    simpa only [atoms, gluedCarrierEquiv_apply,
      definition514ComponentAtomFamilyEquiv_atomKind] using
      (componentIso part).incidenceIso.atomKind_map localAtom
  · intro edge
    obtain ⟨⟨part, localEdge⟩, rfl⟩ :=
      (definition514ComponentEdgeFamilyEquiv source sourcePrevious).surjective edge
    simpa only [edges, gluedCarrierEquiv_apply,
      definition514ComponentEdgeFamilyEquiv_edgeForm] using
      (componentIso part).incidenceIso.edgeForm_map localEdge
  · intro port
    obtain ⟨⟨part, localPort⟩, rfl⟩ :=
      (definition514ComponentPortFamilyEquiv source sourcePrevious).surjective port
    simpa only [ports, edges, gluedCarrierEquiv_apply,
      definition514ComponentPortFamilyEquiv_portEdge] using
      congrArg
        (fun edge => definition514ComponentEdgeFamilyEquiv target targetPrevious
          ⟨partEquiv part, edge⟩)
        ((componentIso part).incidenceIso.portEdge_map localPort)
  · intro port
    obtain ⟨⟨part, localPort⟩, rfl⟩ :=
      (definition514ComponentPortFamilyEquiv source sourcePrevious).surjective port
    simpa only [ports, atoms, gluedCarrierEquiv_apply,
      definition514ComponentPortFamilyEquiv_portAtom] using
      congrArg
        (fun atom => definition514ComponentAtomFamilyEquiv target targetPrevious
          ⟨partEquiv part, atom⟩)
        ((componentIso part).incidenceIso.portAtom_map localPort)
  · intro port
    obtain ⟨⟨part, localPort⟩, rfl⟩ :=
      (definition514ComponentPortFamilyEquiv source sourcePrevious).surjective port
    simpa only [ports, gluedCarrierEquiv_apply,
      definition514ComponentPortFamilyEquiv_portSide] using
      (componentIso part).incidenceIso.portSide_map localPort
  · intro edge
    obtain ⟨⟨part, localEdge⟩, rfl⟩ :=
      (definition514ComponentEdgeFamilyEquiv source sourcePrevious).surjective edge
    simpa only [edges, lines, gluedCarrierEquiv_apply,
      definition514ComponentEdgeFamilyEquiv_lineOfEdge] using
      congrArg
        (fun line => definition514ComponentLinesEquiv target targetPrevious
          ⟨partEquiv part, line⟩)
        ((componentIso part).incidenceIso.lineOfEdge_map localEdge)

/-- Each carrier map sends a genuine source-family entry to the corresponding
target-family entry. The link clause reads the original full link identities
through the canonical inverse naming on both sides. -/
theorem definition514ComponentFamilyRawIsoOfInternalLinkCoverage_family_maps :
    let iso := definition514ComponentFamilyRawIsoOfInternalLinkCoverage
      source target sourcePrevious targetPrevious partEquiv componentIso
      sourceLinksInternal targetLinksInternal
    (∀ part atom,
      iso.atomEquiv (definition514ComponentAtomFamilyEquiv source sourcePrevious
        ⟨part, atom⟩) =
      definition514ComponentAtomFamilyEquiv target targetPrevious
        ⟨partEquiv part, (componentIso part).incidenceIso.atomEquiv atom⟩) ∧
    (∀ part edge,
      iso.edgeEquiv (definition514ComponentEdgeFamilyEquiv source sourcePrevious
        ⟨part, edge⟩) =
      definition514ComponentEdgeFamilyEquiv target targetPrevious
        ⟨partEquiv part, (componentIso part).incidenceIso.edgeEquiv edge⟩) ∧
    (∀ part port,
      iso.portEquiv (definition514ComponentPortFamilyEquiv source sourcePrevious
        ⟨part, port⟩) =
      definition514ComponentPortFamilyEquiv target targetPrevious
        ⟨partEquiv part, (componentIso part).incidenceIso.portEquiv port⟩) ∧
    (∀ part line,
      iso.lineEquiv (definition514ComponentLinesEquiv source sourcePrevious
        ⟨part, line⟩) =
      definition514ComponentLinesEquiv target targetPrevious
        ⟨partEquiv part, (componentIso part).incidenceIso.lineEquiv line⟩) ∧
    (∀ part link,
      iso.linkEquiv
        (((definition514ActualComponentRestriction source sourcePrevious part
          ).linkEquiv.symm link).1) =
      ((definition514ActualComponentRestriction target targetPrevious (partEquiv part)
        ).linkEquiv.symm ((componentIso part).incidenceIso.linkEquiv link)).1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro part atom
    exact gluedCarrierEquiv_apply
      (definition514ComponentAtomFamilyEquiv source sourcePrevious)
      (definition514ComponentAtomFamilyEquiv target targetPrevious)
      partEquiv (fun part => (componentIso part).incidenceIso.atomEquiv) part atom
  · intro part edge
    exact gluedCarrierEquiv_apply
      (definition514ComponentEdgeFamilyEquiv source sourcePrevious)
      (definition514ComponentEdgeFamilyEquiv target targetPrevious)
      partEquiv (fun part => (componentIso part).incidenceIso.edgeEquiv) part edge
  · intro part port
    exact gluedCarrierEquiv_apply
      (definition514ComponentPortFamilyEquiv source sourcePrevious)
      (definition514ComponentPortFamilyEquiv target targetPrevious)
      partEquiv (fun part => (componentIso part).incidenceIso.portEquiv) part port
  · intro part line
    exact gluedCarrierEquiv_apply
      (definition514ComponentLinesEquiv source sourcePrevious)
      (definition514ComponentLinesEquiv target targetPrevious)
      partEquiv (fun part => (componentIso part).incidenceIso.lineEquiv) part line
  · intro part link
    exact gluedCarrierEquiv_apply
      (coveredLinkFamilyEquiv source sourcePrevious sourceLinksInternal)
      (coveredLinkFamilyEquiv target targetPrevious targetLinksInternal)
      partEquiv (fun part => (componentIso part).incidenceIso.linkEquiv) part link

end

end Boltzmann.HardSphere
