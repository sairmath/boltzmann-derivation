module

public import Boltzmann.HardSphere.Definition514ComponentFamilyRawIsoGluing
public import Boltzmann.HardSphere.Definition514ComponentLinkEndpointReader

/-!
# Full component data gluing with explicit original-link coverage

The component correspondence preceding (5.58) and used in (5.61), printed
pp. 52--53, requires recovery of full molecule data, not only raw incidence.
Here the actual raw family isomorphism is upgraded using the genuine
canonical restriction layer and unordered initial-link endpoint readers.

Both original molecules explicitly supply coverage of every original link
by some canonical part. This is the same unresolved boundary as in the raw
constructor, not inferred from arbitrary marking. Component isomorphisms
and the slot equivalence are genuine inputs. All bounds, physical atom
layers, start layers, complete finish codes and both link endpoints are
preserved. No root-label/marking isomorphism, outer decoder injectivity, or
paper factorization is concluded by this data-level construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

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

/-- Complete original molecule-data gluing from genuine component data
isomorphisms and explicit coverage of the two original initial-link carriers. -/
def definition514ComponentFamilyDataIsoOfInternalLinkCoverage :
    MoleculeDataIso source.1.data target.1.data := by
  let raw := definition514ComponentFamilyRawIsoOfInternalLinkCoverage
    source target sourcePrevious targetPrevious partEquiv componentIso
    sourceLinksInternal targetLinksInternal
  have maps := definition514ComponentFamilyRawIsoOfInternalLinkCoverage_family_maps
    source target sourcePrevious targetPrevious partEquiv componentIso
    sourceLinksInternal targetLinksInternal
  have bottomMap (part : Option (Definition514SingleRoot source sourcePrevious))
      (endEdge : (definition514ComponentPart source sourcePrevious part
        ).data.incidence.BottomEnd) :
      raw.bottomEndEquiv
          (definition514ComponentBottomEndSource source sourcePrevious part endEdge) =
        definition514ComponentBottomEndSource target targetPrevious (partEquiv part)
          ((componentIso part).incidenceIso.bottomEndEquiv endEdge) := by
    apply Subtype.ext
    change raw.edgeEquiv
        (definition514ComponentBottomEndSource source sourcePrevious part endEdge).1 =
      (definition514ComponentBottomEndSource target targetPrevious (partEquiv part)
        ((componentIso part).incidenceIso.bottomEndEquiv endEdge)).1
    calc
      raw.edgeEquiv
          (definition514ComponentBottomEndSource source sourcePrevious part endEdge).1 =
          raw.edgeEquiv (definition514ComponentEdgeFamilyEquiv source sourcePrevious
            ⟨part, endEdge.1⟩) :=
        congrArg raw.edgeEquiv
          (definition514ComponentBottomEndSource_edge source sourcePrevious part endEdge)
      _ = definition514ComponentEdgeFamilyEquiv target targetPrevious
          ⟨partEquiv part, (componentIso part).incidenceIso.edgeEquiv endEdge.1⟩ :=
        maps.2.1 part endEdge.1
      _ = (definition514ComponentBottomEndSource target targetPrevious (partEquiv part)
          ((componentIso part).incidenceIso.bottomEndEquiv endEdge)).1 :=
        (definition514ComponentBottomEndSource_edge target targetPrevious (partEquiv part)
          ((componentIso part).incidenceIso.bottomEndEquiv endEdge)).symm
  refine {
    incidenceIso := raw
    bounds_eq :=
      (definition514ActualComponentRestriction source sourcePrevious none).bounds_eq.trans
        ((componentIso none).bounds_eq.trans
          (definition514ActualComponentRestriction target targetPrevious
            (partEquiv none)).bounds_eq.symm)
    atomLayer_map := ?_
    startLayer_map := ?_
    finishLayer_map := ?_
    linkEnds_map := ?_ }
  · intro atom
    obtain ⟨⟨part, localAtom⟩, rfl⟩ :=
      (definition514ComponentAtomFamilyEquiv source sourcePrevious).surjective atom
    calc
      (target.1.data.layers.atomLayer (raw.atomEquiv
          (definition514ComponentAtomFamilyEquiv source sourcePrevious ⟨part, localAtom⟩))).1 =
          (target.1.data.layers.atomLayer
            (definition514ComponentAtomFamilyEquiv target targetPrevious
              ⟨partEquiv part, (componentIso part).incidenceIso.atomEquiv localAtom⟩)).1 :=
        congrArg (fun value => (target.1.data.layers.atomLayer value).1)
          (maps.1 part localAtom)
      _ = ((definition514ComponentPart target targetPrevious (partEquiv part)
          ).data.layers.atomLayer ((componentIso part).incidenceIso.atomEquiv localAtom)).1 :=
        definition514ComponentAtomFamilyEquiv_atomLayer target targetPrevious _
      _ = ((definition514ComponentPart source sourcePrevious part
          ).data.layers.atomLayer localAtom).1 := (componentIso part).atomLayer_map localAtom
      _ = (source.1.data.layers.atomLayer
          (definition514ComponentAtomFamilyEquiv source sourcePrevious ⟨part, localAtom⟩)).1 :=
        (definition514ComponentAtomFamilyEquiv_atomLayer source sourcePrevious
          ⟨part, localAtom⟩).symm
  · intro line
    obtain ⟨⟨part, localLine⟩, rfl⟩ :=
      (definition514ComponentLinesEquiv source sourcePrevious).surjective line
    calc
      (target.1.data.layers.startLayer (raw.lineEquiv
          (definition514ComponentLinesEquiv source sourcePrevious ⟨part, localLine⟩))).1 =
          (target.1.data.layers.startLayer
            (definition514ComponentLinesEquiv target targetPrevious
              ⟨partEquiv part, (componentIso part).incidenceIso.lineEquiv localLine⟩)).1 :=
        congrArg (fun value => (target.1.data.layers.startLayer value).1)
          (maps.2.2.2.1 part localLine)
      _ = ((definition514ComponentPart target targetPrevious (partEquiv part)
          ).data.layers.startLayer ((componentIso part).incidenceIso.lineEquiv localLine)).1 :=
        definition514ComponentLinesEquiv_startLayer target targetPrevious _
      _ = ((definition514ComponentPart source sourcePrevious part
          ).data.layers.startLayer localLine).1 := (componentIso part).startLayer_map localLine
      _ = (source.1.data.layers.startLayer
          (definition514ComponentLinesEquiv source sourcePrevious ⟨part, localLine⟩)).1 :=
        (definition514ComponentLinesEquiv_startLayer source sourcePrevious
          ⟨part, localLine⟩).symm
  · intro line
    obtain ⟨⟨part, localLine⟩, rfl⟩ :=
      (definition514ComponentLinesEquiv source sourcePrevious).surjective line
    calc
      FinishLayer.exactCode (target.1.data.layers.finishLayer (raw.lineEquiv
          (definition514ComponentLinesEquiv source sourcePrevious ⟨part, localLine⟩))) =
          FinishLayer.exactCode (target.1.data.layers.finishLayer
            (definition514ComponentLinesEquiv target targetPrevious
              ⟨partEquiv part, (componentIso part).incidenceIso.lineEquiv localLine⟩)) :=
        congrArg (fun value => FinishLayer.exactCode (target.1.data.layers.finishLayer value))
          (maps.2.2.2.1 part localLine)
      _ = FinishLayer.exactCode ((definition514ComponentPart target targetPrevious
          (partEquiv part)).data.layers.finishLayer
            ((componentIso part).incidenceIso.lineEquiv localLine)) :=
        definition514ComponentLinesEquiv_finishLayer target targetPrevious _
      _ = FinishLayer.exactCode ((definition514ComponentPart source sourcePrevious
          part).data.layers.finishLayer localLine) := (componentIso part).finishLayer_map localLine
      _ = FinishLayer.exactCode (source.1.data.layers.finishLayer
          (definition514ComponentLinesEquiv source sourcePrevious ⟨part, localLine⟩)) :=
        (definition514ComponentLinesEquiv_finishLayer source sourcePrevious
          ⟨part, localLine⟩).symm
  · intro link
    obtain ⟨⟨part, localLink⟩, image⟩ :=
      (definition514ComponentInternalLinkFamilyEquiv source sourcePrevious).surjective
        ⟨link, sourceLinksInternal link⟩
    have imageVal := congrArg Subtype.val image
    let sourceEnd := definition514ComponentBottomEndSource source sourcePrevious part
    let targetEnd := definition514ComponentBottomEndSource target targetPrevious (partEquiv part)
    let localEnds := (definition514ComponentPart source sourcePrevious part
      ).data.links.linkEnds localLink
    calc
      target.1.data.links.linkEnds (raw.linkEquiv link) =
          target.1.data.links.linkEnds (raw.linkEquiv
            (definition514ComponentInternalLinkFamilyEquiv source sourcePrevious
              ⟨part, localLink⟩).1) :=
        congrArg (fun value => target.1.data.links.linkEnds (raw.linkEquiv value)) imageVal.symm
      _ = target.1.data.links.linkEnds
          (definition514ComponentInternalLinkFamilyEquiv target targetPrevious
            ⟨partEquiv part, (componentIso part).incidenceIso.linkEquiv localLink⟩).1 :=
        congrArg target.1.data.links.linkEnds (maps.2.2.2.2 part localLink)
      _ = Sym2.map targetEnd
          ((definition514ComponentPart target targetPrevious (partEquiv part)
            ).data.links.linkEnds ((componentIso part).incidenceIso.linkEquiv localLink)) :=
        definition514ComponentInternalLinkFamilyEquiv_linkEnds target targetPrevious _
      _ = Sym2.map targetEnd
          (Sym2.map (componentIso part).incidenceIso.bottomEndEquiv localEnds) :=
        congrArg (Sym2.map targetEnd) ((componentIso part).linkEnds_map localLink)
      _ = Sym2.map (targetEnd ∘ (componentIso part).incidenceIso.bottomEndEquiv) localEnds :=
        Sym2.map_map _
      _ = Sym2.map (raw.bottomEndEquiv ∘ sourceEnd) localEnds := by
        apply congrArg (fun mapping => Sym2.map mapping localEnds)
        funext endEdge
        exact (bottomMap part endEdge).symm
      _ = Sym2.map raw.bottomEndEquiv (Sym2.map sourceEnd localEnds) :=
        (Sym2.map_map _).symm
      _ = Sym2.map raw.bottomEndEquiv
          (source.1.data.links.linkEnds
            (definition514ComponentInternalLinkFamilyEquiv source sourcePrevious
              ⟨part, localLink⟩).1) :=
        congrArg (Sym2.map raw.bottomEndEquiv)
          (definition514ComponentInternalLinkFamilyEquiv_linkEnds source sourcePrevious
            ⟨part, localLink⟩).symm
      _ = Sym2.map raw.bottomEndEquiv (source.1.data.links.linkEnds link) :=
        congrArg (fun value => Sym2.map raw.bottomEndEquiv
          (source.1.data.links.linkEnds value)) imageVal

end

end Boltzmann.HardSphere
