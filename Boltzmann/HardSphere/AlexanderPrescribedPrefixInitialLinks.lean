module

public import Boltzmann.HardSphere.AlexanderPrescribedPrefixLinePath

/-!
# Exact unordered initial links on the all-particle prefix

The proved target line paths give one genuine bottom end for each original
particle identity. The line/end bijections transport the actual unordered
source link endpoints, preserving every link identity and both particle
endpoints, including diagonal pairs and newly vacant particles. Injectivity
is inherited through genuine equivalences, not cardinalities. Layer-start
compatibility and physical reduction identification are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.AlexanderPrescribedPrefix

variable {data : MoleculeData} {completed : AtomSubmolecule data}
  {labels : NormalizedLineLabeling data.incidence}
  {word : List (Boltzmann.HardSphere.AlexanderBackwardPair data.incidence.lineCount)}

/-- Match each original bottom end to the genuine new bottom end of the
SAME particle, using the two proved line/end equivalences. -/
def bottomEndEquiv
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic) :
    data.incidence.BottomEnd ≃ (incidence data completed).BottomEnd :=
  hpath.lineEnds.lineEquivBottomEnd.symm.trans
    (linePathWellFormed parsed hpath acyclic).lineEnds.lineEquivBottomEnd

/-- Endpoint transport keeps the exact original particle-line owner. -/
theorem lineOfEdge_bottomEndEquiv
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic)
    (endEdge : data.incidence.BottomEnd) :
    (incidence data completed).lineOfEdge (bottomEndEquiv parsed hpath acyclic endEdge).1 =
      data.incidence.lineOfEdge endEdge.1 :=
  (linePathWellFormed parsed hpath acyclic).lineEnds.lineOfEdge_bottomEndOf _

/-- Retain every actual source link identity and transport its unordered
pair through the fixed particle-line carrier, with no matching assumption. -/
def initialLinks
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic) :
    InitialLinkData (incidence data completed) where
  linkEnds link := (linePathWellFormed parsed hpath acyclic).lineEnds.bottomEndPairEquivLinePair.symm
    (hpath.lineEnds.bottomEndPairEquivLinePair (data.links.linkEnds link))

/-- The pair-equivalence definition is exactly the pointwise unordered
map of the genuine source bottom-end equivalence, also for diagonal pairs. -/
theorem initialLinks_linkEnds_map
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic)
    (link : data.incidence.Link) :
    (initialLinks parsed hpath acyclic).linkEnds link =
      Sym2.map (bottomEndEquiv parsed hpath acyclic) (data.links.linkEnds link) := by
  dsimp only [initialLinks]
  generalize data.links.linkEnds link = pair
  induction pair using Sym2.inductionOn
  rfl

/-- Every named link has precisely its original unordered particle pair. -/
theorem initialLinks_linkLines
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic)
    (link : data.incidence.Link) :
    (initialLinks parsed hpath acyclic).linkLines (linePathWellFormed parsed hpath acyclic).lineEnds
        link = data.links.linkLines hpath.lineEnds link :=
  (linePathWellFormed parsed hpath acyclic).lineEnds.bottomEndPairEquivLinePair.apply_symm_apply _

/-- Distinct original link pairs remain distinct through the exact pair
equivalence; no atom or particle count identifies endpoints. -/
theorem initialLinks_linkEnds_injective
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic)
    (source : Function.Injective data.links.linkEnds) :
    Function.Injective (initialLinks parsed hpath acyclic).linkEnds :=
  (linePathWellFormed parsed hpath acyclic).lineEnds.bottomEndPairEquivLinePair.symm.injective.comp
    (hpath.lineEnds.bottomEndPairEquivLinePair.injective.comp source)

/-- Exact line/link incidence is preserved in both directions, including
particles having no retained atom and links with identical endpoints. -/
theorem initialLinks_lineIncident_iff
    (parsed : Boltzmann.HardSphere.AlexanderPrescribedWordParse data labels word completed)
    (hpath : data.incidence.LinePathWellFormed) (acyclic : data.incidence.ParentAcyclic)
    (link : data.incidence.Link) (line : data.incidence.Line) :
    (initialLinks parsed hpath acyclic).LineIncident
        (linePathWellFormed parsed hpath acyclic).lineEnds link line ↔
      data.links.LineIncident hpath.lineEnds link line := by
  unfold InitialLinkData.LineIncident
  rw [initialLinks_linkLines]

end Boltzmann.Molecule.AlexanderPrescribedPrefix
