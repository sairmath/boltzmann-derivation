module

public import Boltzmann.HardSphere.Equation571CanonicalInitialForest
public import Boltzmann.HardSphere.LayerCutCandidateQualification

/-!
# The actual cut sequence carries the original canonical initial forest

Every original initial-link identity is transported by the complete bottom
cut link equivalence, and its whole unordered natural-label pair is unchanged.
Consequently the canonical forest on the exact original incident-label support
realizes the actual first piece. Its forest and no-isolated-vertex fields are
derived from the original complete bottom forest and actual support; no forest
or realization is an additional input. Loops are excluded by the actual forest
certificate, and parallel link identities are not discarded by a support map.

Source: Definition 3.1(3) and Definition 3.3, page 26; Definition 3.20(1c),
pages 31--32; the full-support forest following (5.71), page 54; and the same
literal L and H0 in (5.87)--(5.88), pages 57--58, of the locked paper.

Remaining quotient boundary: Definition 3.3 preserves only terminal root
labels. An original non-root line can be an intermediate cut's root, whose
literal label is then part of that piece's class. Thus the present actual
construction does not supply a cut map on coarse whole-molecule classes into
fixed-root piece-class tuples. Nor does it infer interface compatibility or
literal H0 preservation from arbitrary root-label piece isomorphisms. No
arbitrary-sequence inverse, summation reindexing or full (5.88) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The actual bottom-cut link map preserves the COMPLETE unordered label
pair, including possible repeated endpoint presentations before foresthood. -/
theorem layerCutBottom_initialLinkLabelPair
    (M : LabeledMolecule) (link : M.data.incidence.Link) :
    equation571InitialLinkLabelPair (M.layerCut M.data.layers.bounds.bottom)
        (M.data.layerCutBottomLinkEquiv M.wellFormed link) =
      equation571InitialLinkLabelPair M link := by
  have forgetting := M.data.layerCutInitialLinkData_linkLines_forget M.wellFormed
    M.data.layers.bounds.bottom ⟨link, M.wellFormed.initialLinkWellFormed.ellLo_eq_one link⟩
  have labels := congrArg (Sym2.map M.labels) forgetting
  unfold equation571InitialLinkLabelPair
  erw [M.data.layerCutBottomLinkEquiv_apply]
  change Sym2.map (fun line => M.labels
    ((M.data.layerCutLineEquivIdentity M.data.layers.bounds.bottom).symm line).1)
      ((M.data.layerCutInitialLinkData M.wellFormed M.data.layers.bounds.bottom).linkLines
        (M.data.layerCutRawIncidence_lineEndWellFormed M.wellFormed M.data.layers.bounds.bottom
          (M.data.layerCutInitialLinkCount M.data.layers.bounds.bottom))
        (M.data.layerCutInitialLinkEquivIdentity M.data.layers.bounds.bottom
          ⟨link, M.wellFormed.initialLinkWellFormed.ellLo_eq_one link⟩)) = _
  rw [Sym2.map_map] at labels
  convert labels using 1
  rfl

/-- Reindexing ALL actual links, in both directions, preserves the complete
label-pair finset of the bottom cut, not merely its vertex support. -/
theorem layerCutBottom_initialLinkLabelPairs (M : LabeledMolecule) :
    equation571InitialLinkLabelPairs (M.layerCut M.data.layers.bounds.bottom) =
      equation571InitialLinkLabelPairs M := by
  ext pair
  constructor
  · intro member
    obtain ⟨link, _, naming⟩ := Finset.mem_image.mp member
    obtain ⟨original, rfl⟩ := (M.data.layerCutBottomLinkEquiv M.wellFormed).surjective link
    exact Finset.mem_image.mpr ⟨original, M.data.incidence.mem_linkFinset original,
      (layerCutBottom_initialLinkLabelPair M original).symm.trans naming⟩
  · intro member
    obtain ⟨link, _, naming⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨M.data.layerCutBottomLinkEquiv M.wellFormed link,
      (M.layerCut M.data.layers.bounds.bottom).data.incidence.mem_linkFinset _,
      (layerCutBottom_initialLinkLabelPair M link).trans naming⟩

variable (parameters : Proposition325Parameters)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (M : LabeledMolecule)
variable (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)

/-- The literal forest is the ORIGINAL canonical initial-link pair forest,
on exactly its original support, with every structural field source-derived. -/
def layerCutCanonicalInitialForest :
    Equation571InitialForestSummand (initialLinkLabelSet M) :=
  equation571CanonicalInitialForest M representative.1 representative.2.2.2.2.2.1.2

/-- That SAME canonical original forest realizes the actual first cut via
the complete pair equality, not from support or bottom foresthood alone. -/
theorem layerCutCanonicalInitialForest_realizes_firstPiece :
    (layerCutCanonicalInitialForest parameters ell M representative).Realizes
      (layerCutExactRegularPregluingData parameters ell M representative).firstPiece := by
  rw [layerCutExactRegularPregluingData_firstPiece]
  change equation571InitialLinkLabelPairs (M.layerCut M.data.layers.bounds.bottom) = _
  rw [layerCutBottom_initialLinkLabelPairs]
  exact equation571CanonicalInitialForest_realizes M representative.1 representative.2.2.2.2.2.1.2

/-- The actual sequence supplies its full literal source forest realization
on its displayed H0, with no independent G or realization hypothesis. -/
def layerCutCanonicalInitialForestRealization :
    {forest : Equation571InitialForestSummand
      ((layerCutExactRegularSequence parameters ell M representative).roots
        (equation588ZeroRootIndex ell)) //
      forest.Realizes ((layerCutExactRegularSequence parameters ell M representative).pieces
        (equation588FirstPositiveLayer ell)).1} := by
  have zero : (layerCutExactRegularSequence parameters ell M representative).roots
      (equation588ZeroRootIndex ell) = initialLinkLabelSet M :=
    layerCutRootFamily_zero parameters ell M representative
  rw [zero]
  exact ⟨layerCutCanonicalInitialForest parameters ell M representative,
    layerCutCanonicalInitialForest_realizes_firstPiece parameters ell M representative⟩

/-- The displayed source-domain forest has exactly ALL original natural-label
endpoint pairs. Transport to the sequence's H0 changes no literal pair. -/
theorem layerCutCanonicalInitialForestRealization_labelPairs :
    (layerCutCanonicalInitialForestRealization parameters ell M representative).1.labelPairs =
      equation571InitialLinkLabelPairs M := by
  have realization := (layerCutCanonicalInitialForestRealization parameters ell M representative).2
  change equation571InitialLinkLabelPairs
    (layerCutExactRegularPregluingData parameters ell M representative).firstPiece = _ at realization
  rw [layerCutExactRegularPregluingData_firstPiece, layerCutBottom_initialLinkLabelPairs] at realization
  exact realization.symm

end
end Boltzmann.HardSphere
