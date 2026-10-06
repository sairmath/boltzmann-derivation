module

public import Boltzmann.HardSphere.Equation588LiteralSourceNoninjectivity
public import Boltzmann.HardSphere.Section5GeometricMixedSourceWeight

/-!
# Original canonical-cut roots and literal forest

The independent canonical-cut input has the same original root family,
including H0. The SAME original literal forest realizes its first piece;
this is derived using the actual cut/source link and physical-label maps.
The inherited-label kernel comes from the supplied admissible source input
and is not asserted for an arbitrary regular representative sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation588CanonicalCutSourceCoordinates
open Classical Boltzmann.Molecule
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

private theorem pair_cut_source
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (kernel : Equation588InheritedLabelKernelExact sequence)
    (link : ((equation588CandidateLabeledMolecule sequence kernel).layerCut
      (equation588CandidatePieceLayer piece)).data.incidence.Link) :
    equation571InitialLinkLabelPair
        ((equation588CandidateLabeledMolecule sequence kernel).layerCut (equation588CandidatePieceLayer piece)) link =
      equation571InitialLinkLabelPair (sequence.pieces piece).1
        (equation588CandidateLayerCutLinkEquiv sequence piece link) := by
  have mapped := congrArg (Sym2.map (sequence.pieces piece).1.labels)
    (equation588CandidateLayerCut_linkLines sequence piece link)
  rw [Sym2.map_map] at mapped
  exact (Sym2.map_congr (fun line _ =>
    (equation588CandidateLayerCut_label sequence piece kernel line).symm)).trans mapped.symm

/-- ALL literal unordered initial-link pairs are preserved by the actual
ordinary cut/source maps, independently of consumed end decorations. -/
theorem initialLinkLabelPairs_cut_source
    (sequence : Equation587ExactRegularRepresentativeSequence parameters ell H)
    (piece : PositiveCumulantLayerIndex ell.1)
    (kernel : Equation588InheritedLabelKernelExact sequence) :
    equation571InitialLinkLabelPairs
        ((equation588CandidateLabeledMolecule sequence kernel).layerCut (equation588CandidatePieceLayer piece)) =
      equation571InitialLinkLabelPairs (sequence.pieces piece).1 := by
  ext pair
  constructor
  · intro belongs
    obtain ⟨link, _, equal⟩ := Finset.mem_image.mp belongs
    exact Finset.mem_image.mpr ⟨equation588CandidateLayerCutLinkEquiv sequence piece link,
      (sequence.pieces piece).1.data.incidence.mem_linkFinset _,
      (pair_cut_source sequence piece kernel link).symm.trans equal⟩
  · intro belongs
    obtain ⟨link, _, equal⟩ := Finset.mem_image.mp belongs
    obtain ⟨original, rfl⟩ := (equation588CandidateLayerCutLinkEquiv sequence piece).surjective link
    exact Finset.mem_image.mpr ⟨original,
      ((equation588CandidateLabeledMolecule sequence kernel).layerCut (equation588CandidatePieceLayer piece)).data.incidence.mem_linkFinset _,
      (pair_cut_source sequence piece kernel original).trans equal⟩

/-- The SAME original forest L realizes the first piece of the independent
canonical-cut input. No replacement forest or pair-set equality is assumed. -/
theorem canonicalCut_firstForestRealizes
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    input.2.1.Realizes
      ((equation588LiteralSourceCanonicalCut input).1.pieces (equation588FirstPositiveLayer ell)).1 := by
  rw [equation588LiteralSourceCanonicalCut_piece]
  exact (initialLinkLabelPairs_cut_source input.1 (equation588FirstPositiveLayer ell) input.2.2.1).trans
    input.2.2.2.2

private theorem canonicalCut_zeroRoot
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    (equation588LiteralSourceCanonicalCut input).1.roots (equation588ZeroRootIndex ell) =
      input.1.roots (equation588ZeroRootIndex ell) :=
  ((equation588LiteralSourceCanonicalCut input).2.1.initialLinkLabelSet_eq_of_realizes _
    (equation588LiteralSourceCanonicalCut input).2.2.2.2).symm.trans
      (input.2.1.initialLinkLabelSet_eq_of_realizes _ (canonicalCut_firstForestRealizes input))

/-- The complete root family agrees, including the original H0. Positive
roots use the actual crossing map; H0 uses full literal forest realization. -/
theorem canonicalCut_roots
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    (equation588LiteralSourceCanonicalCut input).1.roots = input.1.roots := by
  funext index
  by_cases zero : index.1 = 0
  · have same : index = equation588ZeroRootIndex ell := Subtype.ext zero
    rw [same]
    exact canonicalCut_zeroRoot input
  · let piece : PositiveCumulantLayerIndex ell.1 :=
      ⟨index.1, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp index.2).2⟩⟩
    have same : index = equation587CurrentRootIndex piece := Subtype.ext rfl
    rw [same]
    exact equation588LiteralSourceCanonicalCut_currentRoots input piece

/-- The independently constructed canonical forest retains EXACTLY the
original literal unordered pair set, not only its support or cardinality. -/
theorem canonicalCut_forestLabelPairs
    (input : Equation588LiteralForestRepresentativeInput parameters ell H) :
    (equation588LiteralSourceCanonicalCut input).2.1.labelPairs = input.2.1.labelPairs :=
  (equation588LiteralSourceCanonicalCut input).2.2.2.2.symm.trans
    (canonicalCut_firstForestRealizes input)

end
end Boltzmann.HardSphere.Equation588CanonicalCutSourceCoordinates
