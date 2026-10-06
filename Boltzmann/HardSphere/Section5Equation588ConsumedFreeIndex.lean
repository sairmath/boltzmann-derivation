module

public import Boltzmann.HardSphere.Section5Equation588CoherentInterfaces
public import Boltzmann.HardSphere.LayerCutConsumedEndsFree
public import Boltzmann.HardSphere.LayerCutCandidateIsomorphism

/-!
# The reversible native source domain over the ORIGINAL exact-F root fiber

Source: Definition 3.20(1), pages 31--32, and (5.87)--(5.88), pages 57--58,
arXiv:2408.07818v3. All original numerical caps, layer carriers and initial
forest clauses are retained. No blanket fullness convention is imposed on
the original exact-F target. The source requires precisely that consumed
ends are free; genuine cuts of every original exact-F molecule satisfy
this condition by the existing native crossing-bond theorem. There is no
required-label kernel, inherited-label kernel or source-image premise.
The literal weighted summation domain is not identified here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5Equation588

open Boltzmann.Molecule
noncomputable section

/-- The native pregluing domain with its EXACT reversible-end condition:
the original numerical caps and original first-piece forest. There is no
required-label/inherited-label kernel and no target-image qualification. -/
structure ConsumedFreeIndex (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ)
    extends Equation588ExactRegularPregluingData parameters ell H where
  consumedFree : ∀ piece : PositiveCumulantLayerIndex ell.1,
    ∀ edge : (pieces piece).1.data.incidence.Edge,
      Equation588TaggedEdgeConsumed
        (sequence := toEquation587ExactRegularRepresentativeSequence) ⟨piece, edge⟩ →
      (pieces piece).1.data.incidence.edgeForm edge = .nonemptyEnd .free
  rootCaps : ∀ piece : PositiveCumulantLayerIndex ell.1,
    (roots (equation587CurrentRootIndex piece)).card ≤ parameters.A piece.1
  initialForest : (pieces (equation588FirstPositiveLayer ell)).1.data.BottomInitialLinkGraphIsForest
    (pieces (equation588FirstPositiveLayer ell)).1.wellFormed

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

namespace ConsumedFreeIndex

abbrev sequence (input : ConsumedFreeIndex parameters ell H) :=
  input.toEquation587ExactRegularRepresentativeSequence

/-- The native kernel-free candidate satisfies every original exact-F clause. -/
theorem candidate_qualifies (input : ConsumedFreeIndex parameters ell H) :
    MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) (candidate input.sequence) :=
  candidate_exactF input.toEquation588ExactRegularPregluingData input.rootCaps input.initialForest

/-- The actual kernel-free forward map into the original literal-H fiber
of the ORIGINAL Definition-3.20 classes. -/
def toRootFiber (input : ConsumedFreeIndex parameters ell H) : Proposition325SourceExactFRootFiber parameters ell H :=
  ⟨Quotient.mk _ ⟨candidate input.sequence, input.candidate_qualifies⟩,
    candidate_rootLabelSet input.sequence⟩

/-- The coherent source quotient is defined by actual piece isomorphisms
and interface squares, not by equality of forward images. -/
def setoid : Setoid (ConsumedFreeIndex parameters ell H) :=
  Setoid.comap ConsumedFreeIndex.sequence coherentSetoid

/-- The concrete source-class domain of the native consumed-free correspondence. -/
abbrev Class (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) :=
  Quotient (setoid (parameters := parameters) (ell := ell) (H := H))

/-- Coherent representative changes preserve the original fixed-root output.
The proof uses the actual native induced molecule isomorphism. -/
theorem toRootFiber_eq_of_coherent {source target : ConsumedFreeIndex parameters ell H}
    (iso : CoherentIso source.sequence target.sequence) :
    source.toRootFiber = target.toRootFiber := by
  apply Subtype.ext
  exact Quotient.sound ⟨iso.candidateIso⟩

/-- The forward map genuinely descends to the coherent source classes. -/
def classToRootFiber : Class parameters ell H → Proposition325SourceExactFRootFiber parameters ell H :=
  Quotient.lift toRootFiber (fun _ _ ⟨iso⟩ => toRootFiber_eq_of_coherent iso)

/-- The source-class forward map uses the same concrete candidate. -/
theorem classToRootFiber_mk (input : ConsumedFreeIndex parameters ell H) :
    classToRootFiber (Quotient.mk _ input) = input.toRootFiber := rfl

/-- Actual native cuts construct a source object with every field derived
from the supplied original molecule. -/
def ofMolecule (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    ConsumedFreeIndex parameters ell (M.labels.rootLabelSet M.data.layers) where
  toEquation588ExactRegularPregluingData :=
    layerCutExactRegularPregluingData parameters ell M representative
  consumedFree := layerCutExactRegularSequence_consumedEndsFree parameters ell M representative
  rootCaps := ((equation588Candidate_exactIsFRepresentative_iff
    (layerCutExactRegularPregluingData parameters ell M representative)
    (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)).mp
      (layerCutCandidate_exactIsFRepresentative parameters ell M representative)).1
  initialForest := ((equation588Candidate_exactIsFRepresentative_iff
    (layerCutExactRegularPregluingData parameters ell M representative)
    (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)).mp
      (layerCutCandidate_exactIsFRepresentative parameters ell M representative)).2.1

/-- Kernel-free reassembly of actual cuts is isomorphic to the original
molecule. The old kernel is derived for these cuts, never assumed. -/
def ofMoleculeCandidateIso (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    LabeledMoleculeIso (candidate (ofMolecule M representative).sequence) M :=
  (candidateIsoOfInheritedKernel
    (layerCutExactRegularSequence parameters ell M representative)
    (layerCutExactRegularSequence_inheritedLabelKernelExact parameters ell M representative)).trans
      (layerCutCandidateLabeledMoleculeIso parameters ell M representative)

theorem ofMolecule_toRootFiber (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    (ofMolecule M representative).toRootFiber =
      (⟨Quotient.mk _ ⟨M, representative⟩, rfl⟩ :
        Proposition325SourceExactFRootFiber parameters ell (M.labels.rootLabelSet M.data.layers)) := by
  apply Subtype.ext
  exact Quotient.sound ⟨ofMoleculeCandidateIso M representative⟩

/-- Every genuine original fixed-root class has an actual coherent source
class. This is kernel-free class-level surjectivity, not yet injectivity
or the weighted summation identity. -/
theorem classToRootFiber_surjective :
    Function.Surjective (classToRootFiber (parameters := parameters) (ell := ell) (H := H)) := by
  rintro ⟨moleculeClass, roots⟩
  induction moleculeClass using Quotient.inductionOn with
  | h representative =>
      rcases representative with ⟨M, qualifying⟩
      change M.labels.rootLabelSet M.data.layers = H at roots
      subst H
      exact ⟨Quotient.mk _ (ofMolecule M qualifying), ofMolecule_toRootFiber M qualifying⟩

end ConsumedFreeIndex
end
end Boltzmann.HardSphere.Section5Equation588
