module

public import Boltzmann.HardSphere.Equation588OriginalFullSourceInjectivity
public import Boltzmann.HardSphere.Equation587OriginalTargetCoverage
public import Boltzmann.Molecule.Cutting.ToyLayerCutStructure

/-!
# Original full source choices correspond to all original full target classes

The no-fixed-end condition is an invariant predicate on the EXISTING target
quotient. Actual cuts of a full target are full, and the already constructed
original-source encoding preserves this through its actual piece maps.
Together with native recovery and rooted section rigidity this proves a
bijection, with coefficient ONE, on precisely the original full domains.
The broader fixed-end carriers are not silently identified with them.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation588OriginalFullSourceEquiv
open Classical Boltzmann.Molecule
open Equation587OriginalRecursiveChoices Equation587OriginalRecursiveRealization
open Equation587OriginalSequenceSections Equation587OriginalSequenceEncoding
open Equation587OriginalGluedNaturality Equation587OriginalTargetCoverage
open Equation588OriginalFullSourceInjectivity
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {H : Finset ℕ}

/-- Fullness on the original exact-F root fiber. This is a predicate on
the existing quotient, transported by complete molecule isomorphisms. -/
def targetIsFull (target : Proposition325SourceExactFRootFiber parameters ell H) : Prop :=
  Quotient.lift (fun representative :
      {M : LabeledMolecule // MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M} =>
        representative.1.data.IsFull)
    (by rintro first second ⟨iso⟩; exact propext iso.dataIso.isFull_iff.symm) target.1

variable (selectors : Sections parameters)

/-- The original encoding and section change keep every actual input
piece full; no existence of a full preimage is assumed. -/
theorem ofInput_full (input : Equation588LiteralForestRepresentativeInput parameters ell H)
    (full : ∀ piece, (input.1.pieces piece).1.data.IsFull) :
    ∀ piece, ((sequence selectors (ofInput selectors input)).pieces piece).1.data.IsFull := by
  intro piece
  have original : ((sequence (sequenceSections input.1)
      (sourceChoice input.1 input.2.1 input.2.2.2.2)).pieces piece).1.data.IsFull := by
    rw [sequence_sourceChoice]
    exact full piece
  exact ((coherentIso (sequenceSections input.1) selectors
    (sourceChoice input.1 input.2.1 input.2.2.2.2)).pieceIso piece).isFull_iff.mpr original

/-- Actual native cuts of a full target and their original-source encoding
provide a full source, retaining all original classes and boundary sets. -/
theorem ofMolecule_full (M : LabeledMolecule)
    (representative : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
    (full : M.data.IsFull) :
    ∀ piece, ((sequence selectors (ofMolecule selectors M representative)).pieces piece).1.data.IsFull := by
  apply ofInput_full selectors (layerCutLiteralForestRepresentativeInput parameters ell M representative)
  intro piece
  exact M.data.toy_layerCut_isFull M.wellFormed full
    (layerCutSourcePhysicalLayer parameters ell M representative piece)

variable (terminalCap : H.card ≤ parameters.A ell.1)

/-- The existing original gluing map takes full selected pieces to a full
original target class; terminal anchoring changes no endpoint forms. -/
theorem glued_target_full (choice : SourceChoice selectors ell.1 H)
    (full : ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull) :
    targetIsFull (glued selectors terminalCap choice) := by
  rw [← consumedFreeInput_glued selectors terminalCap choice full]
  exact Section5Equation588.candidate_isFull (sequence selectors choice) full

/-- Every full original target has EXACTLY ONE full original source choice
for the specified representative sections. Existence comes from actual
cuts; uniqueness recovers every original class, selected subset and forest. -/
theorem fullTarget_unique_source (target : Proposition325SourceExactFRootFiber parameters ell H)
    (full : targetIsFull target) :
    ∃! choice : {choice : SourceChoice selectors ell.1 H //
        ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull},
      glued selectors terminalCap choice.1 = target := by
  rcases target with ⟨moleculeClass, roots⟩
  induction moleculeClass using Quotient.inductionOn with
  | h representative =>
    rcases representative with ⟨M, qualifying⟩
    change M.labels.rootLabelSet M.data.layers = H at roots
    change M.data.IsFull at full
    subst H
    let chosen := ofMolecule selectors M qualifying
    have chosenFull := ofMolecule_full selectors M qualifying full
    refine ⟨⟨chosen, chosenFull⟩, glued_ofMolecule selectors M qualifying terminalCap, ?_⟩
    intro other same
    apply Subtype.ext
    exact glued_injective_of_full selectors terminalCap other.1 chosen other.2 chosenFull
      (same.trans (glued_ofMolecule selectors M qualifying terminalCap).symm)

/-- A bijection of the original full subtypes, without a new equivalence
relation or a chosen multiplicity. Its forward map is the actual existing
gluing map; the inverse is justified by actual full cut coverage. -/
def fullSourceEquivTarget :
    {choice : SourceChoice selectors ell.1 H //
        ∀ piece, ((sequence selectors choice).pieces piece).1.data.IsFull} ≃
      {target : Proposition325SourceExactFRootFiber parameters ell H // targetIsFull target} :=
  Equiv.ofBijective
    (fun choice => ⟨glued selectors terminalCap choice.1,
      glued_target_full selectors terminalCap choice.1 choice.2⟩)
    ⟨by
      intro first second same
      exact Subtype.ext (glued_injective_of_full selectors terminalCap first.1 second.1
        first.2 second.2 (congrArg Subtype.val same)),
     by
      intro target
      obtain ⟨choice, same, _unique⟩ := fullTarget_unique_source selectors terminalCap target.1 target.2
      exact ⟨choice, Subtype.ext same⟩⟩

end
end Boltzmann.HardSphere.Equation588OriginalFullSourceEquiv
