module

public import Boltzmann.Molecule.Cutting.ToyCutMainRemainder
public import Boltzmann.Molecule.Cutting.ToyLayerFSource
public import Boltzmann.Molecule.Cutting.ToyCutLinkPartition

/-!
# Exact source inputs exclude empty edges and links throughout actual cuts

The original `ExactIsFRepresentative` and empty canonical initial-link
label set are explicit inputs. Existing source theorems give no original
empty edges and zero links; the actual macro-first execution preserves
both. A complete supplied original run consequently has no complete
component in its actual final remainder. No general Proposition 10.4
statement, shape count, or goodness hypothesis is proved or substituted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

noncomputable section

variable (M : LabeledMolecule) {parameters : MoleculeData.Definition320Parameters}

/-- Every emitted molecule and the final remainder of the original-input
actual execution have no empty edges and zero links. The source facts are
derived from the displayed exact F and empty H0 hypotheses. -/
theorem toyCutMainActions_source_emptyLinks
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅) (hC : M.data.IsCMolecule)
    (ops : List (RawIncidence.ToyMainAction M.data.incidence)) :
    let actual := M.data.incidence.toyCutMainActions hC Finset.univ M.data M.wellFormed
      M.data.incidence.toyCutInitialStateMap ops
    (∀ output ∈ actual.outputs,
      output.incidence.emptyEndEdges = ∅ ∧ output.incidence.linkCount = 0) ∧
      actual.remainder.incidence.emptyEndEdges = ∅ ∧
      actual.remainder.incidence.linkCount = 0 := by
  have hempty := M.data.incidence.toyCutMainActions_emptyEndEdges hC Finset.univ
    M.data M.wellFormed M.data.incidence.toyCutInitialStateMap ops
    (M.toy_emptyEndEdges_eq_empty_of_exactF hF hH0)
  have hlinks := M.data.incidence.toyCutMainActions_linkCount hC Finset.univ
    M.data M.wellFormed M.data.incidence.toyCutInitialStateMap ops
    (M.toy_linkCount_zero_of_empty_initialLinkLabelSet hH0)
  exact ⟨fun output member => ⟨hempty.1 output member, hlinks.1 output member⟩,
    hempty.2, hlinks.2⟩

/-- The same complete legal original run has no component in its actual
terminal remainder. No independent no-empty-output certificate is assumed;
the original no-empty fact comes from exact F and empty canonical H0. -/
theorem toyCutMainActions_source_remainder_empty
    (hF : MoleculeData.ExactIsFRepresentative parameters M)
    (hH0 : initialLinkLabelSet M = ∅) (hC : M.data.IsCMolecule)
    {kind : RawIncidence.ToyMainKind} {U D X : Finset M.data.incidence.Atom}
    {fin : RawIncidence.ToyMainState M.data.incidence}
    {steps : List (RawIncidence.ToyMainState M.data.incidence ×
      RawIncidence.ToyMainAction M.data.incidence)}
    (run : M.data.incidence.ToyMainRun kind U D X
      M.data.incidence.toyMainInitial steps fin)
    (hfin : fin.up.remaining = ∅) :
    let actual := M.data.incidence.toyCutMainActions hC Finset.univ M.data M.wellFormed
      M.data.incidence.toyCutInitialStateMap (steps.map Prod.snd)
    IsEmpty actual.remainder.incidence.MoleculeComponent ∧
      Nat.card actual.remainder.incidence.MoleculeComponent = 0 :=
  M.data.toyCutInitialMainActions_remainder_empty M.wellFormed hC run hfin
    (M.toy_emptyEndEdges_eq_empty_of_exactF hF hH0)

end
end Boltzmann.Molecule.LabeledMolecule
