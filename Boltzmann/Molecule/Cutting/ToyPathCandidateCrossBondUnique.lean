module

public import Boltzmann.Molecule.Cutting.ToyPathLocalEnds
public import Boltzmann.Molecule.Cutting.ToyPathCompressionEndpoints
public import Boltzmann.HardSphere.Equation588CandidateParentAcyclic
public import Boltzmann.HardSphere.Equation588CandidateSourceAtomDisjointness

/-!
# Original crossing-bond uniqueness of the native path candidate

Every actual parent bond is either a surviving source edge or an original
compression slot. Different endpoint layers exclude the first case.
For compression slots, actual source port projections and original label
matching reduce equality of endpoint atoms to the core end-pair theorem.
The existing maximal-gap uniqueness theorem then identifies the original
compression slots themselves. No rank or cardinality is used to identify
individual bonds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathSequence

open Boltzmann.HardSphere

noncomputable section

variable (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
variable (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
variable (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)

local notation "S" => sequence parameters hL m hcap₁ hcap₂
local notation "M" => candidate parameters hL m hcap₁ hcap₂
local notation "firstPiece" => equation588FirstPositiveLayer (terminalLayer parameters hL)
local notation "lastPiece" => equation587TerminalPositiveLayer (terminalLayer parameters hL)
local notation "lower" => ToyPathLocal.lower m 1 (Finset.Icc 1 (2 * m + 2))
local notation "upper" => ToyPathLocal.upper m 2 {1}

/-- Every actual bond with different endpoint layers is one original
compression slot, with its actual oriented endpoint atoms. -/
theorem candidate_cross_parentVia_compression
    {edge : (M).data.incidence.Edge} {parent child : (M).data.incidence.Atom}
    (hbond : (M).data.incidence.ParentVia edge parent child)
    (hne : (M).data.layers.atomLayer parent ≠ (M).data.layers.atomLayer child) :
    ∃ bond : Equation588GlobalCompressionBond S,
      edge = equation588CandidateRawCompressionBondEdge bond ∧
      parent = equation588CandidateRawCompressionBondParentAtom bond ∧
      child = equation588CandidateRawCompressionBondChildAtom bond := by
  rcases equation588CandidateRaw_parentVia_classification S hbond with
    ⟨source, sourceParent, sourceChild, _he, hp, hc, _hsource⟩ | hcompression
  · apply False.elim
    apply hne
    change (equation588CandidateLayerData S).atomLayer parent =
      (equation588CandidateLayerData S).atomLayer child
    rw [hp, hc]
    change (equation588CandidateLayerData S).atomLayer
      (equation588TaggedAtomEquivIdentity S ⟨source.1.1, sourceParent⟩) =
      (equation588CandidateLayerData S).atomLayer
        (equation588TaggedAtomEquivIdentity S ⟨source.1.1, sourceChild⟩)
    rw [equation588CandidateAtomLayer_tagged, equation588CandidateAtomLayer_tagged]
  · exact hcompression

/-- The actual ordered endpoint-atom pair distinguishes compression slots.
Both source incidences and the same original line-label match are derived
from the existing compression, including its selected port identities. -/
theorem candidate_compression_eq_of_end_atoms (hm : 1 ≤ m)
    (first second : Equation588GlobalCompressionBond S)
    (hparent : equation588CandidateRawCompressionBondParentAtom first =
      equation588CandidateRawCompressionBondParentAtom second)
    (hchild : equation588CandidateRawCompressionBondChildAtom first =
      equation588CandidateRawCompressionBondChildAtom second) : first = second := by
  obtain ⟨l₁, u₁, p₁, q₁, hl₁, _hu₁, _hbpl₁, _hbpu₁, hlabel₁,
      hchild₁, hparent₁, hc₁, hp₁⟩ :=
    candidate_compression_endpoints parameters hL m hcap₁ hcap₂ first
  obtain ⟨l₂, u₂, p₂, q₂, hl₂, _hu₂, _hbpl₂, _hbpu₂, hlabel₂,
      hchild₂, hparent₂, hc₂, hp₂⟩ :=
    candidate_compression_endpoints parameters hL m hcap₁ hcap₂ second
  have hc : (lower).data.incidence.portAtom p₁ = (lower).data.incidence.portAtom p₂ :=
    equation588CandidateRawAtom_injective (sequence := S) firstPiece
      (hc₁.symm.trans (hchild.trans hc₂))
  have hp : (upper).data.incidence.portAtom q₁ = (upper).data.incidence.portAtom q₂ :=
    equation588CandidateRawAtom_injective (sequence := S) lastPiece
      (hp₁.symm.trans (hparent.trans hp₂))
  have hlines := ToyPathLocal.matched_end_pair_unique m hm 1 2
    (Finset.Icc 1 (2 * m + 2)) {1} hlabel₁ hlabel₂
    hchild₁ (hc.symm ▸ hchild₂) hparent₁ (hp.symm ▸ hparent₂)
  apply equation588GlobalCompressionBond_eq_of_lower_line_eq first second
  exact hl₁.trans ((congrArg (fun line =>
    (⟨firstPiece, line⟩ : Equation588TaggedLine S)) hlines.1).trans hl₂.symm)

/-- Any two actual crossing bonds with the same ordered original endpoint
atoms are the same original edge. The layer inequality is the literal
cross-layer condition, and no global forest assumption is imposed. -/
theorem candidate_cross_parentVia_unique (hm : 1 ≤ m)
    (first second : (M).data.incidence.Edge) (parent child : (M).data.incidence.Atom)
    (hfirst : (M).data.incidence.ParentVia first parent child)
    (hsecond : (M).data.incidence.ParentVia second parent child)
    (hne : (M).data.layers.atomLayer parent ≠ (M).data.layers.atomLayer child) :
    first = second := by
  obtain ⟨b₁, he₁, hp₁, hc₁⟩ :=
    candidate_cross_parentVia_compression parameters hL m hcap₁ hcap₂ hfirst hne
  obtain ⟨b₂, he₂, hp₂, hc₂⟩ :=
    candidate_cross_parentVia_compression parameters hL m hcap₁ hcap₂ hsecond hne
  have hbond := candidate_compression_eq_of_end_atoms parameters hL m hcap₁ hcap₂ hm
    b₁ b₂ (hp₁.symm.trans hp₂) (hc₁.symm.trans hc₂)
  exact he₁.trans ((congrArg equation588CandidateRawCompressionBondEdge hbond).trans he₂.symm)

end
end Boltzmann.Molecule.ToyPathSequence
