module

public import Boltzmann.Molecule.Cutting.ToyPathCandidate
public import Boltzmann.Molecule.Cutting.ToyPathLocalIncidence
public import Boltzmann.HardSphere.Equation588CandidateLayerIncidenceEquiv

/-!
# Actual upper-atom absence on the candidate's two retained tail lines

Both lines are the images of the two original upper empty continuations.
The fixed-piece line injection keeps them distinct. Any candidate atom in
the upper layer decodes to an actual upper source atom; the original
incidence equivalence would then place it on an empty source line, which
the explicit native source construction excludes.

This concerns the actual candidate and the unchanged open-closed upper
atom interval. No global physical realization or Proposition 10.4 is
asserted.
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
local notation "terminal" => equation587TerminalPositiveLayer (terminalLayer parameters hL)

/-- The actual first upper empty line, encoded by the existing terminal map. -/
def candidateFirstEmptyLine : (M).data.incidence.Line :=
  equation588PieceLineToCandidateRaw S terminal (ToyPathLocal.firstEmptyLine m 2 {1})

/-- The actual second upper empty line, encoded by that same terminal map. -/
def candidateSecondEmptyLine : (M).data.incidence.Line :=
  equation588PieceLineToCandidateRaw S terminal (ToyPathLocal.secondEmptyLine m 2 {1})

theorem candidateEmptyLines_ne :
    candidateFirstEmptyLine parameters hL m hcap₁ hcap₂ ≠
      candidateSecondEmptyLine parameters hL m hcap₁ hcap₂ := by
  intro heq
  exact ToyPathLocal.emptyLines_ne m 2 {1}
    (equation588PieceLineToCandidateRaw_injective S terminal heq)

private theorem upper_atom_is_terminal
    (atom : (M).data.incidence.Atom)
    (hatom : atom ∈ (M).data.layers.toyUpperAtoms (M).data.layers.bounds.bottom
      (M).data.layers.bounds.top) :
    atom ∈ (equation588CandidateLayerData S).atomsAt
      (equation588CandidatePieceLayer terminal) := by
  have hbounds := ((M).data.layers.mem_toyUpperAtoms _ _ atom).mp hatom
  apply (LayerData.mem_atomsAt _ _ _).mpr
  apply Subtype.ext
  change 1 < ((M).data.layers.atomLayer atom).1 ∧
    ((M).data.layers.atomLayer atom).1 ≤ 2 at hbounds
  change ((M).data.layers.atomLayer atom).1 = 2
  omega

/-- Neither retained continuation line has an atom in the actual upper
interval `(1,2]`, after native equation-(5.88) gluing. -/
theorem candidateEmptyLines_no_upper_atom
    (line : (M).data.incidence.Line)
    (hline : line = candidateFirstEmptyLine parameters hL m hcap₁ hcap₂ ∨
      line = candidateSecondEmptyLine parameters hL m hcap₁ hcap₂)
    (atom : (M).data.incidence.Atom)
    (hatom : atom ∈ (M).data.layers.toyUpperAtoms (M).data.layers.bounds.bottom
      (M).data.layers.bounds.top) :
    ¬ (M).data.incidence.AtomOnLine atom line := by
  have hterminal := upper_atom_is_terminal parameters hL m hcap₁ hcap₂ atom hatom
  obtain ⟨sourceAtom, hsource⟩ :=
    (equation588PieceAtomEquivCandidateAtomsAt S terminal).surjective ⟨atom, hterminal⟩
  have hatomName : equation588CandidateRawAtom terminal sourceAtom = atom :=
    congrArg Subtype.val hsource
  intro hon
  change (equation588CandidateRawIncidence S).AtomOnLine atom line at hon
  rcases hline with rfl | rfl
  · have hlocal := (equation588CandidateRaw_atomOnLine_encoded_iff S terminal
      sourceAtom (ToyPathLocal.firstEmptyLine m 2 {1})).mp
      (by simpa only [candidateFirstEmptyLine, hatomName] using hon)
    exact ToyPathLocal.emptyLines_no_atom m 2 {1} _ (Or.inl rfl) sourceAtom hlocal
  · have hlocal := (equation588CandidateRaw_atomOnLine_encoded_iff S terminal
      sourceAtom (ToyPathLocal.secondEmptyLine m 2 {1})).mp
      (by simpa only [candidateSecondEmptyLine, hatomName] using hon)
    exact ToyPathLocal.emptyLines_no_atom m 2 {1} _ (Or.inr rfl) sourceAtom hlocal

end

end Boltzmann.Molecule.ToyPathSequence
