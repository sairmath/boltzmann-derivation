module

public import Boltzmann.Molecule.Cutting.ToyModelIILower
public import Boltzmann.Molecule.Cutting.ToyThreeCompIteration

/-!
# Section 11: the two actual output carriers of Model II

Lower outputs retain the realized free-piece state and atom identities;
upper outputs retain the original 3COMPUP state and atom identities. The
ordered sum records the lower DOWN phase before the upper 3COMPUP phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A recorded Model-II output retains the actual state of its source phase. -/
abbrev ToyModelIIOutput (M : RawIncidence) (D : Finset M.Atom) :=
  Sum ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom)
    (ToyThreeCompState M × Finset M.Atom)

/-- The chronological source phase order of Proposition 11.19. -/
def toyModelIIOutputs (M : RawIncidence) (D : Finset M.Atom)
    (lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom))
    (upper : List (ToyThreeCompState M × Finset M.Atom)) : List (M.ToyModelIIOutput D) :=
  lower.map Sum.inl ++ upper.map Sum.inr

/-- Original atom identities of an output, using the actual free-piece equivalence. -/
noncomputable def toyModelIIOutputAtoms (M : RawIncidence) (D : Finset M.Atom) :
    M.ToyModelIIOutput D → Finset M.Atom
  | .inl entry => entry.2.image (fun a => ((M.toyFreeAtomEquiv D) a).1)
  | .inr entry => entry.2

/-- Elementarity is checked in the literal state of the output's phase. -/
def toyModelIIOutputElementary (M : RawIncidence) (D : Finset M.Atom) :
    M.ToyModelIIOutput D → Prop
  | .inl entry => (M.toyFreePiece D).PieceIsElementary entry.1.remaining entry.2
  | .inr entry => M.PieceIsElementary entry.1.up.remaining entry.2

/-- The `{4}` predicate dispatches to the existing predicate on the exact phase state. -/
def toyModelIIOutputFour (M : RawIncidence) (D : Finset M.Atom) :
    M.ToyModelIIOutput D → Prop
  | .inl entry => (M.toyFreePiece D).PieceIsFour entry.1.remaining entry.2
  | .inr entry => M.PieceIsFour entry.1.up.remaining entry.2

/-- The `{33}` predicate dispatches to the existing predicate on the exact phase state. -/
def toyModelIIOutputThirtyThree (M : RawIncidence) (D : Finset M.Atom) :
    M.ToyModelIIOutput D → Prop
  | .inl entry => (M.toyFreePiece D).PieceIsThirtyThree entry.1.remaining entry.2
  | .inr entry => M.PieceIsThirtyThree entry.1.up.remaining entry.2

/-- A lower output contains the displayed original lower atom exactly when
its inverse under the actual free-piece equivalence is cut. -/
theorem toyModelIIOutput_lower_mem (M : RawIncidence) (D : Finset M.Atom)
    (entry : (M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom)
    (d : ↥D) :
    d.1 ∈ M.toyModelIIOutputAtoms D (.inl entry) ↔
      (M.toyFreeAtomEquiv D).symm d ∈ entry.2 := by
  classical
  change d.1 ∈ entry.2.image (fun a => ((M.toyFreeAtomEquiv D) a).1) ↔ _
  constructor
  · rintro h
    obtain ⟨a, ha, had⟩ := Finset.mem_image.mp h
    have heq : (M.toyFreeAtomEquiv D) a = d := Subtype.ext had
    have hae : a = (M.toyFreeAtomEquiv D).symm d := ((M.toyFreeAtomEquiv D).symm_apply_eq.mpr heq.symm).symm
    exact hae ▸ ha
  · intro hd
    exact Finset.mem_image.mpr ⟨(M.toyFreeAtomEquiv D).symm d, hd, by simp⟩

/-- Lower outputs contain only lower atoms on their original identities. -/
theorem toyModelIIOutput_lower_subset (M : RawIncidence) (D : Finset M.Atom)
    (entry : (M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom) :
    M.toyModelIIOutputAtoms D (.inl entry) ⊆ D := by
  intro n hn
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
  exact ((M.toyFreeAtomEquiv D) a).2

/-- Pointwise atom accounting along an actual upper trace. -/
theorem ToyThreeCompRun.atom_count (M : RawIncidence)
    {st fin : ToyThreeCompState M} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun st steps fin) (hfocus : st.up.focus ⊆ st.up.remaining)
    (n : M.Atom) :
    M.toyUpCount (fun _ cut => n ∈ cut) (steps.map fun e => (e.1.up, e.2)) +
      (if n ∈ fin.up.remaining then 1 else 0) = if n ∈ st.up.remaining then 1 else 0 := by
  induction hrun with
  | nil => simp only [List.map_nil, toyUpCount_nil, Nat.zero_add]
  | @cons st mid fin cut steps hs _ ih =>
      have hi := ih (hs.focus_subset hfocus)
      have hcut := hs.atoms_subset hfocus
      rw [List.map_cons, M.toyUpCount_cons, hs.remaining_eq] at *
      by_cases hc : n ∈ cut
      · have hn := hcut hc
        simp only [hc, hn, Finset.mem_sdiff, not_true_eq_false, and_false,
          ite_true, ite_false] at *
        omega
      · by_cases hn : n ∈ st.up.remaining <;>
          simp only [hc, hn, Finset.mem_sdiff, true_and, false_and, not_false_eq_true,
            ite_true, ite_false, Nat.add_zero] at * <;> omega

/-- A completed upper trace cuts each source atom once and all other atoms zero times. -/
theorem ToyThreeCompRun.atom_count_complete (M : RawIncidence)
    {S : Finset M.Atom} {steps : List (ToyThreeCompState M × Finset M.Atom)}
    (hrun : M.ToyThreeCompRun (M.toyThreeCompInitial S) steps (M.toyThreeCompInitial ∅))
    (n : M.Atom) :
    M.toyUpCount (fun _ cut => n ∈ cut) (steps.map fun e => (e.1.up, e.2)) =
      if n ∈ S then 1 else 0 := by
  have h := hrun.atom_count M (Finset.empty_subset _) n
  by_cases hn : n ∈ S <;> simp [toyThreeCompInitial, hn] at h ⊢ <;> exact h

end Boltzmann.Molecule.RawIncidence
