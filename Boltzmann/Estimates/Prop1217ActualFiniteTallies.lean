module

public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory
public import Mathlib.Data.Fintype.List

/-!
# A genuine finite family of actual elementary cuttings

Every original tally is determined by its start set and its actual step
list. The existing run theorem proves that list has no repeated steps.
Since atom sets are finite, this gives a finite enumeration of the SAME
tally type, without replacing its physical history or assuming a finite
family that already contains a desired gain witness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private def tallyCode (M : RawIncidence) (T : M.proposition1217Tally) :
    Finset M.Atom × {steps : List (Finset M.Atom × Finset M.Atom) // steps.Nodup} :=
  ⟨T.start, T.steps, T.toproposition1217Run.steps_nodup⟩

private theorem tallyCode_injective (M : RawIncidence) : Function.Injective (tallyCode M) := by
  intro first second same
  rcases first with ⟨⟨firstStart, firstSteps, firstSub, firstElementary, firstChain, firstHead⟩, firstComplete⟩
  rcases second with ⟨⟨secondStart, secondSteps, secondSub, secondElementary, secondChain, secondHead⟩, secondComplete⟩
  have starts : firstStart = secondStart := congrArg Prod.fst same
  have steps : firstSteps = secondSteps := congrArg (fun code => code.2.val) same
  cases starts
  cases steps
  rfl

/-- Finiteness is derived from the original actual run laws. -/
noncomputable abbrev q1217ActualTallyFintype (M : RawIncidence) : Fintype M.proposition1217Tally :=
  Fintype.ofInjective (tallyCode M) (tallyCode_injective M)

/-- The finite candidate family consists of actual complete elementary
tallies themselves, retaining all of their original chronological data. -/
noncomputable def q1217ActualTallyFamily (M : RawIncidence) : Finset M.proposition1217Tally :=
  @Finset.univ M.proposition1217Tally (q1217ActualTallyFintype M)

/-- Every source-constructed actual tally belongs to this fixed family;
the family does not depend on a physical configuration or target gain. -/
theorem q1217_actual_tally_mem_family (M : RawIncidence) (T : M.proposition1217Tally) :
    T ∈ q1217ActualTallyFamily M := by
  letI := q1217ActualTallyFintype M
  exact Finset.mem_univ T

end Boltzmann.HardSphere
