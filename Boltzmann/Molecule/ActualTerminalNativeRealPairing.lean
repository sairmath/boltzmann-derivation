module

public import Boltzmann.Molecule.ActualTerminalNativeRootRecovery
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Real complete-continuation transport for the actual terminal vector law

The canonical common-scale limit has REAL compact-test pairings. This
supplies the real version of the existing local native root/clock change
of variables, retaining the entire continuation and its original family.
It adds no L1, source or copied-anchor premise. Measurability of the real
test is used only by the total Bochner integral's map theorem; the actual
profile consumer must supply that property for its unchanged integrand.
This is one finite substitution, not the full terminal native iteration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNativeRealPairing

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalOwnedChain ActualTerminalRootGrouping
open ActualTerminalNativeVectorLaw ActualTerminalOrderedSource
open ActualTerminalNativeRootRecovery

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)

/-- The complete block-family continuation may itself already contain later
integrations. Its dependence is retained before the local native substitution. -/
theorem integral_update_native
    (input : ∀ place : TerminalComponent tree, TerminalBlock tree d place)
    (Q : (∀ place : TerminalComponent tree, TerminalBlock tree d place) → ℝ)
    (hQ : Measurable Q) :
    (∫ block, Q (Function.update input terminal block)
      ∂terminalMeasure tree d terminal) =
      ∫ native,
        Q (Function.update input terminal
          (rootRecover tree terminal d native.1, native.2))
        ∂(vectorMeasure tree terminal d
            (fun edgeClass => (input (classOwner tree edgeClass.val)).1.2
              ⟨edgeClass.val, rfl⟩)).prod
          (volume : Measure (Definition73RealAtomTimes (terminalData tree terminal).incidence)) := by
  classical
  let earlier : EarlierClass tree terminal → PhasePoint d :=
    fun edgeClass => (input (classOwner tree edgeClass.val)).1.2 ⟨edgeClass.val, rfl⟩
  have testMeasurable : Measurable (fun block : TerminalBlock tree d terminal =>
      Q (Function.update input terminal block)) := hQ.comp (measurable_update input)
  rw [← (measurePreserving_rootClockRecover tree terminal d earlier).map_eq]
  exact integral_map
    (measurePreserving_rootClockRecover tree terminal d earlier).measurable.aemeasurable
    testMeasurable.aestronglyMeasurable

/-- Exact real change of variables for the SAME complete original source
test, without discarding dependence on other blocks or copied roots. -/
theorem integral_complete_source_native
    (input : ∀ place : TerminalComponent tree, TerminalBlock tree d place)
    (Q : SourceVariables tree d → ℝ) (hQ : Measurable Q) :
    (∫ block, Q (sourceReader tree d (Function.update input terminal block))
      ∂terminalMeasure tree d terminal) =
      ∫ native,
        Q (sourceReader tree d (Function.update input terminal
          (rootRecover tree terminal d native.1, native.2)))
        ∂(vectorMeasure tree terminal d
            (fun edgeClass => (input (classOwner tree edgeClass.val)).1.2
              ⟨edgeClass.val, rfl⟩)).prod
          (volume : Measure (Definition73RealAtomTimes (terminalData tree terminal).incidence)) := by
  exact integral_update_native tree terminal d input
    (fun blocks => Q (sourceReader tree d blocks))
    (hQ.comp (measurePreserving_sourceReader tree d).measurable)

end
end Boltzmann.Molecule.ActualTerminalNativeRealPairing
