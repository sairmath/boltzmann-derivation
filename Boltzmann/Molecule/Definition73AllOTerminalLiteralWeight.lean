module

public import Boltzmann.Molecule.Definition73AllOTerminalNormalizationIso
public import Boltzmann.Molecule.Definition73IncidenceIsoEpsilonFactor

/-!
# Actual terminal weights from the same original input

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.11 and 3.22,
printed pages 25--29 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
Definition 8.10 and Proposition 8.13, printed pages 64--73.
Actual incidence/molecule isomorphisms transport complete regular-contact
states and zero-or-Dirac fibers. Proved global confluence CONSTRUCTS the
comparison of two actual complete O-deletion traces; no confluence, measure
identity, endpoint alignment or factor-compatibility premise is supplied.
Original empty/fixed ends, physical labels, real clocks, complete D, minus
shifts and E-star factors remain. This is regular-only all-bottom theory,
not unrestricted Delta, arbitrary fixed-end operators, physical acceptance
or full Proposition 7.5/8.13. Both terminal factors come from the SAME
original admissible value; independently chosen factors need a separate
original-measure almost-everywhere bridge.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory

noncomputable section

variable {source firstTarget secondTarget : MoleculeData} {d : ℕ}
  (first : AllODeletion source firstTarget) (second : AllODeletion source secondTarget)

/-- The two ACTUAL terminal inputs come from the SAME original factor and
density. Their whole bottom weights agree through the CONSTRUCTED terminal
chart; no arbitrary second-factor alignment is assumed. -/
theorem definition73TerminalNormalizationIso_literalBottomWeight
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) first.source_wellFormed labels epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d firstTarget.incidence) :
    definition73LiteralEquation78BottomWeight
        (by simpa only [← second.bounds_eq] using lowest)
        (second.transportNormalizedLineLabeling labels) tau fA
        (second.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)
        ((first.definition73TerminalNormalizationIso second).incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom) =
      definition73LiteralEquation78BottomWeight
        (by simpa only [← first.bounds_eq] using lowest)
        (first.transportNormalizedLineLabeling labels) tau fA
        (first.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor) bottom := by
  obtain ⟨original, rfl⟩ := (first.definition73BottomPhaseMeasurableEquiv d).surjective bottom
  rw [first.definition73TerminalNormalizationIso_bottomPhase second,
    second.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
      lowest labels tau fA epsilon factor,
    first.definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
      lowest labels tau fA epsilon factor]

include first second in
/-- The constructed actual terminal iso preserves the exact E-star
integer-power prefactor, even with fixed ends and without fullness. -/
theorem definition73TerminalNormalizationIso_epsilonFactor
    (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d firstTarget.incidence epsilon =
      definition73AssociatedEpsilonFactor d secondTarget.incidence epsilon :=
  (first.definition73TerminalNormalizationIso second).incidenceIso.definition73AssociatedEpsilonFactor_eq
    d epsilon

end

end Boltzmann.Molecule.AllODeletion
