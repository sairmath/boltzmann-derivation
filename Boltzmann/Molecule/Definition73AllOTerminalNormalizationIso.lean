module

public import Boltzmann.Molecule.Definition73MoleculeIsoInitialLinkFactor
public import Boltzmann.Molecule.Definition73AllODeletionLiteralBottomWeight
public import Boltzmann.Molecule.ODeletionGlobalConfluence

/-!
# Constructed all-O terminal isomorphism and original line coherence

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

variable {source firstTarget secondTarget : MoleculeData}
  (first : AllODeletion source firstTarget) (second : AllODeletion source secondTarget)

/-- Construct the terminal structure isomorphism from the proved global
confluence theorem and the two ACTUAL complete deletion traces. -/
def definition73TerminalNormalizationIso : MoleculeDataIso firstTarget secondTarget :=
  (Classical.choice (allODeletionIsoNormalFormCriterion_proved
    (MoleculeDataIso.refl source) first second)).targetIso

/-- The constructed isomorphism retains each original physical line. -/
theorem definition73TerminalNormalizationIso_line
    (line : source.incidence.Line) :
    (first.definition73TerminalNormalizationIso second).incidenceIso.lineEquiv
        (first.lineEquiv line) = second.lineEquiv line := by
  exact (Classical.choice (allODeletionIsoNormalFormCriterion_proved
    (MoleculeDataIso.refl source) first second)).lineEquiv_map line

/-- Unique actual bottom ends give the complete endpoint square, including
empty ends. No bottom-map alignment is supplied as a premise. -/
theorem definition73TerminalNormalizationIso_bottomEnd
    (edge : source.incidence.BottomEnd) :
    (first.definition73TerminalNormalizationIso second).incidenceIso.bottomEndEquiv
        (first.bottomEndEquiv edge) = second.bottomEndEquiv edge := by
  let iso := first.definition73TerminalNormalizationIso second
  let ends := second.target_wellFormed.lineEndWellFormed
  have owners : secondTarget.incidence.lineOfEdge
      (iso.incidenceIso.bottomEndEquiv (first.bottomEndEquiv edge)).1 =
        secondTarget.incidence.lineOfEdge (second.bottomEndEquiv edge).1 := by
    rw [RawIncidenceIso.coe_bottomEndEquiv, iso.incidenceIso.lineOfEdge_map,
      first.bottomEndEquiv_lineOfEdge, second.bottomEndEquiv_lineOfEdge]
    exact first.definition73TerminalNormalizationIso_line second _
  calc
    _ = ends.bottomEndOf (secondTarget.incidence.lineOfEdge
        (iso.incidenceIso.bottomEndEquiv (first.bottomEndEquiv edge)).1) :=
      (ends.bottomEndOf_lineOfEdge _).symm
    _ = ends.bottomEndOf (secondTarget.incidence.lineOfEdge (second.bottomEndEquiv edge).1) :=
      congrArg ends.bottomEndOf owners
    _ = _ := ends.bottomEndOf_lineOfEdge _

/-- The terminal physical labels agree through the constructed iso and
literal count casts. No independent relabeling hypothesis is needed. -/
theorem definition73TerminalNormalizationIso_labels
    (labels : NormalizedLineLabeling source.incidence) :
    (first.definition73TerminalNormalizationIso second).definition73TransportNormalizedLineLabeling
        (first.transportNormalizedLineLabeling labels) =
      second.transportNormalizedLineLabeling labels := by
  let iso := first.definition73TerminalNormalizationIso second
  apply Equiv.ext
  intro line
  obtain ⟨original, rfl⟩ := second.lineEquiv.surjective line
  calc
    _ = iso.definition73TransportNormalizedLineLabeling
        (first.transportNormalizedLineLabeling labels)
        (iso.incidenceIso.lineEquiv (first.lineEquiv original)) :=
      congrArg (iso.definition73TransportNormalizedLineLabeling
        (first.transportNormalizedLineLabeling labels))
        (first.definition73TerminalNormalizationIso_line second original).symm
    _ = finCongr iso.definition73LineCount_eq
        (first.transportNormalizedLineLabeling labels (first.lineEquiv original)) :=
      iso.definition73TransportNormalizedLineLabeling_apply _ _
    _ = finCongr iso.definition73LineCount_eq (finCongr first.lineCount_eq (labels original)) := by
      rw [first.transportNormalizedLineLabeling_apply]
    _ = finCongr second.lineCount_eq (labels original) := by
      apply Fin.ext
      rfl
    _ = _ := (second.transportNormalizedLineLabeling_apply labels original).symm

/-- The actual bottom-coordinate charts commute on EVERY original tuple,
not only on regular inputs or after integration. -/
theorem definition73TerminalNormalizationIso_bottomPhase {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    (first.definition73TerminalNormalizationIso second).incidenceIso.definition73BottomPhaseMeasurableEquiv d
        (first.definition73BottomPhaseMeasurableEquiv d bottom) =
      second.definition73BottomPhaseMeasurableEquiv d bottom := by
  let iso := first.definition73TerminalNormalizationIso second
  funext edge
  obtain ⟨original, rfl⟩ := second.bottomEndEquiv.surjective edge
  calc
    _ = iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d
        (first.definition73BottomPhaseMeasurableEquiv d bottom)
        (iso.incidenceIso.bottomEndEquiv (first.bottomEndEquiv original)) :=
      congrArg (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d
        (first.definition73BottomPhaseMeasurableEquiv d bottom))
        (first.definition73TerminalNormalizationIso_bottomEnd second original).symm
    _ = first.definition73BottomPhaseMeasurableEquiv d bottom (first.bottomEndEquiv original) :=
      MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : secondTarget.incidence.BottomEnd => Boltzmann.PhasePoint d)
        iso.incidenceIso.bottomEndEquiv (first.definition73BottomPhaseMeasurableEquiv d bottom)
        (first.bottomEndEquiv original)
    _ = bottom original := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : firstTarget.incidence.BottomEnd => Boltzmann.PhasePoint d)
      first.bottomEndEquiv bottom original
    _ = _ := (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : secondTarget.incidence.BottomEnd => Boltzmann.PhasePoint d)
      second.bottomEndEquiv bottom original).symm

end

end Boltzmann.Molecule.AllODeletion
