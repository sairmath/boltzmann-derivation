module

public import Boltzmann.HardSphere.Definition514MarkedPenroseSummandNaturality

/-!
# Label-preserving marked isomorphisms are order preserving

Locked source: arXiv:2408.07818v3, Definition 5.7(2c) and equation (5.15),
printed page 41; Part 2 of the proof of Proposition 5.16, printed page 52.

The component identifications of the equation-(5.61) reconstruction
(`retainedIso`, `singleIso`) are Definition-3.3 isomorphisms that preserve
every particle label.  Equation (5.15) is stated for order-preserving
non-root relabelings, and a relabeling that preserves every label preserves
every order.  This file records that step, so the (5.42) weight naturality
`markedEquation542PenroseWeight_natural` applies to label-preserving marked
isomorphisms with no further premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- A marked isomorphism preserves every label. -/
def Definition514MarkedExactFAtRootIso.LabelPreserving
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) : Prop :=
  ∀ line, target.molecule.1.labels (iso.moleculeIso.dataIso.incidenceIso.lineEquiv line) =
    source.molecule.1.labels line

/-- A label-preserving marked isomorphism is order preserving within every
component. -/
def Definition514MarkedExactFAtRootIso.toOrderPreserving
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (hlabels : iso.LabelPreserving) :
    Definition514MarkedOrderPreservingIso source target where
  markedIso := iso
  order_within_component first second _ hlt := by
    rw [hlabels first, hlabels second]
    exact hlt

/-- The (5.42) weight is invariant under a label-preserving marked
isomorphism, from equation (5.15) alone. -/
theorem Definition514MarkedExactFAtRootIso.markedEquation542PenroseWeight_eq
    {d : ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target)
    (hlabels : iso.LabelPreserving)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable penrose source fA EH)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542PenroseWeight penrose target epsilon fA
        ((iso.toOrderPreserving hlabels).pullbackCumulant d EH)
        ((iso.toOrderPreserving hlabels).markedEquation542Integrable_natural equation515 fA EH
          sourceIntegrable)
        z =
      definition514MarkedEquation542PenroseWeight penrose source epsilon fA EH
        sourceIntegrable z :=
  (iso.toOrderPreserving hlabels).markedEquation542PenroseWeight_natural equation515 epsilon fA
    EH sourceIntegrable z

end

end Boltzmann.HardSphere
