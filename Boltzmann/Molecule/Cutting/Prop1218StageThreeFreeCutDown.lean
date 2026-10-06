module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeFreeCutInitial
public import Boltzmann.Molecule.Cutting.Prop122Down

/-!
# Counted native DOWN on the actual SELECT parts

The same canonical source and actual SELECT output supply an admissible
initial state on each part A of the twice-cut incidence. Existing native
DOWN produces a counted execution with empty remainder. Every state
reachable from this initial state retains the structural invariant and
MONO. The initial remaining carrier is A, on the original atom type.

This does not yet transport the execution to an original-state Run or
establish elementary shapes, Four bounds or later-deletion comparisons.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegular

variable {M : RawIncidence}

/-- Execute native counted DOWN on the same actual free-cut SELECT part.
The original geometry and canonical SELECT source produce the initial
invariant and MONO internally; both persist at every reachable state. -/
theorem p1218_selectPart_native_countedRun
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {Y : Finset M.Atom} {G : Finset (Finset M.Atom)} {n : ℕ}
    (output : M.proposition1218StageThreeSelectOutput U Y G n)
    {A : Finset M.Atom} (part : A ∈ G) :
    let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
    let path0 : N0.LinePathWellFormed :=
      generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
    let acyclic0 : N0.ParentAcyclic :=
      generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
    let N1 := generalCutIncidence path0 acyclic0 A
    let st0 : DownState N1 := ⟨A, ∅, ∅⟩
    ∃ (fin : DownState N1) (t f p : ℕ),
      N1.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      (∀ st : DownState N1, N1.DownReaches st0 st →
        N1.DownInvariant st ∧ N1.MonoDownProperty st) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic U.stateᶜ
  let path0 : N0.LinePathWellFormed :=
    generalCutIncidence_linePathWellFormed hpath hacyclic U.stateᶜ
  let acyclic0 : N0.ParentAcyclic :=
    generalCutIncidence_parentAcyclic hpath hacyclic U.stateᶜ
  let N1 := generalCutIncidence path0 acyclic0 A
  let st0 : DownState N1 := ⟨A, ∅, ∅⟩
  have path1 := generalCutIncidence_linePathWellFormed path0 acyclic0 A
  have acyclic1 := generalCutIncidence_parentAcyclic path0 acyclic0 A
  have regular0 := generalCutIncidence_isRegular hpath hacyclic U.stateᶜ hreg
  have regular1 := generalCutIncidence_isRegular path0 acyclic0 A regular0
  have top0 := generalCutIncidence_atomsHaveTwoTopPorts hpath hacyclic U.stateᶜ htop
  have top1 := generalCutIncidence_atomsHaveTwoTopPorts path0 acyclic0 A top0
  have bottom0 := generalCutIncidence_atomsHaveTwoBottomPorts hpath hacyclic U.stateᶜ hbottom
  have bottom1 := generalCutIncidence_atomsHaveTwoBottomPorts path0 acyclic0 A bottom0
  have initial := p1218_selectPart_native_initial hpath hacyclic hreg htop hbottom
    canonical output part
  have invariant : N1.DownInvariant st0 := by
    refine ⟨by simp [st0], Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a anchor
    simp [st0] at anchor
  have mono : N1.MonoDownProperty st0 := by
    constructor
    · intro p member
      simp [st0] at member
    · intro p member kind side fixed
      exact initial.1 p (Finset.mem_sdiff.mp member).1 kind side fixed
  obtain ⟨fin, t, f, p, run, empty⟩ :=
    N1.downExists_countedRun path1 acyclic1 regular1 top1 bottom1 st0 invariant mono
  refine ⟨fin, t, f, p, run, empty, ?_⟩
  intro st reach
  exact N1.monoDownProperty_downReaches path1 acyclic1 regular1 top1 bottom1
    reach invariant mono

end Boltzmann.Molecule.RawIncidence
