module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport
public import Boltzmann.Estimates.Section92ThirtyThreeBAnalysisDispatch
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBRestriction

/-!
# (9.23) on the goodness restriction from no weak degeneracy on the lower carrier

Locked arXiv:2408.07818v3, Proposition 9.3(2) with its Case 3 and the lower
gaps (9.23) (printed pp. 78–82), Definition 12.16 and Proposition 12.17
(printed p. 150), and Proposition 12.18, MAINUD Stage 4 with its use in
Stage 6 (printed p. 169: the `{33B}` pieces lie in `M_D`, which has no weakly
degenerate atom or atom pair).

`LowerNoWeakExport output` (defined, alone, in
`MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport`) is the export
proposed for GAIN's qualified Proposition 9.7 output: for every leaf of the
word, every `{33B}` component `X` of the leaf output and every state of GAIN's
goodness restriction of that leaf (`(goodnessContext input word leaf).restriction`,
the set on which `Output.classified` is stated), a carrier `L ⊇ X.atoms` and
splitting data `D` on the leaf target read from that state (`D.eps = ε`,
`D.v e` the velocity of the edge `e`, `D.t` the clocks) with no weakly
degenerate atom or atom pair in `L` (Definition 12.16:
`definition1216WeakDegeneracyCount D L = 0`).

* `thirtyThreeBSeparatedOnRestriction_of_lowerNoWeak`: the export gives
  `ThirtyThreeBSeparatedOnRestriction output`, through HUB's
  `Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps`
  (main), applied on the leaf target with its well-formedness, its regularity
  (from fullness), its `NoTwoOvSegments` (`output_target_noTwo`, from the
  source's) and the chronological `{33B}` shape of `X`
  (`output_thirtyThreeB_pieceShape`). HUB's threshold `D.epsUpsilon` is
  `D.eps ^ upsilon d = ε ^ upsilon d`, the threshold of `SeparatedAt`; its
  strict velocity and clock gaps give the two inequalities of `SeparatedAt`
  (`dist` of two velocities is the norm of their difference).
* `output_plus_eq_sum_coSpineB_of_lowerNoWeak`: the actual qualified PLUS
  integral as the sum of extended refined co-spine integrals of the same
  observable (`output_plus_eq_sum_coSpineB_of_restriction`), under the export.

The only input besides the export is the source's `NoTwoOvSegments`, the same
argument as `outputCoSpineB` (the qualified sources'
`SourceQualification.noTwoOvSegments`); HUB's lemma needs it on the leaf
target.

## Nonclaims

`LowerNoWeakExport` is GAIN's proposed export; it is not produced here and no
producer of it exists in this worktree. Nothing is claimed off the goodness
restriction. No estimate, no F^err assumption, no signed statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818 ActualNativeFreeSpine
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB
open scoped ENNReal

noncomputable section

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The export gives (9.23) on the goodness restriction**, through HUB's
`lower_thirtyThreeB_all_incident_gaps` on the leaf target. -/
theorem thirtyThreeBSeparatedOnRestriction_of_lowerNoWeak (output : Output constants input)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerNoWeak : LowerNoWeakExport output) :
    ThirtyThreeBSeparatedOnRestriction output := by
  intro leaf state member X hX hB x y atoms
  obtain ⟨L, inside, D, hEps, hVelocity, hTime, count⟩ := lowerNoWeak leaf X hX hB state member
  obtain ⟨S, shape⟩ := output_thirtyThreeB_pieceShape output leaf hX hB
  have twf := (output.word.trace leaf.1).target_wellFormed
  have regular := (output.word.target leaf.1).incidence.isRegular_of_isFull
    ((output.word.trace leaf.1).target_isFull input.full)
  obtain ⟨_, velocity, first, second, different, carrier, clock⟩ :=
    Boltzmann.Estimates.Section92ThirtyThreeBAnalysisDispatch.lower_thirtyThreeB_all_incident_gaps
      twf.linePathWellFormed twf.parentAcyclic regular (output_target_noTwo output leaf noTwo)
      D count inside shape
  have threshold : D.epsUpsilon = epsilon ^ RawIncidence.upsilon d :=
    congrArg (fun scale : ℝ => scale ^ RawIncidence.upsilon d) hEps
  rw [threshold, hTime] at clock
  have pair : ({x, y} : Finset (output.word.target leaf.1).incidence.Atom) =
      {first, second} := atoms.symm.trans carrier
  have xIn : x = first ∨ x = second := by
    have mem : x ∈ ({first, second} : Finset (output.word.target leaf.1).incidence.Atom) := by
      rw [← pair]; exact Finset.mem_insert_self x {y}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have yIn : y = first ∨ y = second := by
    have mem : y ∈ ({first, second} : Finset (output.word.target leaf.1).incidence.Atom) := by
      rw [← pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have firstIn : first = x ∨ first = y := by
    have mem : first ∈ ({x, y} : Finset (output.word.target leaf.1).incidence.Atom) := by
      rw [pair]; exact Finset.mem_insert_self first {second}
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have secondIn : second = x ∨ second = y := by
    have mem : second ∈ ({x, y} : Finset (output.word.target leaf.1).incidence.Atom) := by
      rw [pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self second)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  refine ⟨?_, ?_⟩
  · rcases xIn with hx | hx <;> rcases yIn with hy | hy
    · exact absurd (secondIn.elim (fun h => h.trans hx) (fun h => h.trans hy)) (Ne.symm different)
    · rw [hx, hy]; exact clock.le
    · rw [hx, hy, abs_sub_comm]; exact clock.le
    · exact absurd (firstIn.elim (fun h => h.trans hx) (fun h => h.trans hy)) different
  · intro atom which edge edge' distinct incident incident'
    have inX : atom ∈ X.atoms := by
      rw [atoms]
      rcases which with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have gap := velocity atom inX edge edge' distinct incident incident'
    rw [threshold, hVelocity, hVelocity, dist_eq_norm] at gap
    exact gap.le

/-- **(b) The actual qualified PLUS integral as a sum of extended refined
co-spine integrals of the SAME observable, under GAIN's proposed export.** -/
theorem output_plus_eq_sum_coSpineB_of_lowerNoWeak (output : Output constants input)
    (select : Leaf output.word → ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∃ geometry : ∀ β b, ChoicesB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2,
      (∀ β b, ∃ orientations : OrientationsB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
          noTwo).2,
        IncomingWitnessB _ (geometry β b) orientations) ∧
      (0 < epsilon → epsilon ≤ nonserialThreshold d →
        LowerNoWeakExport output →
      ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
        sourceSchedule.definition73FullRegularAssociatedLIntegral input.full
            source.molecule.wellFormed.linePathWellFormed input.presentations epsilon
            (plusTest input) =
          ∑ β : Branch output.word.preSplit, ∑ b : Branch (output.word.tree β),
            ∫⁻ theta, coSpineIntegralB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩)
                  noTwo).2 (geometry β b)
                ((output.word.trace β).target_isFull input.full) d epsilon theta
                (wordCellTest output.word input.full sourceSchedule input.presentations epsilon
                  (plusTest input) (plusRegularSet input) β b)
              ∂selectedAngleMeasureB (outputCoSpineB output ⟨β, b⟩ (select ⟨β, b⟩) noTwo).2 d) := by
  obtain ⟨geometry, incoming, law⟩ := output_plus_eq_sum_coSpineB_of_restriction output select noTwo
  exact ⟨geometry, incoming, fun hepsilon small lowerNoWeak =>
    law hepsilon small (thirtyThreeBSeparatedOnRestriction_of_lowerNoWeak output noTwo lowerNoWeak)⟩

end Output

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
