module

public import Boltzmann.Molecule.AssociatedReductionPhysicalQueryCollisionWord
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite physical predecessors of an actual fixed molecule reduction

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.22,
Remark 3.24 and Appendix A, printed pages 27--28, 32--33 and 187.
Fix the ORIGINAL normalized molecule data, layer width, physical query
in its closed window, and physical output. Every actual reduction reaching
that output has an actual collision word of length at most its atom count.

There are finitely many original line/particle bijections and finitely
many such ordered-distinct-line words. For each pair of these choices,
the literal word inverse and the SAME initial/query clock charts recover
at most one physical initial configuration. The finite candidate set thus
contains every actual predecessor, even when their reductions differ.

No trajectory or reduction selection is measurable or unique by assumption.
No raw selected-flow fiber is asserted finite. This is a finite PREDECESSOR
set for this fixed actual molecule, not finiteness of a molecule isomorphism
fiber or of the collection of reduction certificates. The dimension is
unrestricted; nonpositive epsilon has no actual reduction by its own
positive-diameter field.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set
open scoped NNReal

noncomputable section

/-- At a fixed physical query/output, all initial configurations admitting
an ACTUAL normalized reduction of the fixed molecule form a finite set.
The supplied initial/output equalities refer to that SAME trajectory. -/
theorem finite_associatedReduction_physicalQuery_predecessors
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (tau query : ℝ≥0) (queryIn : query ∈ associatedReductionTimeWindow data tau)
    (output : Configuration d data.incidence.lineCount) :
    Set.Finite {initial : Configuration d data.incidence.lineCount |
      ∃ (gamma : HardSphere.RawTrajectory d data.incidence.lineCount)
        (_r : AssociatedTopologicalReduction data epsilon gamma tau),
        gamma 0 = initial ∧ gamma query = output} := by
  by_cases he : 0 < epsilon
  · let Pair := {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2}
    let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau : ℝ)
    let recover (labels : NormalizedLineLabeling data.incidence) (word : List Pair) :
        Configuration d data.incidence.lineCount :=
      (definition73PhysicalLineClockMeasurableEquiv labels origin).symm
        ((definition73ActualCollisionWordBranch he word).symm
          (definition73PhysicalLineClockMeasurableEquiv
            labels ((query : ℝ) + origin) output))
    have candidatesFinite : Set.Finite
        (⋃ labels : NormalizedLineLabeling data.incidence,
          recover labels '' {word : List Pair | word.length ≤ data.incidence.atomCount}) :=
      Set.finite_iUnion fun labels =>
        (List.finite_length_le Pair data.incidence.atomCount).image (recover labels)
    apply candidatesFinite.subset
    rintro initial ⟨gamma, reduction, initialEq, outputEq⟩
    obtain ⟨word, lengthBound, member, wordOutput⟩ :=
      reduction.absoluteClock_physicalQuery_boundedCollisionWord query queryIn
    have recovered : recover reduction.lineParticleEquiv word = gamma 0 := by
      apply (definition73PhysicalLineClockMeasurableEquiv
        reduction.lineParticleEquiv origin).injective
      dsimp only [recover]
      rw [MeasurableEquiv.apply_symm_apply]
      change (definition73ActualCollisionWordBranch he word).symm
        (definition73PhysicalLineClockMeasurableEquiv reduction.lineParticleEquiv
          ((query : ℝ) + reduction.realClockOrigin) output) =
        definition73PhysicalLineClockMeasurableEquiv
          reduction.lineParticleEquiv reduction.realClockOrigin (gamma 0)
      rw [← outputEq, wordOutput]
      exact (definition73ActualCollisionWordBranch he word).left_inv member
    exact Set.mem_iUnion.mpr
      ⟨reduction.lineParticleEquiv, word, lengthBound, recovered.trans initialEq⟩
  · apply Set.finite_empty.subset
    rintro initial ⟨gamma, reduction, _, _⟩
    exact (he reduction.epsilon_pos).elim

end

end Boltzmann.Molecule
