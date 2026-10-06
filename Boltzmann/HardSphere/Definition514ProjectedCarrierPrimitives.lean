module

public import Boltzmann.HardSphere.Definition514ProjectedTrajectory
public import Boltzmann.Molecule.TopologicalReduction
public import Boltzmann.Molecule.TrajectoryPieceEmbedding

/-!
# Carrier primitives for projected Definition 5.14 components

This file specializes maximal-trajectory-piece transport to the canonical
Definition 5.14 component embedding. It also provides the exact pullback of
an ambient unordered particle pair whose two entries lie in one component,
together with the corresponding overlap transport theorem.

All carriers retain their complete data: maximal pieces keep their global
time sets, and overlap occurrences keep both the time and unordered pair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- Exact maximal-piece equivalence for one canonical Definition 5.14
component, using its literal normalized-particle embedding. -/
def definition514ProjectedMaximalPieceEquiv
    {d : ℕ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0) :
    MaximalTrajectoryLinearPiece
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels trajectory) horizon ≃
      {piece : MaximalTrajectoryLinearPiece trajectory horizon //
        piece.1.particle ∈ Set.range
          (definition514ComponentIndexEmbedding M Hprev ambientLabels part
            componentLabels)} :=
  maximalTrajectoryLinearPieceEquivOfEmbedding trajectory
    (definition514ComponentIndexEmbedding M Hprev ambientLabels part
      componentLabels) horizon

@[simp]
theorem definition514ProjectedMaximalPieceEquiv_times
    {d : ℕ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (piece : MaximalTrajectoryLinearPiece
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) horizon) :
    ((definition514ProjectedMaximalPieceEquiv M Hprev ambientLabels part
      componentLabels trajectory horizon piece).1.1.times) = piece.1.times :=
  rfl

@[simp]
theorem definition514ProjectedMaximalPieceEquiv_particle
    {d : ℕ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (horizon : ℝ≥0)
    (piece : MaximalTrajectoryLinearPiece
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) horizon) :
    (definition514ProjectedMaximalPieceEquiv M Hprev ambientLabels part
      componentLabels trajectory horizon piece).1.1.particle =
      definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels piece.1.particle :=
  rfl

/-- Two distinct members determine an unordered pair exactly. -/
theorem sym2_eq_pair_of_distinct_mem {alpha : Type} {pair : Sym2 alpha}
    {first second : alpha} (hfirst : first ∈ pair) (hsecond : second ∈ pair)
    (hne : first ≠ second) :
    pair = s(first, second) := by
  obtain ⟨a, b⟩ := pair
  simp only [Sym2.mem_iff] at hfirst hsecond
  rcases hfirst with hfirst | hfirst <;>
    rcases hsecond with hsecond | hsecond <;>
      subst_vars <;> simp_all

/-- Pull an ambient unordered particle pair back through the exact component
index range, using a proof that both of its entries are supported. -/
def definition514PullbackComponentPair
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (pair : Sym2 (Fin M.1.data.incidence.lineCount))
    (supported : ∀ particle ∈ pair,
      particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
        ambientLabels part componentLabels)) :
    Sym2 (Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount) :=
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  pair.pmap (fun particle
      (hparticle : particle ∈ Set.range embedding) =>
        (Equiv.ofInjective embedding embedding.injective).symm
          ⟨particle, hparticle⟩) supported

/-- Mapping the pulled-back pair forward recovers the literal ambient pair. -/
@[simp]
theorem definition514PullbackComponentPair_map
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (pair : Sym2 (Fin M.1.data.incidence.lineCount))
    (supported : ∀ particle ∈ pair,
      particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
        ambientLabels part componentLabels)) :
    Sym2.map (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels)
      (definition514PullbackComponentPair M Hprev ambientLabels part
        componentLabels pair supported) = pair := by
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  obtain ⟨first, second⟩ := pair
  apply Sym2.eq_iff.mpr
  left
  constructor
  · exact congrArg Subtype.val
      ((Equiv.ofInjective embedding embedding.injective).apply_symm_apply
        ⟨first, supported first (Sym2.mem_mk_left first second)⟩)
  · exact congrArg Subtype.val
      ((Equiv.ofInjective embedding embedding.injective).apply_symm_apply
        ⟨second, supported second (Sym2.mem_mk_right first second)⟩)

/-- An ambient overlap whose pair is wholly in one component restricts to an
overlap of the exact pulled-back pair in the projected trajectory. -/
theorem definition514ProjectedOverlapAtUnorderedPair_pullback
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (time : ℝ≥0) (pair : Sym2 (Fin M.1.data.incidence.lineCount))
    (supported : ∀ particle ∈ pair,
      particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
        ambientLabels part componentLabels))
    (hoverlap : OverlapAtUnorderedPair epsilon trajectory time pair) :
    OverlapAtUnorderedPair epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) time
      (definition514PullbackComponentPair M Hprev ambientLabels part
        componentLabels pair supported) := by
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  rcases hoverlap with ⟨i, j, omega, hpair, hoverlap⟩
  subst pair
  let rangeEquiv := Equiv.ofInjective embedding embedding.injective
  let localI := rangeEquiv.symm
    ⟨i, supported i (Sym2.mem_mk_left i j)⟩
  let localJ := rangeEquiv.symm
    ⟨j, supported j (Sym2.mem_mk_right i j)⟩
  refine ⟨localI, localJ, omega, ?_, ?_⟩
  · rfl
  · have hoverlap' :
        OverlapAtPair epsilon trajectory time (embedding localI)
          (embedding localJ) omega := by
      have hi : embedding localI = i := congrArg Subtype.val
        (rangeEquiv.apply_symm_apply
          ⟨i, supported i (Sym2.mem_mk_left i j)⟩)
      have hj : embedding localJ = j := congrArg Subtype.val
        (rangeEquiv.apply_symm_apply
          ⟨j, supported j (Sym2.mem_mk_right i j)⟩)
      simpa only [hi, hj] using hoverlap
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun heq => hoverlap'.precollisional.1
          (congrArg embedding heq), hoverlap'.precollisional.2⟩
    · change ContinuousAt
        (fun t => Boltzmann.velocity (trajectory t (embedding localI))) time
      exact hoverlap'.firstContinuous
    · change ContinuousAt
        (fun t => Boltzmann.velocity (trajectory t (embedding localJ))) time
      exact hoverlap'.secondContinuous

end

end Boltzmann.HardSphere
