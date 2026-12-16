module

public import Boltzmann.Molecule.Definition73PrintedHistoryDifferentiability
public import Boltzmann.Molecule.Definition73FixedBottomPrintedCoordinates
public import Boltzmann.Molecule.Definition73PrintedHistoryCoordinateSlices
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Actual derivative blocks of the fixed-bottom printed map

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the descendant-first coordinate integrations in Proposition 7.5,
printed pages 64--67. The actual fixed-bottom map is differentiable at
every point of its exact strict-stratum preimage. Its diagonal atom block
is the existing local phase-and-radius derivative at the actual decoded
incoming pair. Every block from a strictly later atom output to the current
residual row is zero.

The block identities follow by differentiating the unrestricted coordinate
slices already proved for the actual shared-edge history. The derivative
of an actual function update is the canonical single-coordinate continuous
linear injection. Derivative uniqueness then identifies the diagonal with
the genuine local derivative and the later blocks with zero. Incoming
reader invariance and derivative-block identities are not assumed.

Only the original strict base point is required; arbitrary replacement
histories need not remain strict. Every real diameter, natural dimension,
actual bottom end, ordered phase pair and atom time is retained. These are
derivative identities, not a global determinant, measure transport,
regular-state existence, physical nullity, or associated Delta theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem hasFDerivAt_atomOutputUpdate
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d) (atom : M.Atom)
    (replacement : Definition73LocalPhaseTimeOutput d) :
    HasFDerivAt (Function.update outputs atom)
      (ContinuousLinearMap.single ℝ
        (fun _ : M.Atom ↦ Definition73LocalPhaseTimeOutput d) atom) replacement := by
  apply (hasFDerivAt_update (𝕜 := ℝ) (i := atom) outputs replacement).congr_fderiv
  apply ContinuousLinearMap.ext
  intro direction
  funext coordinate
  by_cases hcoordinate : coordinate = atom
  · subst coordinate
    simp [ContinuousLinearMap.single, LinearMap.single]
  · simp [ContinuousLinearMap.single, LinearMap.single, Pi.single, Function.update, hcoordinate]

/-- Differentiability of the genuine atom-residual map along the literal
fixed-bottom section, on exactly the existing strict-stratum preimage.
No schedule is needed for this regularity statement. -/
theorem differentiableAt_definition73FixedBottomPrintedResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) :
    DifferentiableAt ℝ
      (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom) outputs := by
  letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
  have hsection : DifferentiableAt ℝ
      (fun current : M.Atom → Definition73LocalPhaseTimeOutput d ↦ (bottom, current)) outputs :=
    (differentiableAt_const bottom).prodMk differentiableAt_id
  exact ((differentiableAt_definition73PrintedHistoryResidual
    hpath presentations epsilon (bottom, outputs) hstrict).comp outputs hsection).snd

namespace RawIncidence.Definition73AtomLinearization

/-- The actual diagonal block is exactly the existing fixed-incoming local
derivative. The incoming pair is derived from the original shared history,
and is constant only along this proved coordinate slice. -/
theorem fderiv_definition73FixedBottomPrintedResidual_diagonalBlock
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) (atom : M.Atom) :
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : M.Atom ↦ Definition73LocalPhaseTimeOutput d) atom).comp
        ((fderiv ℝ
          (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)
          outputs).comp
            (ContinuousLinearMap.single ℝ
              (fun _ : M.Atom ↦ Definition73LocalPhaseTimeOutput d) atom)) =
      fderiv ℝ
        (definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
          ((presentations atom).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)).1)) (outputs atom) := by
  let fixedMap := definition73FixedBottomPrintedResidual hpath presentations epsilon bottom
  let derivative := fderiv ℝ fixedMap outputs
  have hfixed : HasFDerivAt fixedMap derivative outputs :=
    (differentiableAt_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs hstrict).hasFDerivAt
  have hupdated : HasFDerivAt fixedMap derivative
      (Function.update outputs atom (outputs atom)) := by
    simpa only [Function.update_eq_self] using hfixed
  have hrow := (hasFDerivAt_pi'.mp
    (hupdated.comp (outputs atom) (hasFDerivAt_atomOutputUpdate outputs atom (outputs atom)))) atom
  have hslice :
      (fun replacement : Definition73LocalPhaseTimeOutput d ↦
        fixedMap (Function.update outputs atom replacement) atom) =
        definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
          ((presentations atom).incomingPhasePair
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)).1) :=
    schedule.definition73PrintedHistoryResidual_update_self
      hpath presentations epsilon bottom outputs atom
  change HasFDerivAt
    (fun replacement : Definition73LocalPhaseTimeOutput d ↦
      fixedMap (Function.update outputs atom replacement) atom) _ (outputs atom) at hrow
  rw [hslice] at hrow
  exact hrow.unique
    (differentiableAt_definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
      ((presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)).1) (outputs atom) (hstrict atom)).hasFDerivAt

/-- A strictly later output contributes zero to the current derivative
row. This comes from an exact constant replacement function, not an assumed
triangular matrix or a restriction of replacement histories. -/
theorem fderiv_definition73FixedBottomPrintedResidual_block_eq_zero_of_indexOf_lt
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (hstrict : outputs ∈ definition73FixedBottomPrintedStrictStratum
      hpath presentations bottom) (current later : M.Atom)
    (hlt : schedule.indexOf current < schedule.indexOf later) :
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : M.Atom ↦ Definition73LocalPhaseTimeOutput d) current).comp
        ((fderiv ℝ
          (definition73FixedBottomPrintedResidual hpath presentations epsilon bottom)
          outputs).comp
            (ContinuousLinearMap.single ℝ
              (fun _ : M.Atom ↦ Definition73LocalPhaseTimeOutput d) later)) = 0 := by
  let fixedMap := definition73FixedBottomPrintedResidual hpath presentations epsilon bottom
  let derivative := fderiv ℝ fixedMap outputs
  have hfixed : HasFDerivAt fixedMap derivative outputs :=
    (differentiableAt_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs hstrict).hasFDerivAt
  have hupdated : HasFDerivAt fixedMap derivative
      (Function.update outputs later (outputs later)) := by
    simpa only [Function.update_eq_self] using hfixed
  have hrow := (hasFDerivAt_pi'.mp
    (hupdated.comp (outputs later)
      (hasFDerivAt_atomOutputUpdate outputs later (outputs later)))) current
  have hslice :
      (fun replacement : Definition73LocalPhaseTimeOutput d ↦
        fixedMap (Function.update outputs later replacement) current) =
        (fun _ : Definition73LocalPhaseTimeOutput d ↦ fixedMap outputs current) :=
    schedule.definition73PrintedHistoryResidual_update_of_indexOf_lt
      hpath presentations epsilon bottom outputs current later hlt
  change HasFDerivAt
    (fun replacement : Definition73LocalPhaseTimeOutput d ↦
      fixedMap (Function.update outputs later replacement) current) _ (outputs later) at hrow
  rw [hslice] at hrow
  exact hrow.unique (hasFDerivAt_const _ _)

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
