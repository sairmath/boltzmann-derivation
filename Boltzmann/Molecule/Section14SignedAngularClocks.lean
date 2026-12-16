module

public import Boltzmann.Molecule.Section14AngularDraw
public import Boltzmann.Molecule.Definition73BackwardPrefixJoint

/-!
# Section 14: original signed whole clocks in angular coordinates

Every C coordinate reverses its angular clock and every O coordinate
retains it. Their finite product preserves ordinary real volume. The
actual schedule then restores original atom labels. Arbitrary joint clock
tests, in particular the entire original domain D, are kept together.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {M : RawIncidence}

/-- The actual kind-dependent signed clock at each original prefix index. -/
def section14SignedAngularTimes (schedule : M.Definition73AtomLinearization)
    (count : ℕ) (bound : count ≤ M.atomCount) (times : Fin count → ℝ) : Fin count → ℝ :=
  fun index => match M.atomKind (schedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩) with
    | .C => -times index | .O => times index

/-- Reversing precisely the original C clocks preserves the full finite
clock volume, with no factor and no loss of correlations between clocks. -/
theorem measurePreserving_section14SignedAngularTimes (schedule : M.Definition73AtomLinearization)
    (count : ℕ) (bound : count ≤ M.atomCount) :
    MeasurePreserving (section14SignedAngularTimes schedule count bound) := by
  unfold section14SignedAngularTimes
  apply volume_preserving_pi
    (α' := fun _ : Fin count => ℝ) (β' := fun _ : Fin count => ℝ)
    (f := fun (index : Fin count) (time : ℝ) =>
      match M.atomKind (schedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩) with
      | .C => -time | .O => time)
  intro index
  cases kind : M.atomKind (schedule.atomAt ⟨index.val, Nat.lt_of_lt_of_le index.isLt bound⟩)
  · exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · exact MeasurePreserving.id (volume : Measure ℝ)

/-- The same signed clocks, in the original atom labels of the paper. -/
def section14SignedAngularAtomTimes (schedule : M.Definition73AtomLinearization)
    (times : Fin M.atomCount → ℝ) : Definition73RealAtomTimes M :=
  MeasurableEquiv.piCongrLeft (fun _ : M.Atom => ℝ) schedule.atomAt
    (section14SignedAngularTimes schedule M.atomCount (Nat.le_refl _) times)

/-- Reading an original scheduled atom returns exactly its own signed clock. -/
theorem section14SignedAngularAtomTimes_read (schedule : M.Definition73AtomLinearization)
    (times : Fin M.atomCount → ℝ) (index : Fin M.atomCount) :
    section14SignedAngularAtomTimes schedule times (schedule.atomAt index) =
      match M.atomKind (schedule.atomAt index) with | .C => -times index | .O => times index :=
  MeasurableEquiv.piCongrLeft_apply_apply schedule.atomAt _ index

/-- Restoring the actual original labels after the sign map preserves
exactly the paper's original whole atom-time Lebesgue measure. -/
theorem measurePreserving_section14SignedAngularAtomTimes (schedule : M.Definition73AtomLinearization) :
    MeasurePreserving (section14SignedAngularAtomTimes schedule)
      (volume : Measure (Fin M.atomCount → ℝ)) (definition73RealAtomTimeLebesgueVolume M) :=
  (volume_measurePreserving_piCongrLeft (fun _ : M.Atom => ℝ) schedule.atomAt).comp
    (measurePreserving_section14SignedAngularTimes schedule M.atomCount (Nat.le_refl _))

/-- Every measurable JOINT clock test is unchanged by this actual angular
reindexing. In particular its input may retain all inequalities defining
D at once; no independent per-atom time bound replaces the whole domain. -/
theorem section14_lintegral_signedAngular_wholeClock (schedule : M.Definition73AtomLinearization)
    {G : Definition73RealAtomTimes M → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ times : Fin M.atomCount → ℝ, G (section14SignedAngularAtomTimes schedule times)) =
      ∫⁻ times, G times ∂definition73RealAtomTimeLebesgueVolume M :=
  (measurePreserving_section14SignedAngularAtomTimes schedule).lintegral_comp hG

end

end Boltzmann.Molecule
