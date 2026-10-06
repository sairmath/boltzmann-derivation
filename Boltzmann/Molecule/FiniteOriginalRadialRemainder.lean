module

public import Boltzmann.Molecule.OriginalMaskedRadialFactor

/-!
# The original remainder after a finite set of radial/flux extractions

The extracted carrier is a finite set of ORIGINAL atoms. It removes only
those atoms' radial profiles and printed incoming fluxes. Both ordered
Bool vector factors remain at EVERY atom, with the SAME explicit mask,
full original state and single joint Q. The extraction set is not a new
tree-consumed mask or a new molecule.

The empty and successor identities are finite-product algebra without
division, positivity or finiteness premises. Measurability follows from
the original measurable factors, including when factors vanish or are
infinite. The actual finite native-prefix consumer uses the successor
identity after its genuine next original atom is shown not yet extracted.
No source, contact, profile-limit or operator-composition law is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.FiniteOriginalRadialRemainder

open Classical MeasureTheory
open MaskedVectorRemainder
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Keep every original masked vector factor; erase exactly the named
radial/printed-flux factors and nothing from the original joint test. -/
def remainingAfterFiniteRadialFlux
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞) (extracted : Finset M.Atom)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  Q state *
    (∏ atom : M.Atom,
      maskedVectorCoordinateProfile mask vectors atom false
        (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).1.1 *
      maskedVectorCoordinateProfile mask vectors atom true
        (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).1.2) *
    ∏ atom ∈ Finset.univ \ extracted,
      radial atom
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).2 *
        definition73IncomingFlux epsilon
          (state.2 atom, (presentations atom).incomingPhasePair state.1)

/-- The actual zero-step remainder is exactly the original masked density,
including the empty-atom case and the unchanged original Q. -/
theorem remainingAfterFiniteRadialFlux_empty
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    remainingAfterFiniteRadialFlux presentations epsilon mask vectors radial ∅ Q state =
      maskedRemainderDensity presentations epsilon mask vectors radial Q state := by
  unfold remainingAfterFiniteRadialFlux maskedRemainderDensity
    definition73AllEdgeProfileFluxProduct
  rw [Finset.sdiff_empty, mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (fun value : ℝ≥0∞ => Q state * value)
  apply Finset.prod_congr rfl
  intro atom _
  unfold maskedResidualProfiles
  ac_rfl

/-- Extract the next original radial/flux pair without dividing by it.
The vector mask and both Bool factors at every original atom are unchanged. -/
theorem remainingAfterFiniteRadialFlux_eq_radial_flux_mul_insert
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞) (extracted : Finset M.Atom)
    (atom : M.Atom) (fresh : atom ∉ extracted)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    remainingAfterFiniteRadialFlux presentations epsilon mask vectors radial extracted Q state =
      radial atom
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).2 *
        definition73IncomingFlux epsilon
          (state.2 atom, (presentations atom).incomingPhasePair state.1) *
        remainingAfterFiniteRadialFlux presentations epsilon mask vectors radial
          (insert atom extracted) Q state := by
  have member : atom ∈ (Finset.univ : Finset M.Atom) \ extracted :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ atom, fresh⟩
  have erased : ((Finset.univ : Finset M.Atom) \ extracted).erase atom =
      Finset.univ \ insert atom extracted := by
    ext other
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or]
  unfold remainingAfterFiniteRadialFlux
  rw [← Finset.mul_prod_erase ((Finset.univ : Finset M.Atom) \ extracted)
    (fun other : M.Atom =>
      radial other
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state other).2 *
        definition73IncomingFlux epsilon
          (state.2 other, (presentations other).incomingPhasePair state.1)) member,
    erased]
  ac_rfl

/-- Joint measurability of the exact finite remainder on the complete
original shared-edge/signed-clock carrier. No quotient of factors is used. -/
theorem measurable_remainingAfterFiniteRadialFlux
    {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (mask : Finset (M.Atom × Bool))
    (vectors : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : M.Atom → ℝ → ℝ≥0∞)
    (hv : ∀ atom branch, Measurable (vectors atom branch))
    (hr : ∀ atom, Measurable (radial atom)) (extracted : Finset M.Atom)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    Measurable (remainingAfterFiniteRadialFlux presentations epsilon mask vectors radial
      extracted Q) := by
  have hresidual :=
    measurable_definition73AllEdgeLiteralPrintedResidual (d := d) presentations epsilon
  have hvector : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        ∏ atom : M.Atom,
          maskedVectorCoordinateProfile mask vectors atom false
            (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).1.1 *
          maskedVectorCoordinateProfile mask vectors atom true
            (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).1.2) := by
    apply Finset.measurable_prod
    intro atom _
    have hlocal := (measurable_pi_apply atom).comp hresidual
    exact ((measurable_maskedVectorCoordinateProfile mask vectors hv atom false).comp
      hlocal.fst.fst).mul
      ((measurable_maskedVectorCoordinateProfile mask vectors hv atom true).comp hlocal.fst.snd)
  have hflux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  have hremaining : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
        ∏ atom ∈ Finset.univ \ extracted,
          radial atom
              (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom).2 *
            definition73IncomingFlux epsilon
              (state.2 atom, (presentations atom).incomingPhasePair state.1)) := by
    apply Finset.measurable_prod
    intro atom _
    have hlocal := (measurable_pi_apply atom).comp hresidual
    exact ((hr atom).comp hlocal.snd).mul
      (hflux.comp (((measurable_pi_apply atom).comp measurable_snd).prodMk
        ((presentations atom).measurable_incomingPhasePair.comp measurable_fst)))
  exact (hQ.mul hvector).mul hremaining

end

end Boltzmann.Molecule.FiniteOriginalRadialRemainder
