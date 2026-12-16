module

public import Boltzmann.Molecule.Cutting.ToyPathInitialInput

/-!
# The original literal input on supplied original reader coordinates

The strict original associated time domain and an empty original link
carrier evaluate equation (7.8) at any supplied all-edge phase reader.
No artificial schedule or replacement phase assignment is used. The exact
printed-minus phase and original bottom starting time are kept.

For the native candidate, the already proved actual initial-value identity
and positive initial density make this same original input positive. This
is a pointwise original Q statement, not a statement about a collision
integral, prescribed flow, or positive-measure contribution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical
open scoped BigOperators NNReal

noncomputable section

namespace MoleculeData

/-- The original real literal Q evaluates to its original bottom density
product at any original phase/time reader in the strict time domain when
the actual link carrier is empty. All original shifts remain in the formula. -/
theorem toy_realLiteralInput_eq_prod_of_time_domain
    (data : MoleculeData) (h : data.WellFormed) (hfull : data.IsFull)
    (hpositive : 1 ≤ data.layers.bounds.ellLo) (hlinks : data.incidence.linkCount = 0)
    (tau : PositiveLayerWidth) (d : ℕ) (epsilon : ℝ)
    (labels : NormalizedLineLabeling data.incidence) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) h labels epsilon)
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence)
    (times : data.incidence.Atom → ℝ≥0)
    (htimes : times ∈ definition73AssociatedTimeDomain data.layers tau) :
    definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull hpositive labels tau fA initialLinks)
      ((data.incidence.toyFullRealAssociatedReaderEquiv hfull d).symm
        (phases, definition73AtomTimeCoe data.incidence times)) =
      ∏ edge : data.incidence.BottomEnd,
        |fA (definition73BottomEndStartTime hpositive tau edge)
          (associatedInputQMLiteralEquation78Phase hpositive tau phases edge)| := by
  classical
  let reader : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (phases, definition73AtomTimeCoe data.incidence times)
  let nnPoint := (definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
    (data := data) (d := d) hfull).symm (phases, times)
  have hpoint : (data.incidence.toyFullRealAssociatedReaderEquiv hfull d).symm reader =
      definition73AssociatedTimeCoe d data.incidence nnPoint := rfl
  change definition73RealTimeZeroExtension _
    ((data.incidence.toyFullRealAssociatedReaderEquiv hfull d).symm reader) = _
  rw [hpoint, definition73RealTimeZeroExtension_timeCoe]
  change definition73AllEdgeLiteralEquation78Input hfull hpositive labels tau fA initialLinks
    ((definition73FullAssociatedVariablesAllEdgeMeasurableEquiv
      (data := data) (d := d) hfull) nnPoint) = _
  dsimp only [nnPoint]
  rw [MeasurableEquiv.apply_symm_apply]
  unfold definition73AllEdgeLiteralEquation78Input
  rw [associatedInputQMLiteralEquation78_of_mem hfull hpositive labels tau fA initialLinks _ htimes]
  have hvalue : initialLinks.value
      (definition73NormalizedBottomEndConfiguration h.lineEndWellFormed labels phases) = 1 := by
    obtain ⟨contribution, _, hvalue⟩ := initialLinks.satisfies
      (definition73NormalizedBottomEndConfiguration h.lineEndWellFormed labels phases)
    have hempty : data.incidence.linkFinset = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [data.incidence.card_linkFinset, hlinks]
    simpa only [hempty, Finset.prod_empty] using hvalue
  rw [hvalue, one_mul]

end MoleculeData

namespace ToyPathSequence

/-- The given genuine source initial-value identity and positive initial
density make the original candidate's literal Q positive at any supplied
phase reader whose original event times lie in the strict source domain.
No scheduled reader or positive-time density identity is substituted. -/
theorem candidate_realLiteralInput_pos_of_time_domain
    (parameters : Proposition325Parameters) (hL : 2 ≤ parameters.L)
    (m : ℕ) (hcap₁ : 2 * m + 4 ≤ parameters.Lambda 1)
    (hcap₂ : 2 * m + 4 ≤ parameters.Lambda 2)
    (d : ℕ) (source : Proposition325Dependencies d parameters)
    (hinitial : Proposition325InitialApproximation source)
    (hpositiveInitial : ∀ z : Boltzmann.PhasePoint d, 0 < source.initialOneParticleDensityReal z)
    (phases : Definition73AllEdgePhaseConfiguration d
      (candidate parameters hL m hcap₁ hcap₂).data.incidence)
    (times : (candidate parameters hL m hcap₁ hcap₂).data.incidence.Atom → ℝ≥0)
    (htimes : times ∈ definition73AssociatedTimeDomain
      (candidate parameters hL m hcap₁ hcap₂).data.layers parameters.tau) :
    let M := candidate parameters hL m hcap₁ hcap₂
    let hfull := candidate_full parameters hL m hcap₁ hcap₂
    let hpositive : 1 ≤ M.data.layers.bounds.ellLo := le_rfl
    let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
    let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := d)
      M.wellFormed labels parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
    0 < definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull hpositive labels parameters.tau
        source.fA initialLinks)
      ((M.data.incidence.toyFullRealAssociatedReaderEquiv hfull d).symm
        (phases, definition73AtomTimeCoe M.data.incidence times)) := by
  let M := candidate parameters hL m hcap₁ hcap₂
  let hfull := candidate_full parameters hL m hcap₁ hcap₂
  let hpositive : 1 ≤ M.data.layers.bounds.ellLo := le_rfl
  let labels := MoleculeDataIso.canonicalNormalizedLineLabeling M.data
  let initialLinks := AdmissibleInitialLinkFactor.ofBoundary (d := d)
    M.wellFormed labels parameters.epsilon (fun _ => InitialLinkBoundaryConvention.near)
  change 0 < definition73RealTimeZeroExtension
    (definition73FullLiteralEquation78Input hfull hpositive labels parameters.tau
      source.fA initialLinks)
    ((M.data.incidence.toyFullRealAssociatedReaderEquiv hfull d).symm
      (phases, definition73AtomTimeCoe M.data.incidence times))
  rw [M.data.toy_realLiteralInput_eq_prod_of_time_domain M.wellFormed hfull hpositive
    (candidate_linkCount parameters hL m hcap₁ hcap₂) parameters.tau d parameters.epsilon
    labels source.fA initialLinks phases times htimes]
  apply Finset.prod_pos
  intro edge _
  exact abs_pos.mpr (candidate_bottomDensity_pos parameters hL m hcap₁ hcap₂ d source
    hinitial hpositiveInitial parameters.tau phases edge).ne'

end ToyPathSequence
end

end Boltzmann.Molecule
