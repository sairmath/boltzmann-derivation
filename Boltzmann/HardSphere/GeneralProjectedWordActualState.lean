module

public import Boltzmann.HardSphere.GeneralProjectedWordContactCovariance
public import Boltzmann.HardSphere.GeneralProjectedWordEdgePhases

/-!
# Actual projected associated states and complete atom-flux products

Locked source: arXiv:2408.07818v3, Definition 7.3(1)--(2), equations
(7.3)--(7.4), and Remark 7.4(1)--(2), printed pages 64--65, together
with Definitions 3.7--3.8 and 5.14.

The independently constructed local actual associated state is exactly
the literal edge/atom pullback of the ambient actual associated state.
Actual inverse-clock phases and actual atom clocks are identified by their
existing coordinate theorems; no state-alignment premise is introduced.

The complete product over ALL actual local atoms is then reindexed to the
SAME selected ambient actual-atom-time fiber. Each factor agrees first by
the proved arbitrary-state four-port covariance. The result therefore
does not infer termwise agreement from an aggregate identity or omit an
unmatched atom. Empty words give the ordinary empty product.

The printed incoming-flux product retains every real test diameter, in
particular the certified dynamics' diameter. The radial time-to-radius
factor product is stated separately and is not identified with printed
flux off contact. This is no global Jacobian, integral factorization,
independent local-oracle acceptance, or original O-owner/word identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : GeneralMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (generalMoleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

local notation "LocalCertificate" => definition514GeneralPrescriptionProjectedDynamicsCertificate
  M Hprev context ambientLabels z0 certificate part componentLabels
local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "LocalIncidence" => physicalCollisionWordRawIncidence LocalWord
local notation "AmbientIncidence" => physicalCollisionWordRawIncidence AmbientWord
local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "Pullback" => definition514GeneralProjectedWordStatePullback M Hprev context
  ambientLabels z0 certificate part componentLabels regular
local notation "LocalState" => ModifiedDynamicsCertificate.strictPastCollisionWordAssociatedState
  LocalCertificate Projected
local notation "AmbientState" => ModifiedDynamicsCertificate.strictPastCollisionWordAssociatedState
  certificate regular
local notation "LocalPresentation" => physicalCollisionWordAtomBranchPresentationFamily LocalWord
local notation "AmbientPresentation" => physicalCollisionWordAtomBranchPresentationFamily AmbientWord

/-- Equality of the independently constructed actual all-edge phases AND
actual real atom clocks, through the existing literal component pullback. -/
theorem definition514GeneralProjectedWord_actualAssociatedState_eq_pullback :
    LocalState = (Pullback) AmbientState := by
  apply Prod.ext
  · funext edge
    change (LocalCertificate).strictPastCollisionWordEdgePhases Projected edge =
      certificate.strictPastCollisionWordEdgePhases regular ((EdgeEquiv) edge).1
    exact definition514GeneralProjectedComponentWordEdgePhases_eq M Hprev context
      ambientLabels z0 certificate part componentLabels regular edge
  · funext atom
    change ((Projected).strictPastCollisionWordAtomTime atom : ℝ) =
      (regular.strictPastCollisionWordAtomTime ((AtomEquiv) atom).1 : ℝ)
    exact congrArg (fun time : ℝ≥0 => (time : ℝ))
      (definition514GeneralProjectedComponentWordAtomEquiv_time M Hprev context
        ambientLabels z0 certificate part componentLabels regular atom).symm

/-- The complete actual printed-flux product over ALL local word atoms
equals the ambient actual product over the SAME exact selected atom fiber.
The diameter is unrestricted; substituting `epsilon` gives the physical one. -/
theorem definition514GeneralProjectedWord_actualIncomingFlux_prod
    (testDiameter : ℝ) :
    (∏ atom : (LocalIncidence).Atom,
      definition73IncomingFlux testDiameter
        ((LocalState).2 atom,
          ((LocalPresentation) atom).incomingPhasePair (LocalState).1)) =
      ∏ atom : {atom : (AmbientIncidence).Atom //
          regular.strictPastCollisionWordAtomTime atom ∈
            definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
              certificate.trajectory part},
        definition73IncomingFlux testDiameter
          ((AmbientState).2 atom.1,
            ((AmbientPresentation) atom.1).incomingPhasePair (AmbientState).1) := by
  apply Fintype.prod_equiv AtomEquiv
  intro atom
  rw [definition514GeneralProjectedWord_actualAssociatedState_eq_pullback M Hprev context
    ambientLabels z0 certificate part componentLabels regular]
  exact definition514GeneralProjectedWord_incomingFlux_pullback M Hprev context
    ambientLabels z0 certificate part componentLabels regular AmbientState atom testDiameter

/-- The complete actual radial-factor product has the same exact atom
reindexing, separately from printed flux and without any integral claim. -/
theorem definition514GeneralProjectedWord_actualRadialFlux_prod :
    (∏ atom : (LocalIncidence).Atom,
      let incoming := ((LocalPresentation) atom).incomingPhasePair (LocalState).1
      definition73RadialFlux (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2) ((LocalState).2 atom)) =
      ∏ atom : {atom : (AmbientIncidence).Atom //
          regular.strictPastCollisionWordAtomTime atom ∈
            definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
              certificate.trajectory part},
        let incoming := ((AmbientPresentation) atom.1).incomingPhasePair (AmbientState).1
        definition73RadialFlux (incoming.1.1 - incoming.2.1)
          (incoming.1.2 - incoming.2.2) ((AmbientState).2 atom.1) := by
  apply Fintype.prod_equiv AtomEquiv
  intro atom
  rw [definition514GeneralProjectedWord_actualAssociatedState_eq_pullback M Hprev context
    ambientLabels z0 certificate part componentLabels regular]
  exact definition514GeneralProjectedWord_radialFlux_pullback M Hprev context
    ambientLabels z0 certificate part componentLabels regular AmbientState atom

end

end Boltzmann.HardSphere
