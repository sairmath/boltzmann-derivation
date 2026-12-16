module

public import Boltzmann.HardSphere.GeneralProjectedWordPorts
public import Boltzmann.HardSphere.CanonicalCollisionWordRegularState
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# Literal atom-local contact and flux covariance of projected words

Locked source: arXiv:2408.07818v3, Definition 7.3(1)--(2), equations
(7.3)--(7.4), and Remark 7.4(1)--(2), printed pages 64--65, together
with Definitions 3.1--3.8 and 5.14.

The existing actual component port map transports a genuine four-port
presentation to the corresponding ambient atom. Its exact atom, side,
edge and physical-owner readers preserve both serial pairs. Consequently
the transported presentation and the independently chosen ambient word
presentation agree directly or by ONE simultaneous bottom/top swap.

For every ambient all-edge/real-time state, its literal edge/atom pullback
therefore satisfies exactly the same regular-contact constraint at the
corresponding atom. The printed incoming flux and the genuine radial
time-to-radius Jacobian factor are separately preserved. The test diameter
is any real number, independent of the certified dynamics' diameter.

No actual-state/contact premise, ordered-witness alignment, grid avoidance,
local-oracle agreement or future-flight hypothesis is introduced. The two
weights are NOT identified off the contact surface. This is not a global
Jacobian, product-measure transport, associated integral or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open RawIncidence.Definition73AtomBranchPresentation
open scoped NNReal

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

local notation "Projected" => definition514GeneralProjectedComponent_regularTrajectoryOn M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "LocalWord" => RegularTrajectoryOn.strictPastCollisionOrderedPairs Projected
local notation "AmbientWord" => regular.strictPastCollisionOrderedPairs
local notation "LocalIncidence" => physicalCollisionWordRawIncidence LocalWord
local notation "AmbientIncidence" => physicalCollisionWordRawIncidence AmbientWord
local notation "Embedding" => definition514ComponentIndexEmbedding M Hprev ambientLabels
  part componentLabels
local notation "AtomEquiv" => definition514GeneralProjectedComponentWordAtomEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "EdgeEquiv" => definition514GeneralProjectedComponentWordEdgeEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular
local notation "PortEquiv" => definition514GeneralProjectedComponentWordPortEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular

/-- Pull back an arbitrary state through the SAME actual component edge
and atom maps. No regularity or contact property is imposed on the state. -/
def definition514GeneralProjectedWordStatePullback
    (state : Definition73AllEdgeRealAssociatedVariables d AmbientIncidence) :
    Definition73AllEdgeRealAssociatedVariables d LocalIncidence :=
  (fun edge => state.1 ((EdgeEquiv) edge).1,
    fun atom => state.2 ((AtomEquiv) atom).1)

local notation "Pullback" => definition514GeneralProjectedWordStatePullback M Hprev context
  ambientLabels z0 certificate part componentLabels regular

private theorem mappedPort_mem_side
    (atom : (LocalIncidence).Atom) (port : (LocalIncidence).Port) (side : Side) :
    ((PortEquiv) port).1 ∈ (AmbientIncidence).portsAtAtomOnSide ((AtomEquiv) atom).1 side ↔
      port ∈ (LocalIncidence).portsAtAtomOnSide atom side := by
  rw [(AmbientIncidence).mem_portsAtAtomOnSide, (LocalIncidence).mem_portsAtAtomOnSide,
    definition514GeneralProjectedComponentWordPortEquiv_atom M Hprev context ambientLabels
      z0 certificate part componentLabels regular port,
    definition514GeneralProjectedComponentWordPortEquiv_side M Hprev context ambientLabels
      z0 certificate part componentLabels regular port]
  constructor
  · rintro ⟨same, atSide⟩
    exact ⟨(AtomEquiv).injective (Subtype.ext same), atSide⟩
  · rintro ⟨same, atSide⟩
    exact ⟨congrArg (fun a => ((AtomEquiv) a).1) same, atSide⟩

private theorem mappedPort_surjective_at_atom
    (atom : (LocalIncidence).Atom) (port : (AmbientIncidence).Port)
    (atAtom : (AmbientIncidence).portAtom port = ((AtomEquiv) atom).1) :
    ∃ sourcePort : (LocalIncidence).Port, ((PortEquiv) sourcePort).1 = port := by
  let retained : {p : (AmbientIncidence).Port //
      regular.strictPastCollisionWordAtomTime ((AmbientIncidence).portAtom p) ∈
        definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
          certificate.trajectory part} := ⟨port, by rw [atAtom]; exact ((AtomEquiv) atom).2⟩
  exact ⟨(PortEquiv).symm retained,
    congrArg Subtype.val ((PortEquiv).apply_symm_apply retained)⟩

private theorem mappedPort_serial
    (atom : (LocalIncidence).Atom) (bottom top : (LocalIncidence).Port)
    (serial : (LocalIncidence).Definition73SerialPairAt atom bottom top) :
    (AmbientIncidence).Definition73SerialPairAt ((AtomEquiv) atom).1
      ((PortEquiv) bottom).1 ((PortEquiv) top).1 := by
  refine ⟨(mappedPort_mem_side M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom bottom .bottom).mpr serial.1,
    (mappedPort_mem_side M Hprev context ambientLabels z0 certificate part
      componentLabels regular atom top .top).mpr serial.2.1, ?_⟩
  apply (physicalCollisionWordLineEquivIdentity AmbientWord).symm.injective
  rw [definition514GeneralProjectedComponentWordPortEquiv_owner M Hprev context ambientLabels
    z0 certificate part componentLabels regular bottom,
    definition514GeneralProjectedComponentWordPortEquiv_owner M Hprev context ambientLabels
      z0 certificate part componentLabels regular top]
  exact congrArg (fun line => (Embedding)
    ((physicalCollisionWordLineEquivIdentity LocalWord).symm line)) serial.2.2

private def mappedPresentation
    (atom : (LocalIncidence).Atom)
    (presentation : (LocalIncidence).Definition73AtomBranchPresentation atom) :
    (AmbientIncidence).Definition73AtomBranchPresentation ((AtomEquiv) atom).1 where
  bottomFirst := ((PortEquiv) presentation.bottomFirst).1
  bottomSecond := ((PortEquiv) presentation.bottomSecond).1
  topFirst := ((PortEquiv) presentation.topFirst).1
  topSecond := ((PortEquiv) presentation.topSecond).1
  bottomFirst_mem := (mappedPort_mem_side M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom presentation.bottomFirst .bottom).mpr presentation.bottomFirst_mem
  bottomSecond_mem := (mappedPort_mem_side M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom presentation.bottomSecond .bottom).mpr presentation.bottomSecond_mem
  topFirst_mem := (mappedPort_mem_side M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom presentation.topFirst .top).mpr presentation.topFirst_mem
  topSecond_mem := (mappedPort_mem_side M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom presentation.topSecond .top).mpr presentation.topSecond_mem
  bottomFirst_ne_second same :=
    presentation.bottomFirst_ne_second ((PortEquiv).injective (Subtype.ext same))
  topFirst_ne_second same :=
    presentation.topFirst_ne_second ((PortEquiv).injective (Subtype.ext same))
  first_serial := mappedPort_serial M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom _ _ presentation.first_serial
  second_serial := mappedPort_serial M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom _ _ presentation.second_serial
  bottom_exhaustive port member := by
    obtain ⟨sourcePort, equal⟩ := mappedPort_surjective_at_atom M Hprev context ambientLabels
      z0 certificate part componentLabels regular atom port
        (((AmbientIncidence).mem_bottomPortsAt _ _).mp member).1
    have sourceMember := (mappedPort_mem_side M Hprev context ambientLabels z0 certificate
      part componentLabels regular atom sourcePort .bottom).mp (equal.symm ▸ member)
    rcases presentation.bottom_exhaustive sourcePort sourceMember with first | second
    · exact Or.inl (equal.symm.trans (congrArg (fun p => ((PortEquiv) p).1) first))
    · exact Or.inr (equal.symm.trans (congrArg (fun p => ((PortEquiv) p).1) second))
  top_exhaustive port member := by
    obtain ⟨sourcePort, equal⟩ := mappedPort_surjective_at_atom M Hprev context ambientLabels
      z0 certificate part componentLabels regular atom port
        (((AmbientIncidence).mem_topPortsAt _ _).mp member).1
    have sourceMember := (mappedPort_mem_side M Hprev context ambientLabels z0 certificate
      part componentLabels regular atom sourcePort .top).mp (equal.symm ▸ member)
    rcases presentation.top_exhaustive sourcePort sourceMember with first | second
    · exact Or.inl (equal.symm.trans (congrArg (fun p => ((PortEquiv) p).1) first))
    · exact Or.inr (equal.symm.trans (congrArg (fun p => ((PortEquiv) p).1) second))

local notation "Mapped" => mappedPresentation M Hprev context ambientLabels z0 certificate
  part componentLabels regular

private theorem mappedPresentation_incoming
    (atom : (LocalIncidence).Atom)
    (presentation : (LocalIncidence).Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d AmbientIncidence) :
    ((Mapped) atom presentation).incomingPhasePair state.1 =
      presentation.incomingPhasePair ((Pullback) state).1 := by
  change (state.1 ((AmbientIncidence).portEdge ((PortEquiv) presentation.bottomFirst).1),
    state.1 ((AmbientIncidence).portEdge ((PortEquiv) presentation.bottomSecond).1)) = _
  rw [definition514GeneralProjectedComponentWordPortEquiv_edge M Hprev context ambientLabels
    z0 certificate part componentLabels regular presentation.bottomFirst,
    definition514GeneralProjectedComponentWordPortEquiv_edge M Hprev context ambientLabels
      z0 certificate part componentLabels regular presentation.bottomSecond]; rfl

private theorem mappedPresentation_outgoing
    (atom : (LocalIncidence).Atom)
    (presentation : (LocalIncidence).Definition73AtomBranchPresentation atom)
    (state : Definition73AllEdgeRealAssociatedVariables d AmbientIncidence) :
    ((Mapped) atom presentation).outgoingPhasePair state.1 =
      presentation.outgoingPhasePair ((Pullback) state).1 := by
  change (state.1 ((AmbientIncidence).portEdge ((PortEquiv) presentation.topFirst).1),
    state.1 ((AmbientIncidence).portEdge ((PortEquiv) presentation.topSecond).1)) = _
  rw [definition514GeneralProjectedComponentWordPortEquiv_edge M Hprev context ambientLabels
    z0 certificate part componentLabels regular presentation.topFirst,
    definition514GeneralProjectedComponentWordPortEquiv_edge M Hprev context ambientLabels
      z0 certificate part componentLabels regular presentation.topSecond]; rfl

local notation "LocalPresentation" => physicalCollisionWordAtomBranchPresentationFamily LocalWord
local notation "AmbientPresentation" => physicalCollisionWordAtomBranchPresentationFamily AmbientWord

/-- Exact regular-contact constraint covariance on arbitrary ambient
states, through the literal component pullback and independently chosen
canonical word presentations. Both serial branches may swap together. -/
theorem definition514GeneralProjectedWord_regularContactStateSet_pullback_iff
    (state : Definition73AllEdgeRealAssociatedVariables d AmbientIncidence)
    (atom : (LocalIncidence).Atom) (testDiameter : ℝ) :
    (Pullback) state ∈ ((LocalPresentation) atom).definition73RegularContactStateSet testDiameter ↔
      state ∈ ((AmbientPresentation) ((AtomEquiv) atom).1).definition73RegularContactStateSet
        testDiameter := by
  have sameSet := definition73RegularContactStateSet_eq_of_presentation (d := d)
    (physicalCollisionWordRawIncidence_linePathWellFormed AmbientWord)
    ((Mapped) atom ((LocalPresentation) atom))
    ((AmbientPresentation) ((AtomEquiv) atom).1) testDiameter
  rw [← sameSet]
  simp only [definition73RegularContactStateSet, Set.mem_ofPred_eq]
  rw [mappedPresentation_incoming M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom ((LocalPresentation) atom) state,
    mappedPresentation_outgoing M Hprev context ambientLabels z0 certificate part
      componentLabels regular atom ((LocalPresentation) atom) state]; rfl

/-- The printed negative-part incoming flux is exactly preserved for
every state and every real test diameter, without a contact assumption. -/
theorem definition514GeneralProjectedWord_incomingFlux_pullback
    (state : Definition73AllEdgeRealAssociatedVariables d AmbientIncidence)
    (atom : (LocalIncidence).Atom) (testDiameter : ℝ) :
    definition73IncomingFlux testDiameter
        (((Pullback) state).2 atom,
          ((LocalPresentation) atom).incomingPhasePair ((Pullback) state).1) =
      definition73IncomingFlux testDiameter
        (state.2 ((AtomEquiv) atom).1,
          ((AmbientPresentation) ((AtomEquiv) atom).1).incomingPhasePair state.1) := by
  rw [← mappedPresentation_incoming M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom ((LocalPresentation) atom) state]
  rcases direct_or_simultaneouslySwapped
      (physicalCollisionWordRawIncidence_linePathWellFormed AmbientWord)
      ((Mapped) atom ((LocalPresentation) atom))
      ((AmbientPresentation) ((AtomEquiv) atom).1) with direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct state.1]; rfl
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
    exact definition73IncomingFlux_branchSwap testDiameter
      (state.2 ((AtomEquiv) atom).1,
        ((AmbientPresentation) ((AtomEquiv) atom).1).incomingPhasePair state.1)

/-- The genuine radial time-to-radius Jacobian factor is separately
preserved on every state. No off-contact identification with printed flux
is asserted, and no global derivative or integral is involved. -/
theorem definition514GeneralProjectedWord_radialFlux_pullback
    (state : Definition73AllEdgeRealAssociatedVariables d AmbientIncidence)
    (atom : (LocalIncidence).Atom) :
    let localIncoming := ((LocalPresentation) atom).incomingPhasePair ((Pullback) state).1
    let ambientIncoming :=
      ((AmbientPresentation) ((AtomEquiv) atom).1).incomingPhasePair state.1
    definition73RadialFlux (localIncoming.1.1 - localIncoming.2.1)
        (localIncoming.1.2 - localIncoming.2.2) (((Pullback) state).2 atom) =
      definition73RadialFlux (ambientIncoming.1.1 - ambientIncoming.2.1)
        (ambientIncoming.1.2 - ambientIncoming.2.2) (state.2 ((AtomEquiv) atom).1) := by
  dsimp only
  rw [← mappedPresentation_incoming M Hprev context ambientLabels z0 certificate part
    componentLabels regular atom ((LocalPresentation) atom) state]
  rcases direct_or_simultaneouslySwapped
      (physicalCollisionWordRawIncidence_linePathWellFormed AmbientWord)
      ((Mapped) atom ((LocalPresentation) atom))
      ((AmbientPresentation) ((AtomEquiv) atom).1) with direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct state.1]; rfl
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
    let incoming := ((AmbientPresentation) ((AtomEquiv) atom).1).incomingPhasePair state.1
    change definition73RadialFlux (incoming.2.1 - incoming.1.1)
        (incoming.2.2 - incoming.1.2) (state.2 ((AtomEquiv) atom).1) =
      definition73RadialFlux (incoming.1.1 - incoming.2.1)
        (incoming.1.2 - incoming.2.2) (state.2 ((AtomEquiv) atom).1)
    have positionSwap : incoming.2.1 - incoming.1.1 = -(incoming.1.1 - incoming.2.1) := by module
    have velocitySwap : incoming.2.2 - incoming.1.2 = -(incoming.1.2 - incoming.2.2) := by module
    rw [positionSwap, velocitySwap, definition73RadialFlux_neg_neg]

end

end Boltzmann.HardSphere
