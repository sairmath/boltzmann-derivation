module

public import Boltzmann.HardSphere.GeneralProjectedWordSideIncidence

/-!
# Exact raw ports of general projected collision words

Locked source: arXiv:2408.07818v3, Definitions 3.1(1a)--(2),
3.5, 3.7--3.8, the final all-O-deletion paragraph of Definition 3.17,
and Definition 5.14.

This equivalence uses the ACTUAL raw port carriers. Its ambient target is
all ports at the already identified actual component-time atom fiber.
The proved side-incidence square supplies the forward port, and the
existing word port-fiber theorem proves that edge and side determine it
uniquely. The exact unordered physical pair reader proves that every port
at a selected ambient atom belongs to an embedded physical particle, so
the SAME edge map can be inverted for surjectivity.

The three stored raw maps commute with the SAME existing atom and edge
equivalences, and the literal physical owner is preserved. Independent
ordered collision witnesses may swap Boolean slots; no slot alignment or
new port premise is assumed. Empty words and untouched lines are retained.

This is a raw-incidence port result between the two actual C-only collision
words of a general prescribed trajectory and its projection. It does not
identify the original O-containing owner with a BASE restriction, construct
layer or initial-link data, or prove local-oracle acceptance or flow
factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem wordPort_eq_of_edge_side
    {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
    {first second : (physicalCollisionWordRawIncidence word).Port}
    (edges : (physicalCollisionWordRawIncidence word).portEdge first =
      (physicalCollisionWordRawIncidence word).portEdge second)
    (sides : (physicalCollisionWordRawIncidence word).portSide first =
      (physicalCollisionWordRawIncidence word).portSide second) : first = second := by
  have atMost (edge : (physicalCollisionWordRawIncidence word).Edge) (side : Side) :
      ((physicalCollisionWordRawIncidence word).portsOfEdgeOnSide edge side).card ≤ 1 := by
    obtain ⟨gap, rfl⟩ := (physicalCollisionWordEdgeEquivIdentity word).surjective edge
    rw [physicalCollisionWordRawIncidence_portsOfEdgeOnSide_card]
    split_ifs <;> omega
  exact (Finset.card_le_one.mp (atMost
    ((physicalCollisionWordRawIncidence word).portEdge first)
    ((physicalCollisionWordRawIncidence word).portSide first))) first
      (((physicalCollisionWordRawIncidence word).mem_portsOfEdgeOnSide _ _ _).mpr ⟨rfl, rfl⟩)
      second
      (((physicalCollisionWordRawIncidence word).mem_portsOfEdgeOnSide _ _ _).mpr
        ⟨edges.symm, sides.symm⟩)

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

private theorem selectedAmbientPort_owner_mem
    (port : (AmbientIncidence).Port)
    (internal : regular.strictPastCollisionWordAtomTime ((AmbientIncidence).portAtom port) ∈
      definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
        certificate.trajectory part) :
    (physicalCollisionWordLineEquivIdentity AmbientWord).symm
      ((AmbientIncidence).lineOfEdge ((AmbientIncidence).portEdge port)) ∈ Set.range Embedding := by
  obtain ⟨⟨event, slot, side⟩, rfl⟩ :=
    (physicalCollisionWordPortEquivIdentity AmbientWord).surjective port
  rw [physicalCollisionWordRawIncidence_portAtom_naming] at internal
  let sourceAtom := (AtomEquiv).symm
    ⟨physicalCollisionWordAtomEquivIdentity AmbientWord event, internal⟩
  have atomEq : ((AtomEquiv) sourceAtom).1 =
      physicalCollisionWordAtomEquivIdentity AmbientWord event :=
    congrArg Subtype.val ((AtomEquiv).apply_symm_apply
      ⟨physicalCollisionWordAtomEquivIdentity AmbientWord event, internal⟩)
  have pairEq := definition514GeneralProjectedComponentWordAtomEquiv_particlePair M Hprev
    context ambientLabels z0 certificate part componentLabels regular sourceAtom
  dsimp only at pairEq
  rw [atomEq, Equiv.symm_apply_apply] at pairEq
  have member : physicalCollisionWordParticipant AmbientWord event slot ∈
      Sym2.mk (physicalCollisionWordParticipant AmbientWord event false)
        (physicalCollisionWordParticipant AmbientWord event true) := by
    cases slot <;> simp
  rw [pairEq] at member
  obtain ⟨particle, _belongs, equal⟩ := Sym2.mem_map.mp member
  rw [physicalCollisionWordRawIncidence_port_owner, Equiv.symm_apply_apply]
  exact ⟨particle, equal⟩

private theorem projectedWordPort_exists (port : (LocalIncidence).Port) :
    ∃ mapped : (AmbientIncidence).Port,
      (AmbientIncidence).portAtom mapped = ((AtomEquiv) ((LocalIncidence).portAtom port)).1 ∧
      (AmbientIncidence).portSide mapped = (LocalIncidence).portSide port ∧
      (AmbientIncidence).portEdge mapped = ((EdgeEquiv) ((LocalIncidence).portEdge port)).1 := by
  apply ((AmbientIncidence).edgeAtAtomOnSide_iff _ _ _).mp
  apply (definition514GeneralProjectedComponentWord_edgeAtAtomOnSide_iff M Hprev context
    ambientLabels z0 certificate part componentLabels regular
    ((LocalIncidence).portAtom port) ((LocalIncidence).portEdge port)
    ((LocalIncidence).portSide port)).mpr
  exact ((LocalIncidence).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩

private def projectedWordPort (port : (LocalIncidence).Port) : (AmbientIncidence).Port :=
  Classical.choose (projectedWordPort_exists M Hprev context ambientLabels z0 certificate
    part componentLabels regular port)

private theorem projectedWordPort_spec (port : (LocalIncidence).Port) :
    (AmbientIncidence).portAtom
        (projectedWordPort M Hprev context ambientLabels z0 certificate part componentLabels
          regular port) = ((AtomEquiv) ((LocalIncidence).portAtom port)).1 ∧
      (AmbientIncidence).portSide
        (projectedWordPort M Hprev context ambientLabels z0 certificate part componentLabels
          regular port) = (LocalIncidence).portSide port ∧
      (AmbientIncidence).portEdge
        (projectedWordPort M Hprev context ambientLabels z0 certificate part componentLabels
          regular port) = ((EdgeEquiv) ((LocalIncidence).portEdge port)).1 :=
  Classical.choose_spec (projectedWordPort_exists M Hprev context ambientLabels z0 certificate
    part componentLabels regular port)

/-- A bijection of ACTUAL raw ports onto ALL ambient ports at the exact
component-time atom fiber. No replacement or quotient port carrier is used. -/
def definition514GeneralProjectedComponentWordPortEquiv :
    (LocalIncidence).Port ≃
      {port : (AmbientIncidence).Port //
        regular.strictPastCollisionWordAtomTime ((AmbientIncidence).portAtom port) ∈
          definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
            certificate.trajectory part} := by
  let forward := fun port : (LocalIncidence).Port =>
    (⟨projectedWordPort M Hprev context ambientLabels z0 certificate part componentLabels
      regular port, by
        rw [(projectedWordPort_spec M Hprev context ambientLabels z0 certificate part
          componentLabels regular port).1]
        exact ((AtomEquiv) ((LocalIncidence).portAtom port)).2⟩ :
      {port : (AmbientIncidence).Port //
        regular.strictPastCollisionWordAtomTime ((AmbientIncidence).portAtom port) ∈
          definition514ComponentCollisionTimes M Hprev epsilon ambientLabels
            certificate.trajectory part})
  apply Equiv.ofBijective forward
  constructor
  · intro first second equal
    have samePorts : projectedWordPort M Hprev context ambientLabels z0 certificate part
        componentLabels regular first =
      projectedWordPort M Hprev context ambientLabels z0 certificate part
        componentLabels regular second := congrArg Subtype.val equal
    have firstSpec := projectedWordPort_spec M Hprev context ambientLabels z0 certificate part
      componentLabels regular first
    have secondSpec := projectedWordPort_spec M Hprev context ambientLabels z0 certificate part
      componentLabels regular second
    apply wordPort_eq_of_edge_side LocalWord
    · apply (EdgeEquiv).injective
      apply Subtype.ext
      exact firstSpec.2.2.symm.trans
        ((congrArg (AmbientIncidence).portEdge samePorts).trans secondSpec.2.2)
    · exact firstSpec.2.1.symm.trans
        ((congrArg (AmbientIncidence).portSide samePorts).trans secondSpec.2.1)
  · rintro ⟨port, internal⟩
    let sourceAtom := (AtomEquiv).symm ⟨(AmbientIncidence).portAtom port, internal⟩
    have atomEq : ((AtomEquiv) sourceAtom).1 = (AmbientIncidence).portAtom port :=
      congrArg Subtype.val ((AtomEquiv).apply_symm_apply
        ⟨(AmbientIncidence).portAtom port, internal⟩)
    have ownerMem := selectedAmbientPort_owner_mem M Hprev context ambientLabels z0 certificate
      part componentLabels regular port internal
    let sourceEdge := (EdgeEquiv).symm ⟨(AmbientIncidence).portEdge port, ownerMem⟩
    have edgeEq : ((EdgeEquiv) sourceEdge).1 = (AmbientIncidence).portEdge port :=
      congrArg Subtype.val ((EdgeEquiv).apply_symm_apply
        ⟨(AmbientIncidence).portEdge port, ownerMem⟩)
    have incidence : (AmbientIncidence).EdgeAtAtomOnSide ((AtomEquiv) sourceAtom).1
        ((AmbientIncidence).portSide port) ((EdgeEquiv) sourceEdge).1 := by
      rw [atomEq, edgeEq]
      exact ((AmbientIncidence).edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, rfl, rfl, rfl⟩
    have localIncidence := (definition514GeneralProjectedComponentWord_edgeAtAtomOnSide_iff
      M Hprev context ambientLabels z0 certificate part componentLabels regular sourceAtom
      sourceEdge ((AmbientIncidence).portSide port)).mp incidence
    obtain ⟨sourcePort, _sourceAtomEq, sourceSideEq, sourceEdgeEq⟩ :=
      ((LocalIncidence).edgeAtAtomOnSide_iff _ _ _).mp localIncidence
    refine ⟨sourcePort, ?_⟩
    apply Subtype.ext
    apply wordPort_eq_of_edge_side AmbientWord
    · calc
        _ = ((EdgeEquiv) ((LocalIncidence).portEdge sourcePort)).1 :=
          (projectedWordPort_spec M Hprev context ambientLabels z0 certificate part
            componentLabels regular sourcePort).2.2
        _ = ((EdgeEquiv) sourceEdge).1 := by rw [sourceEdgeEq]
        _ = _ := edgeEq
    · exact (projectedWordPort_spec M Hprev context ambientLabels z0 certificate part
        componentLabels regular sourcePort).2.1.trans sourceSideEq

local notation "PortEquiv" => definition514GeneralProjectedComponentWordPortEquiv M Hprev
  context ambientLabels z0 certificate part componentLabels regular

/-- The actual port-to-atom square uses the SAME occurrence-based atom map. -/
theorem definition514GeneralProjectedComponentWordPortEquiv_atom
    (port : (LocalIncidence).Port) :
    (AmbientIncidence).portAtom ((PortEquiv) port).1 =
      ((AtomEquiv) ((LocalIncidence).portAtom port)).1 :=
  (projectedWordPort_spec M Hprev context ambientLabels z0 certificate part
    componentLabels regular port).1

/-- The actual port-to-edge square uses the SAME literal gap-edge map. -/
theorem definition514GeneralProjectedComponentWordPortEquiv_edge
    (port : (LocalIncidence).Port) :
    (AmbientIncidence).portEdge ((PortEquiv) port).1 =
      ((EdgeEquiv) ((LocalIncidence).portEdge port)).1 :=
  (projectedWordPort_spec M Hprev context ambientLabels z0 certificate part
    componentLabels regular port).2.2

/-- Every original bottom/top side is retained, even if participant slots swap. -/
theorem definition514GeneralProjectedComponentWordPortEquiv_side
    (port : (LocalIncidence).Port) :
    (AmbientIncidence).portSide ((PortEquiv) port).1 = (LocalIncidence).portSide port :=
  (projectedWordPort_spec M Hprev context ambientLabels z0 certificate part
    componentLabels regular port).2.1

/-- The complete physical owner reader commutes with the literal component
particle embedding, without identifying arbitrary first/second slots. -/
theorem definition514GeneralProjectedComponentWordPortEquiv_owner
    (port : (LocalIncidence).Port) :
    (physicalCollisionWordLineEquivIdentity AmbientWord).symm
      ((AmbientIncidence).lineOfEdge ((AmbientIncidence).portEdge ((PortEquiv) port).1)) =
      (Embedding) ((physicalCollisionWordLineEquivIdentity LocalWord).symm
        ((LocalIncidence).lineOfEdge ((LocalIncidence).portEdge port))) := by
  rw [definition514GeneralProjectedComponentWordPortEquiv_edge]
  exact definition514GeneralProjectedComponentWordEdgeEquiv_line M Hprev context ambientLabels
    z0 certificate part componentLabels regular ((LocalIncidence).portEdge port)

end

end Boltzmann.HardSphere
