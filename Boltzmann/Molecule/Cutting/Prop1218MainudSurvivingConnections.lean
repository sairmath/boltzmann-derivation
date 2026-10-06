module

public import Boltzmann.Molecule.Cutting.Prop1218MainudComponentBounds
public import Boltzmann.Molecule.Cutting.Prop1218StageOneCharge

/-!
# Surviving original UD endpoints after the actual upper execution

Every original crossing segment is broken in a state contained in lower.
A surviving endpoint is therefore degree three when that state is proper.
Two original UD connections cannot have the same surviving endpoint: its
unique fixed port would place them on the same original maximal segment,
which has at most one UD crossing. This gives the genuine finite injection
from retained original good connections to surviving degree-three atoms.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem crossing_broken {U : M.proposition1217UD}
    {S : Finset M.Atom} (inside : S ⊆ U.lower) {e : M.Edge} {r : M.Atom}
    (endpoint : M.proposition1217LowerEndpoint U e r) : ¬ M.SegmentIntact S e := by
  obtain ⟨_, a, upper, via⟩ := endpoint
  intro intact
  exact Finset.disjoint_left.mp U.disjoint_parts upper
    (inside (intact (p1218_endpoints_mem_segmentAtoms via).1))

/-- Once upper is gone, a surviving original lower endpoint has a fixed
port on its broken crossing segment. Actual properness forces degree three. -/
theorem p1218_mainud_surviving_lower_endpoint_three
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {e : M.Edge} {r : M.Atom} (endpoint : M.proposition1217LowerEndpoint U e r)
    (alive : r ∈ S) : M.degreeIn S r = 3 := by
  have fixed := M.r106_fixedPortsIn_nonempty_of_segment_broken path
    (crossing_broken inside endpoint) (p1218_lowerEndpoint_mem_segmentAtoms endpoint)
  have degree := M.r106_degreeIn_le_three_of_fixedPortsIn_nonempty top bottom fixed
  rcases proper.2.1 r alive with three | four
  · exact three
  · omega

/-- Distinct original UD edges have distinct surviving lower endpoints.
Their edge identities are recovered from the unique fixed port at the
actual degree-three atom and the original no-reverse crossing law. -/
theorem p1218_mainud_surviving_lower_endpoint_injective
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S)
    {e f : M.Edge} (first : M.proposition1217IsUDConnection U e)
    (last : M.proposition1217IsUDConnection U f)
    {r : M.Atom} (firstEnd : M.proposition1217LowerEndpoint U e r)
    (lastEnd : M.proposition1217LowerEndpoint U f r) (alive : r ∈ S) : e = f := by
  have three := p1218_mainud_surviving_lower_endpoint_three path top bottom inside proper firstEnd alive
  have total := M.degreeIn_add_card_fixedPortsIn top bottom S r
  have one : (M.fixedPortsIn S r).card ≤ 1 := by omega
  obtain ⟨p, ownerP, segmentP, fixedP⟩ := M.r106_exists_fixed_port_of_segment_broken path
    (crossing_broken inside firstEnd) (p1218_lowerEndpoint_mem_segmentAtoms firstEnd)
  obtain ⟨q, ownerQ, segmentQ, fixedQ⟩ := M.r106_exists_fixed_port_of_segment_broken path
    (crossing_broken inside lastEnd) (p1218_lowerEndpoint_mem_segmentAtoms lastEnd)
  have equal : p = q := Finset.card_le_one.mp one p
    ((M.mem_fixedPortsIn S r p).mpr ⟨ownerP, fixedP⟩) q
    ((M.mem_fixedPortsIn S r q).mpr ⟨ownerQ, fixedQ⟩)
  rw [equal] at segmentP
  exact p1218_udConnection_eq_of_sameMaximalOvSegment path noReverse first last
    (segmentP.trans (M.sameMaximalOvSegment_symm segmentQ))

/-- The original good connections whose actual lower endpoints survive
inject into actual surviving degree-three atoms. The original edge set is
filtered by survival, and neither endpoint distinctness nor a count bound
is assumed. This applies to the same MAINUD remainder from its trace. -/
theorem p1218_mainud_retained_goodUD_card_le_degreeThree
    (path : M.LinePathWellFormed) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S : Finset M.Atom} (inside : S ⊆ U.lower)
    (proper : M.proposition1218StageThreeOvProper hbond S S) :
    ((M.proposition1218GoodUDConnections U).filter fun e =>
      ∃ r ∈ S, M.proposition1217LowerEndpoint U e r).card ≤
        (S.filter fun r => M.degreeIn S r = 3).card := by
  classical
  let E := (M.proposition1218GoodUDConnections U).filter fun e =>
    ∃ r ∈ S, M.proposition1217LowerEndpoint U e r
  let Z := S.filter fun r => M.degreeIn S r = 3
  have witness (e : ↥E) : ∃ r ∈ S, M.proposition1217LowerEndpoint U e.val r :=
    (Finset.mem_filter.mp e.property).2
  let f (e : ↥E) : ↥Z := ⟨Classical.choose (witness e), Finset.mem_filter.mpr
    ⟨(Classical.choose_spec (witness e)).1,
      p1218_mainud_surviving_lower_endpoint_three path top bottom inside proper
        (Classical.choose_spec (witness e)).2 (Classical.choose_spec (witness e)).1⟩⟩
  have endpoint (e : ↥E) : M.proposition1217LowerEndpoint U e.val (f e).val :=
    (Classical.choose_spec (witness e)).2
  have connection (e : ↥E) : M.proposition1217IsUDConnection U e.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp e.property).1).2.1
  have injective : Function.Injective f := by
    intro e g equal
    have atoms : (f e).val = (f g).val := congrArg Subtype.val equal
    apply Subtype.ext
    exact p1218_mainud_surviving_lower_endpoint_injective path top bottom noReverse inside proper
      (connection e) (connection g) (endpoint e) (atoms.symm ▸ endpoint g)
      (Finset.mem_filter.mp (f e).property).1
  exact Finset.card_le_card_of_injective injective

end Boltzmann.Molecule.RawIncidence
