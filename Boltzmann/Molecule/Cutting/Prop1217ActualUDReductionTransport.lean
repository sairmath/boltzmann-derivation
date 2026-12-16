module

public import Boltzmann.Molecule.Cutting.UDMolecule
public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# The actual Proposition 12.15 UD object supplies the Section 13 representation

The surviving state, upper and lower carriers are unchanged. The full-upper
count is transported from its finite filter to the exact subtype count.
Selected surviving bond witnesses are sent injectively to their underlying
edges, retaining their exact number, actual endpoints, lower connectivity
and degrees in the same state. The original Proposition 12.15 predicates
therefore supply Reduction 2 without caller-provided target fields.

This representation bridge does not construct or reprove the physical
Option 1 execution or its source predicates. It can be applied to the
already produced opt1UDMolecule and those original producer conclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence} {hbond : M.BondOrientationWellFormed}

/-- Keep the exact surviving state and the exact upper/lower atom sets. -/
def UDMolecule.toProposition1217UD (U : M.UDMolecule hbond) :
    M.proposition1217UD where
  state := U.carrier
  upper := U.up
  lower := U.down
  union_eq := rfl
  disjoint_parts := U.disjoint

/-- The representation change preserves all three original carriers literally. -/
theorem q1217_udSource_carriers (U : M.UDMolecule hbond) :
    U.toProposition1217UD.state = U.carrier ∧
      U.toProposition1217UD.upper = U.up ∧
      U.toProposition1217UD.lower = U.down :=
  ⟨rfl, rfl, rfl⟩

/-- The actual source UD structure proves the canonical target predicate. -/
theorem q1217_udSource_canonical (U : M.UDMolecule hbond) :
    M.proposition1217IsCanonicalUD hbond U.toProposition1217UD :=
  ⟨⟨U.upForest, U.downForest, U.upNoDegreeTwo, U.downNoDegreeTwo,
      U.downNotParentOfUp⟩, U.upNoCTopFixedEnd, U.downNoCBottomFixedEnd⟩

/-- Both lower-component relations use the same carrier and the same paths. -/
theorem q1217_udSource_sameLowerComponent (U : M.UDMolecule hbond)
    (a b : M.Atom) :
    M.proposition1217SameLowerComponent U.toProposition1217UD a b ↔
      U.SameDownComponent a b :=
  Iff.rfl

/-- The finite full-component filter and subtype count are exactly equal. -/
theorem q1217_udSource_fullComponentNumber (U : M.UDMolecule hbond) :
    M.proposition1217FullComponentNumber U.toProposition1217UD =
      U.fullUpComponentNumber := by
  classical
  change Nat.card {c : M.BondComponent U.up // U.IsFullUpComponent c} =
    (Finset.univ.filter U.IsFullUpComponent).card
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype U.IsFullUpComponent

/-- A certified source bond is a target UD connection exactly when it survives
and joins the same source upper/lower carriers. -/
theorem q1217_udSource_isConnection_iff (U : M.UDMolecule hbond)
    (e : M.BondEdge) :
    M.proposition1217IsUDConnection U.toProposition1217UD e.1 ↔
      U.IsConnection e := by
  constructor
  · rintro ⟨intact, a, upper, b, lower, via | via⟩
    · have parent : a = hbond.parentAtom e := hbond.eq_parentAtom_of_parentVia via
      have child : b = hbond.childAtom e := hbond.eq_childAtom_of_parentVia via
      exact ⟨intact, Or.inl ⟨parent ▸ upper, child ▸ lower⟩⟩
    · have parent : b = hbond.parentAtom e := hbond.eq_parentAtom_of_parentVia via
      have child : a = hbond.childAtom e := hbond.eq_childAtom_of_parentVia via
      exact ⟨intact, Or.inr ⟨parent ▸ lower, child ▸ upper⟩⟩
  · intro connection
    obtain ⟨upper, lower⟩ := UDMolecule.ud_isConnection_orientation connection
    exact ⟨connection.1, hbond.parentAtom e, upper, hbond.childAtom e, lower,
      Or.inl (hbond.parentVia_endpoints e)⟩

/-- The lower endpoint remains the actual child of the surviving bond. -/
theorem q1217_udSource_lowerEndpoint (U : M.UDMolecule hbond)
    {e : M.BondEdge} (connection : U.IsConnection e) :
    M.proposition1217LowerEndpoint U.toProposition1217UD e.1
      (hbond.childAtom e) := by
  obtain ⟨upper, lower⟩ := UDMolecule.ud_isConnection_orientation connection
  exact ⟨lower, hbond.parentAtom e, upper, Or.inl (hbond.parentVia_endpoints e)⟩

/-- An actual connection with the source goodness property has target
goodness, with the same second bond or the same degree-three atom. -/
theorem q1217_udSource_goodConnection (U : M.UDMolecule hbond)
    {e : M.BondEdge} (connection : U.IsConnection e)
    (good : U.IsGoodConnection e) :
    M.proposition1217IsGoodUDConnection U.toProposition1217UD e.1 := by
  refine ⟨(q1217_udSource_isConnection_iff U e).mpr connection, ?_⟩
  rcases good with ⟨f, different, fConnection, connected⟩ | ⟨a, degree, connected⟩
  · refine Or.inl ⟨f.1, ?_, (q1217_udSource_isConnection_iff U f).mpr fConnection,
      hbond.childAtom e, hbond.childAtom f,
      q1217_udSource_lowerEndpoint U connection,
      q1217_udSource_lowerEndpoint U fConnection, ?_⟩
    · exact fun equal => different (Subtype.ext equal)
    · exact connected
  · exact Or.inr ⟨hbond.childAtom e, q1217_udSource_lowerEndpoint U connection,
      a, UDMolecule.ud_sameDownComponent_symm connected, degree⟩

/-- Forgetting only the bond certificate gives the exact finite edge witness. -/
noncomputable def q1217_udSource_connectionImage (T : Finset M.BondEdge) :
    Finset M.Edge := by
  classical
  exact T.image fun e => e.1

/-- The projection from certified bonds is injective, so no counted witness
is lost in the finite image. -/
theorem q1217_udSource_connectionImage_card (T : Finset M.BondEdge) :
    (q1217_udSource_connectionImage T).card = T.card := by
  classical
  change (T.image fun e => e.1).card = T.card
  exact Finset.card_image_of_injective T Subtype.val_injective

/-- Transport an actual selected source witness, preserving its exact count
and each member's goodness rather than assuming a target witness. -/
theorem q1217_udSource_connectionImage_good (U : M.UDMolecule hbond)
    (T : Finset M.BondEdge) (subset : T ⊆ U.udConnections)
    (good : ∀ e ∈ T, U.IsGoodConnection e) :
    ∀ e ∈ q1217_udSource_connectionImage T,
      M.proposition1217IsGoodUDConnection U.toProposition1217UD e := by
  classical
  intro e member
  obtain ⟨b, selected, rfl⟩ := Finset.mem_image.mp member
  exact q1217_udSource_goodConnection U
    ((U.ud_mem_udConnections b).mp (subset selected)) (good b selected)

/-- The existing Proposition 12.15 connection producer supplies Reduction
2's numerical witness with the same rho and no cardinality loss. -/
theorem q1217_udSource_connectionBound (U : M.UDMolecule hbond)
    {rho3 : ℝ} (bound : U.UDConnectionBound rho3) :
    ∃ E : Finset M.Edge, rho3 / 4 ≤ (E.card : ℝ) ∧
      ∀ e ∈ E, M.proposition1217IsGoodUDConnection U.toProposition1217UD e := by
  obtain ⟨T, subset, count, good⟩ := bound
  refine ⟨q1217_udSource_connectionImage T, ?_,
    q1217_udSource_connectionImage_good U T subset good⟩
  simpa only [q1217_udSource_connectionImage_card] using count

/-- The actual component-wise alternative yields the atom-wise target
condition using its surviving bonds and the same component class. -/
theorem q1217_udSource_lowerComponents (U : M.UDMolecule hbond)
    (alternative : U.DownComponentAlternative) :
    M.proposition1217LowerComponentsCondition U.toProposition1217UD := by
  classical
  intro b member
  let c : M.BondComponent U.down := M.atomBondComponent U.down ⟨b, member⟩
  have bIn : b ∈ M.componentOfClass U.down c := by
    rw [M.mem_componentOfClass]
    exact ⟨member, rfl⟩
  rcases alternative c with two | ⟨one, a, aIn, degree⟩
  · obtain ⟨e, eIn, f, fIn, different⟩ := Finset.one_lt_card.mp (by omega :
        1 < (M.udIntactBondsBetween hbond U.carrier
          (M.componentOfClass U.down c) U.up).card)
    obtain ⟨eConnection, eDown⟩ := UDMolecule.ud_connection_of_mem_udIntactBondsBetween eIn
    obtain ⟨fConnection, fDown⟩ := UDMolecule.ud_connection_of_mem_udIntactBondsBetween fIn
    refine Or.inl ⟨e.1, f.1, ?_, ⟨hbond.childAtom e,
      q1217_udSource_lowerEndpoint U eConnection, ?_⟩, hbond.childAtom f,
      q1217_udSource_lowerEndpoint U fConnection, ?_⟩
    · exact fun equal => different (Subtype.ext equal)
    · exact U.ud_sameDownComponent_of_mem_componentOfClass eDown bIn
    · exact U.ud_sameDownComponent_of_mem_componentOfClass fDown bIn
  · obtain ⟨e, eIn⟩ := Finset.card_pos.mp (by omega :
        0 < (M.udIntactBondsBetween hbond U.carrier
          (M.componentOfClass U.down c) U.up).card)
    obtain ⟨connection, down⟩ := UDMolecule.ud_connection_of_mem_udIntactBondsBetween eIn
    exact Or.inr ⟨⟨e.1, hbond.childAtom e, q1217_udSource_lowerEndpoint U connection,
      U.ud_sameDownComponent_of_mem_componentOfClass down bIn⟩,
      a, U.ud_sameDownComponent_of_mem_componentOfClass aIn bIn, degree⟩

/-- Feed the original Proposition 12.15 source conclusions into Reduction 2.
All target fields are proved here; the physical producers remain upstream. -/
theorem q1217_udSource_reductionTwo (U : M.UDMolecule hbond)
    {rho3 cFive : ℝ} (full : U.FullUpComponentBound cFive rho3)
    (alternative : U.DownComponentAlternative) (connections : U.UDConnectionBound rho3) :
    M.proposition1217ReductionTwo hbond U.toProposition1217UD rho3 cFive := by
  refine ⟨q1217_udSource_canonical U, ?_, q1217_udSource_lowerComponents U alternative,
    q1217_udSource_connectionBound U connections⟩
  change (U.fullUpComponentNumber : ℝ) ≤ 10 * cFive⁻¹ * rho3 at full
  simpa only [q1217_udSource_fullComponentNumber] using full

end Boltzmann.Molecule.RawIncidence
