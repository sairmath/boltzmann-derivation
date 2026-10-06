module

public import Boltzmann.Molecule.Definition73CompatibleOutputInsertion

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: covariance of compatible output insertion

Two atom-branch presentations differ, when they differ at all, by one
simultaneous exchange of their bottom and top branches.  For the output
insertion layer this exchange must act on the ordered outgoing phase pair by
`Prod.swap`, while leaving the underlying literal star-edge configuration
unchanged.  This file records that action on the C330 compatibility predicate,
the C331 ambient and compatible-subtype carriers, and the actual star/fixed
insertion maps.

The resulting insertion equality is conditional on the explicit carrier
equivalence: it compares the first insertion at `source` with the second
insertion at the source whose ordered output pair has been swapped.  It is not
an unconditional equality of ordered representations and is not a statement
about equality of pushforward measures.

There is no measure-preservation claim, no local-kernel support theorem, no
product over atoms, no shared-bond independence or composition order, and no
Cutting dependency.
-/

namespace Boltzmann.Molecule

open MeasureTheory Classical

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## Symmetry and literal top-edge covariance -/

/-- Simultaneous branch exchange is symmetric. -/
theorem simultaneouslySwapped_symm
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second) :
    SimultaneouslySwapped second first :=
  ⟨swapped.2.1.symm, swapped.1.symm,
    swapped.2.2.2.symm, swapped.2.2.1.symm⟩

/-- Simultaneous branch exchange preserves the proposition that both literal
top edges belong to `E_*`. -/
theorem topEdgesIntegrated_iff_of_simultaneouslySwapped
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second) :
    first.Definition73TopEdgesIntegrated ↔
      second.Definition73TopEdgesIntegrated := by
  rcases swapped with ⟨-, -, hTopFirst, hTopSecond⟩
  unfold Definition73TopEdgesIntegrated
  rw [hTopFirst, hTopSecond]
  exact and_comm

/-- The first `E_*` output coordinate of the first presentation is literally
the second `E_*` output coordinate of the swapped presentation. -/
theorem firstTopStarEdge_eq_secondTopStarEdge_of_simultaneouslySwapped
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hintegrated : first.Definition73TopEdgesIntegrated) :
    first.firstTopStarEdge hintegrated =
      second.secondTopStarEdge
        ((topEdgesIntegrated_iff_of_simultaneouslySwapped swapped).mp
          hintegrated) := by
  apply Subtype.ext
  exact congrArg M.portEdge swapped.2.2.1

/-- The second `E_*` output coordinate of the first presentation is literally
the first `E_*` output coordinate of the swapped presentation. -/
theorem secondTopStarEdge_eq_firstTopStarEdge_of_simultaneouslySwapped
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hintegrated : first.Definition73TopEdgesIntegrated) :
    first.secondTopStarEdge hintegrated =
      second.firstTopStarEdge
        ((topEdgesIntegrated_iff_of_simultaneouslySwapped swapped).mp
          hintegrated) := by
  apply Subtype.ext
  exact congrArg M.portEdge swapped.2.2.2

/-! ## Fixed-compatibility covariance -/

/-- Fixed-output compatibility is covariant under the required ordered-pair
swap.  The fixed block itself is not reindexed because both presentations use
the same literal raw edge carrier. -/
theorem outgoingPairCompatibleWithFixed_iff_of_simultaneouslySwapped
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d) :
    first.Definition73OutgoingPairCompatibleWithFixed zFixed outgoing ↔
      second.Definition73OutgoingPairCompatibleWithFixed zFixed
        (Prod.swap outgoing) := by
  rcases swapped with ⟨-, -, hTopFirst, hTopSecond⟩
  unfold Definition73OutgoingPairCompatibleWithFixed
  simp only [Prod.swap]
  rw [← hTopSecond, ← hTopFirst]
  exact and_comm

/-! ## Explicit ambient and compatible-carrier swaps -/

/-- On the ambient C331 carrier, branch exchange swaps only the ordered local
output pair and retains the original star-edge phase tuple. -/
def outgoingStarAmbientBranchSwap (d : ℕ) (M : RawIncidence) :
    Definition73OutgoingStarAmbient d M ≃ᵐ
      Definition73OutgoingStarAmbient d M :=
  MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
    (MeasurableEquiv.refl (Definition73StarPhaseConfiguration d M))

@[simp]
theorem outgoingStarAmbientBranchSwap_apply {d : ℕ}
    (source : Definition73OutgoingStarAmbient d M) :
    outgoingStarAmbientBranchSwap d M source =
      (Prod.swap source.1, source.2) :=
  rfl

@[simp]
theorem outgoingStarAmbientBranchSwap_involutive {d : ℕ}
    (source : Definition73OutgoingStarAmbient d M) :
    outgoingStarAmbientBranchSwap d M
        (outgoingStarAmbientBranchSwap d M source) = source := by
  rcases source with ⟨⟨first, second⟩, zStar⟩
  rfl

/-- The ambient branch swap pulls the second presentation's compatibility
locus back to the first presentation's compatibility locus. -/
theorem compatibleOutgoingStarSet_preimage_ambientBranchSwap
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    outgoingStarAmbientBranchSwap d M ⁻¹'
        second.compatibleOutgoingStarSet zFixed =
      first.compatibleOutgoingStarSet zFixed := by
  ext source
  change
    second.Definition73OutgoingPairCompatibleWithFixed zFixed
        (Prod.swap source.1) ↔
      first.Definition73OutgoingPairCompatibleWithFixed zFixed source.1
  exact
    (outgoingPairCompatibleWithFixed_iff_of_simultaneouslySwapped
      swapped zFixed source.1).symm

/-- The exact compatible subtypes for simultaneously swapped presentations
are measurably equivalent.  Its underlying ambient action is precisely
`(outgoing, zStar) |-> (swap outgoing, zStar)`. -/
def compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    first.Definition73CompatibleOutgoingStarSource zFixed ≃ᵐ
      second.Definition73CompatibleOutgoingStarSource zFixed where
  toEquiv :=
    { toFun := fun source ↦
        ⟨outgoingStarAmbientBranchSwap d M source.1,
          (outgoingPairCompatibleWithFixed_iff_of_simultaneouslySwapped
            swapped zFixed source.1.1).mp source.2⟩
      invFun := fun source ↦
        ⟨outgoingStarAmbientBranchSwap d M source.1,
          (outgoingPairCompatibleWithFixed_iff_of_simultaneouslySwapped
            (simultaneouslySwapped_symm swapped) zFixed source.1.1).mp
              source.2⟩
      left_inv := fun source ↦ by
        apply Subtype.ext
        exact outgoingStarAmbientBranchSwap_involutive source.1
      right_inv := fun source ↦ by
        apply Subtype.ext
        exact outgoingStarAmbientBranchSwap_involutive source.1 }
  measurable_toFun :=
    ((outgoingStarAmbientBranchSwap d M).measurable.comp
      measurable_subtype_coe).subtype_mk
  measurable_invFun :=
    ((outgoingStarAmbientBranchSwap d M).measurable.comp
      measurable_subtype_coe).subtype_mk

@[simp]
theorem compatibleOutgoingStarSourceMeasurableEquiv_val
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : first.Definition73CompatibleOutgoingStarSource zFixed) :
    (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
      swapped zFixed source).1 =
        outgoingStarAmbientBranchSwap d M source.1 :=
  rfl

/-- The compatible-carrier equivalence swaps the proposed outgoing pair. -/
@[simp]
theorem compatibleOutgoingPair_compatibleSourceSwap
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : first.Definition73CompatibleOutgoingStarSource zFixed) :
    compatibleOutgoingPair
        (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
          swapped zFixed source) =
      Prod.swap (compatibleOutgoingPair source) :=
  rfl

/-- The compatible-carrier equivalence leaves the original literal star
configuration unchanged. -/
@[simp]
theorem compatibleOriginalStarPhase_compatibleSourceSwap
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : first.Definition73CompatibleOutgoingStarSource zFixed) :
    compatibleOriginalStarPhase
        (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
          swapped zFixed source) =
      compatibleOriginalStarPhase source :=
  rfl

/-- The explicit compatible-carrier swap is involutive. -/
@[simp]
theorem compatibleOutgoingStarSourceMeasurableEquiv_symm_apply_apply
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : first.Definition73CompatibleOutgoingStarSource zFixed) :
    (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
      swapped zFixed).symm
        (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
          swapped zFixed source) = source :=
  (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
    swapped zFixed).left_inv source

/-- In the full case, the ambient-to-compatible bridges commute with the
explicit branch-swap equivalences. -/
theorem fullOutgoingStarAmbientMeasurableEquivCompatible_commutes
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hfull : M.IsFull)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : Definition73OutgoingStarAmbient d M) :
    compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
        swapped zFixed
        (first.fullOutgoingStarAmbientMeasurableEquivCompatible hfull
          zFixed source) =
      second.fullOutgoingStarAmbientMeasurableEquivCompatible hfull zFixed
        (outgoingStarAmbientBranchSwap d M source) := by
  apply Subtype.ext
  rfl

/-! ## Actual star-update covariance -/

/-- Two updates of distinct literal raw-edge coordinates commute on the star
phase carrier.  This is the edge-level fact needed below; it does not say
that updates belonging to arbitrary atoms are independent. -/
theorem definition73UpdateStarPhaseAtRawEdge_comm {d : ℕ}
    (zStar : Definition73StarPhaseConfiguration d M)
    (firstEdge secondEdge : M.Edge)
    (firstValue secondValue : PhasePoint d)
    (hne : firstEdge ≠ secondEdge) :
    definition73UpdateStarPhaseAtRawEdge
        (definition73UpdateStarPhaseAtRawEdge zStar firstEdge firstValue)
        secondEdge secondValue =
      definition73UpdateStarPhaseAtRawEdge
        (definition73UpdateStarPhaseAtRawEdge zStar secondEdge secondValue)
        firstEdge firstValue := by
  funext edge
  by_cases hfirst : edge.1 = firstEdge
  · simp [definition73UpdateStarPhaseAtRawEdge, hfirst, hne]
  · by_cases hsecond : edge.1 = secondEdge
    · simp [definition73UpdateStarPhaseAtRawEdge, hsecond, hne.symm]
    · simp [definition73UpdateStarPhaseAtRawEdge, hfirst, hsecond]

/-- Swapping both the presentation and the ordered outgoing pair leaves the
actual updated literal star configuration unchanged.  The equality is
obtained by swapping the order of two distinct raw-edge updates. -/
theorem insertOutgoingStarPhase_eq_of_simultaneouslySwapped
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (outgoing : PhasePoint d × PhasePoint d)
    (hfirstCompatible :
      first.Definition73OutgoingPairCompatibleWithFixed zFixed outgoing)
    (hsecondCompatible :
      second.Definition73OutgoingPairCompatibleWithFixed zFixed
        (Prod.swap outgoing))
    (zStar : Definition73StarPhaseConfiguration d M) :
    first.insertOutgoingStarPhase hpath zFixed outgoing hfirstCompatible
        zStar =
      second.insertOutgoingStarPhase hpath zFixed (Prod.swap outgoing)
        hsecondCompatible zStar := by
  unfold insertOutgoingStarPhase
  simp only [Prod.swap]
  have hEdgeFirst :
      M.portEdge first.topFirst = M.portEdge second.topSecond :=
    congrArg M.portEdge swapped.2.2.1
  have hEdgeSecond :
      M.portEdge first.topSecond = M.portEdge second.topFirst :=
    congrArg M.portEdge swapped.2.2.2
  rw [← hEdgeSecond, ← hEdgeFirst]
  exact definition73UpdateStarPhaseAtRawEdge_comm zStar
    (M.portEdge first.topFirst) (M.portEdge first.topSecond)
    outgoing.1 outgoing.2 (first.topEdge_ne hpath)

/-! ## C331 insertion and readback covariance -/

/-- C331's updated star phase commutes with the explicit compatible-source
swap. -/
theorem insertedCompatibleStarPhase_eq_of_simultaneouslySwapped
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : first.Definition73CompatibleOutgoingStarSource zFixed) :
    first.insertedCompatibleStarPhase hpath zFixed source =
      second.insertedCompatibleStarPhase hpath zFixed
        (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
          swapped zFixed source) := by
  apply insertOutgoingStarPhase_eq_of_simultaneouslySwapped swapped hpath
    zFixed (compatibleOutgoingPair source)

/-- After transporting the compatible source, both presentations produce the
same literal all-edge configuration in the same fixed-parameter fiber.  This
is equality after the explicit ordered carrier swap, not unconditional
presentation equality. -/
theorem insertCompatibleOutgoingIntoFixedFiber_eq_of_simultaneouslySwapped
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : first.Definition73CompatibleOutgoingStarSource zFixed) :
    first.insertCompatibleOutgoingIntoFixedFiber hpath zFixed source =
      second.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
        (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
          swapped zFixed source) := by
  apply Subtype.ext
  change
    definition73GlueFixedPhase d M zFixed
        (first.insertedCompatibleStarPhase hpath zFixed source) =
      definition73GlueFixedPhase d M zFixed
        (second.insertedCompatibleStarPhase hpath zFixed
          (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
            swapped zFixed source))
  rw [insertedCompatibleStarPhase_eq_of_simultaneouslySwapped swapped]

/-- The two C331 readback coordinates transform by the required ordered pair
swap when the compatible source is transported. -/
theorem outgoingPhasePair_insertCompatible_covariant
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (source : first.Definition73CompatibleOutgoingStarSource zFixed) :
    second.outgoingPhasePair
        (second.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
          (compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
            swapped zFixed source)).1 =
      Prod.swap
        (first.outgoingPhasePair
          (first.insertCompatibleOutgoingIntoFixedFiber hpath zFixed
            source).1) := by
  rw [second.outgoingPhasePair_insertCompatibleOutgoingIntoFixedFiber,
    first.outgoingPhasePair_insertCompatibleOutgoingIntoFixedFiber,
    compatibleOutgoingPair_compatibleSourceSwap]

/-- The fixed-fiber insertion square commutes pointwise with the explicit
compatible-source equivalence and the identity map on the literal target
fiber. -/
theorem insertCompatibleOutgoingIntoFixedFiber_commuting_square
    {d : ℕ}
    {first second : M.Definition73AtomBranchPresentation atom}
    (swapped : SimultaneouslySwapped first second)
    (hpath : M.LinePathWellFormed)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    first.insertCompatibleOutgoingIntoFixedFiber hpath zFixed =
      second.insertCompatibleOutgoingIntoFixedFiber hpath zFixed ∘
        compatibleOutgoingStarSourceMeasurableEquivOfSimultaneouslySwapped
          swapped zFixed := by
  funext source
  exact insertCompatibleOutgoingIntoFixedFiber_eq_of_simultaneouslySwapped
    swapped hpath zFixed source

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
