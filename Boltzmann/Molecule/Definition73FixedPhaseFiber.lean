module

public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Definition 7.3 fixed-parameter phase fiber

This module keeps the fixed nonempty-end phase block as a supplied
parameter and identifies the variables on the literal integrated carrier
`E_*` with the corresponding fiber inside all-edge phase configurations.
The bridge is induced by the already proved star/fixed carrier partition; it
does not identify star configurations with unrestricted all-edge
configurations.

No measure on the fixed block is integrated here.  In particular, no ambient
product-volume or subtype-volume preservation statement is asserted for the
fixed slice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Classical

noncomputable section

/-- Glue a star-edge phase configuration to a supplied fixed-end phase block
through the exact measurable star/fixed partition equivalence. -/
def definition73GlueFixedPhase (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zStar : Definition73StarPhaseConfiguration d M) :
    Definition73AllEdgePhaseConfiguration d M :=
  definition73StarFixedPhaseMeasurableEquiv d M (zStar, zFixed)

/-- The inverse carrier partition sends a displayed star edge back to its
literal raw edge. -/
@[simp]
theorem definition73EdgeEquivStarSumFixed_symm_inl (M : RawIncidence)
    (edge : Definition73StarEdge M) :
    (definition73EdgeEquivStarSumFixed M).symm (Sum.inl edge) = edge.1 :=
  rfl

/-- The inverse carrier partition sends a displayed fixed edge back to its
literal raw edge. -/
@[simp]
theorem definition73EdgeEquivStarSumFixed_symm_inr (M : RawIncidence)
    (edge : Definition73FixedEdge M) :
    (definition73EdgeEquivStarSumFixed M).symm (Sum.inr edge) = edge.1 :=
  rfl

/-- On a genuine star edge, gluing returns the supplied integrated
coordinate. -/
@[simp]
theorem definition73GlueFixedPhase_apply_star (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : Definition73StarEdge M) :
    definition73GlueFixedPhase d M zFixed zStar edge.1 = zStar edge := by
  simpa [definition73GlueFixedPhase,
    definition73StarFixedPhaseMeasurableEquiv,
    MeasurableEquiv.sumPiEquivProdPi] using
    (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : M.Edge ↦ PhasePoint d)
      (e := (definition73EdgeEquivStarSumFixed M).symm)
      (x := (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Definition73StarEdge M ⊕ Definition73FixedEdge M ↦
          PhasePoint d)).symm (zStar, zFixed))
      (i := Sum.inl edge))

/-- On a genuine fixed end, gluing returns the supplied fixed parameter. -/
@[simp]
theorem definition73GlueFixedPhase_apply_fixed (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : Definition73FixedEdge M) :
    definition73GlueFixedPhase d M zFixed zStar edge.1 = zFixed edge := by
  simpa [definition73GlueFixedPhase,
    definition73StarFixedPhaseMeasurableEquiv,
    MeasurableEquiv.sumPiEquivProdPi] using
    (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : M.Edge ↦ PhasePoint d)
      (e := (definition73EdgeEquivStarSumFixed M).symm)
      (x := (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Definition73StarEdge M ⊕ Definition73FixedEdge M ↦
          PhasePoint d)).symm (zStar, zFixed))
      (i := Sum.inr edge))

/-- Restrict an all-edge phase configuration to the literal integrated
star-edge carrier. -/
def definition73RestrictStarPhase (d : ℕ) (M : RawIncidence)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    Definition73StarPhaseConfiguration d M :=
  fun edge ↦ zEdges edge.1

@[simp]
theorem definition73RestrictStarPhase_apply (d : ℕ) (M : RawIncidence)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (edge : Definition73StarEdge M) :
    definition73RestrictStarPhase d M zEdges edge = zEdges edge.1 :=
  rfl

/-- Restriction to the finite star-edge coordinate block is measurable. -/
theorem measurable_definition73RestrictStarPhase (d : ℕ)
    (M : RawIncidence) :
    Measurable (definition73RestrictStarPhase d M) := by
  unfold definition73RestrictStarPhase
  exact measurable_pi_lambda _ fun edge ↦ measurable_pi_apply edge.1

/-- Restrict an all-edge phase configuration to the complementary literal
fixed-end carrier. -/
def definition73RestrictFixedPhase (d : ℕ) (M : RawIncidence)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    Definition73FixedPhaseConfiguration d M :=
  fun edge ↦ zEdges edge.1

@[simp]
theorem definition73RestrictFixedPhase_apply (d : ℕ) (M : RawIncidence)
    (zEdges : Definition73AllEdgePhaseConfiguration d M)
    (edge : Definition73FixedEdge M) :
    definition73RestrictFixedPhase d M zEdges edge = zEdges edge.1 :=
  rfl

/-- Restriction to the finite fixed-end coordinate block is measurable. -/
theorem measurable_definition73RestrictFixedPhase (d : ℕ)
    (M : RawIncidence) :
    Measurable (definition73RestrictFixedPhase d M) := by
  unfold definition73RestrictFixedPhase
  exact measurable_pi_lambda _ fun edge ↦ measurable_pi_apply edge.1

/-- Gluing with a fixed phase block is measurable in the star variables. -/
theorem measurable_definition73GlueFixedPhase (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Measurable (definition73GlueFixedPhase d M zFixed) := by
  exact (definition73StarFixedPhaseMeasurableEquiv d M).measurable.comp
    (measurable_id.prodMk measurable_const)

/-- An all-edge configuration agrees with a supplied fixed parameter when
every literal fixed-end coordinate has the supplied value. -/
def Definition73AgreesWithFixed (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) : Prop :=
  ∀ edge : Definition73FixedEdge M, zEdges edge.1 = zFixed edge

/-- Pointwise agreement is exactly equality of the literal fixed-coordinate
restriction with the supplied parameter block. -/
theorem definition73AgreesWithFixed_iff_restrictFixedPhase_eq
    (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    Definition73AgreesWithFixed d M zFixed zEdges ↔
      definition73RestrictFixedPhase d M zEdges = zFixed := by
  constructor
  · intro hagrees
    funext edge
    exact hagrees edge
  · intro heq edge
    exact congrFun heq edge

/-- The exact fixed-parameter fiber inside all-edge phase configurations. -/
abbrev Definition73FixedPhaseFiber (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M) :=
  {zEdges : Definition73AllEdgePhaseConfiguration d M //
    Definition73AgreesWithFixed d M zFixed zEdges}

/-- Gluing a star block to the supplied fixed block lands in its exact
all-edge fiber. -/
theorem definition73GlueFixedPhase_agrees (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zStar : Definition73StarPhaseConfiguration d M) :
    Definition73AgreesWithFixed d M zFixed
      (definition73GlueFixedPhase d M zFixed zStar) := by
  intro edge
  exact definition73GlueFixedPhase_apply_fixed d M zFixed zStar edge

/-- The integrated star variables are measurably equivalent to the all-edge
fiber with the fixed nonempty-end phase parameters held pointwise fixed. -/
def definition73StarPhaseFixedFiberMeasurableEquiv (d : ℕ)
    (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Definition73StarPhaseConfiguration d M ≃ᵐ
      Definition73FixedPhaseFiber d M zFixed where
  toEquiv :=
    { toFun := fun zStar ↦
        ⟨definition73GlueFixedPhase d M zFixed zStar,
          definition73GlueFixedPhase_agrees d M zFixed zStar⟩
      invFun := fun zEdges ↦
        definition73RestrictStarPhase d M zEdges.1
      left_inv := fun zStar ↦ by
        funext edge
        exact definition73GlueFixedPhase_apply_star d M zFixed zStar edge
      right_inv := fun zEdges ↦ by
        apply Subtype.ext
        funext edge
        by_cases hstar : edge ∈ M.starEdges
        · let starEdge : Definition73StarEdge M := ⟨edge, hstar⟩
          simpa [definition73RestrictStarPhase, starEdge] using
            definition73GlueFixedPhase_apply_star d M zFixed
              (definition73RestrictStarPhase d M zEdges.1) starEdge
        · let fixedEdge : Definition73FixedEdge M :=
            ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp hstar⟩
          calc
            definition73GlueFixedPhase d M zFixed
                (definition73RestrictStarPhase d M zEdges.1) edge =
                zFixed fixedEdge := by
              simpa [fixedEdge] using
                definition73GlueFixedPhase_apply_fixed d M zFixed
                  (definition73RestrictStarPhase d M zEdges.1) fixedEdge
            _ = zEdges.1 edge := by
              simpa [fixedEdge] using (zEdges.2 fixedEdge).symm }
  measurable_toFun :=
    (measurable_definition73GlueFixedPhase d M zFixed).subtype_mk
  measurable_invFun :=
    (measurable_definition73RestrictStarPhase d M).comp
      measurable_subtype_coe

/-- Freeze the forward bridge: after forgetting the fiber proof it is exactly
the existing star/fixed gluing map. -/
@[simp]
theorem definition73StarPhaseFixedFiberMeasurableEquiv_apply_val
    (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zStar : Definition73StarPhaseConfiguration d M) :
    (definition73StarPhaseFixedFiberMeasurableEquiv d M zFixed zStar).1 =
      definition73GlueFixedPhase d M zFixed zStar :=
  rfl

/-- Freeze the inverse bridge as literal restriction to `E_*`. -/
@[simp]
theorem definition73StarPhaseFixedFiberMeasurableEquiv_symm_apply
    (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zEdges : Definition73FixedPhaseFiber d M zFixed) :
    (definition73StarPhaseFixedFiberMeasurableEquiv d M zFixed).symm zEdges =
      definition73RestrictStarPhase d M zEdges.1 :=
  rfl

/-- The fiber bridge has the expected value at every integrated coordinate. -/
@[simp]
theorem definition73StarPhaseFixedFiberMeasurableEquiv_apply_star
    (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : Definition73StarEdge M) :
    (definition73StarPhaseFixedFiberMeasurableEquiv d M zFixed zStar).1
        edge.1 = zStar edge := by
  exact definition73GlueFixedPhase_apply_star d M zFixed zStar edge

/-- The fiber bridge holds every fixed-end coordinate at the supplied
parameter. -/
@[simp]
theorem definition73StarPhaseFixedFiberMeasurableEquiv_apply_fixed
    (d : ℕ) (M : RawIncidence)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : Definition73FixedEdge M) :
    (definition73StarPhaseFixedFiberMeasurableEquiv d M zFixed zStar).1
        edge.1 = zFixed edge := by
  exact definition73GlueFixedPhase_apply_fixed d M zFixed zStar edge

/-! ## Full-molecule specialization -/

/-- In a full molecule there are no fixed ends, so every all-edge phase
configuration agrees vacuously with the unique supplied fixed block. -/
theorem Definition73AgreesWithFixed.of_full {M : RawIncidence}
    (hfull : M.IsFull) (d : ℕ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (zEdges : Definition73AllEdgePhaseConfiguration d M) :
    Definition73AgreesWithFixed d M zFixed zEdges := by
  intro edge
  have hnoFixed := (M.isFull_iff_no_fixedEnd).mp hfull edge.1
  exact False.elim
    (hnoFixed ((M.mem_fixedEndEdges edge.1).mp edge.2))

/-- For a full molecule the fixed fiber is measurably equivalent to the
unrestricted all-edge phase carrier by forgetting the vacuous proof. -/
def definition73FullFixedPhaseFiberMeasurableEquiv {M : RawIncidence}
    (hfull : M.IsFull) (d : ℕ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Definition73FixedPhaseFiber d M zFixed ≃ᵐ
      Definition73AllEdgePhaseConfiguration d M where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun zEdges ↦
        ⟨zEdges, Definition73AgreesWithFixed.of_full hfull d zFixed zEdges⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_subtype_coe
  measurable_invFun := measurable_id.subtype_mk

/-- The existing full-molecule phase equivalence has the expected value on
the edge represented by a star-edge subtype element. -/
@[simp]
theorem definition73FullStarPhaseMeasurableEquiv_apply
    {M : RawIncidence} (hfull : M.IsFull) (d : ℕ)
    (zStar : Definition73StarPhaseConfiguration d M)
    (edge : Definition73StarEdge M) :
    definition73FullStarPhaseMeasurableEquiv hfull d zStar edge.1 =
      zStar edge := by
  simpa [definition73FullStarPhaseMeasurableEquiv,
    definition73FullStarEdgeEquiv] using
    (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : M.Edge ↦ PhasePoint d)
      (e := definition73FullStarEdgeEquiv hfull)
      (x := zStar) (i := edge))

/-- Under fullness, forgetting the fixed-fiber proof after the fixed-parameter
bridge is exactly the pre-existing star-to-all phase equivalence. -/
theorem definition73StarPhaseFixedFiber_full_coherence
    {M : RawIncidence} (hfull : M.IsFull) (d : ℕ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition73StarPhaseFixedFiberMeasurableEquiv d M zFixed).trans
        (definition73FullFixedPhaseFiberMeasurableEquiv hfull d zFixed) =
      definition73FullStarPhaseMeasurableEquiv hfull d := by
  apply MeasurableEquiv.ext
  funext zStar edge
  let starEdge : Definition73StarEdge M :=
    ⟨edge, by rw [hfull.starEdges_eq_edgeFinset]; simp⟩
  calc
    ((definition73StarPhaseFixedFiberMeasurableEquiv d M zFixed).trans
        (definition73FullFixedPhaseFiberMeasurableEquiv hfull d zFixed))
        zStar edge = zStar starEdge := by
      change
        (definition73StarPhaseFixedFiberMeasurableEquiv d M zFixed zStar).1
            edge = zStar starEdge
      simpa [starEdge] using
        definition73StarPhaseFixedFiberMeasurableEquiv_apply_star d M
          zFixed zStar starEdge
    _ = definition73FullStarPhaseMeasurableEquiv hfull d zStar edge := by
      symm
      simpa [starEdge] using
        definition73FullStarPhaseMeasurableEquiv_apply hfull d zStar starEdge

end

end Boltzmann.Molecule
