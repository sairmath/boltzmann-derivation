module

public import Boltzmann.HardSphere.AlexanderCollisionQuotientTopology
public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm

/-!
# Closed finite-step saturation for the actual ordinary collision relation

For each literal ordered pair of distinct labels, the actual contact
carrier is closed relative to the ordinary nonoverlap space. Its canonical
normal depends continuously on the actual positions. Reflection at this
normal is a genuine ordinary elastic involution, hence a homeomorphism of
that closed contact carrier. Its image of a relatively closed set is
therefore closed in the whole ordinary carrier.

The one-step saturation adds the images for finitely many actual ordered
distinct pairs. Arbitrary collision-normal witnesses are identified with
the canonical normal using positive diameter; both pair orientations and
all disjoint simultaneous contacts remain allowed. Every finite iterate
of this exact saturation operation preserves closed sets.

The union of the finite iterates is exactly saturation under the existing
ordinary collision quotient. No closedness is inferred from that infinite
union. A separate uniformly bounded genuine-reflection normal form is
needed to identify the full saturation with a single finite iterate and
finish the projection's closed-map theorem. Neither quotient separation
nor projection closedness is assumed anywhere below.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology

/-- The literal current-distance contact carrier for one ordered pair,
relative to the existing ordinary nonoverlap configuration space. -/
def alexanderOrdinaryPairContactDomain
    {d N : ℕ} (ε : ℝ) (i j : Fin N) : Set (AlexanderOrdinaryConfiguration d N ε) :=
  {z | dist (Boltzmann.position (z.1.1 i)) (Boltzmann.position (z.1.1 j)) = ε}

/-- The actual contact carrier is closed in the ordinary space; no
closedness of the ordinary locus in its ambient Euclidean space is used. -/
theorem isClosed_alexanderOrdinaryPairContactDomain
    {d N : ℕ} (ε : ℝ) (i j : Fin N) :
    IsClosed (alexanderOrdinaryPairContactDomain (d := d) ε i j) := by
  have raw : Continuous (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply isClosed_eq
  · exact ((continuous_apply i).comp raw).fst.dist ((continuous_apply j).comp raw).fst
  · exact continuous_const

private def canonicalContactNormal
    {d N : ℕ} (ε : ℝ) (i j : Fin N)
    (z : AlexanderOrdinaryConfiguration d N ε) : Boltzmann.Velocity d :=
  ε⁻¹ • (Boltzmann.position (z.1.1 i) - Boltzmann.position (z.1.1 j))

private theorem canonicalContactNormal_eq
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N)
    (z : AlexanderOrdinaryConfiguration d N ε) (ω : Boltzmann.Velocity d)
    (contact : ContactAtNormal ε (Boltzmann.position (z.1.1 i))
      (Boltzmann.position (z.1.1 j)) ω) : canonicalContactNormal ε i j z = ω := by
  unfold canonicalContactNormal
  rw [contact.1, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

private theorem canonicalContactNormal_contact
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N)
    (z : alexanderOrdinaryPairContactDomain (d := d) ε i j) :
    ContactAtNormal ε (Boltzmann.position (z.1.1.1 i))
      (Boltzmann.position (z.1.1.1 j)) (canonicalContactNormal ε i j z.1) := by
  obtain ⟨ω, contact⟩ := (exists_contactAtNormal_iff_dist_eq hε
    (Boltzmann.position (z.1.1.1 i)) (Boltzmann.position (z.1.1.1 j))).mpr z.2
  rw [canonicalContactNormal_eq hε i j z.1 ω contact]
  exact contact

private def contactReflection
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j)
    (z : alexanderOrdinaryPairContactDomain (d := d) ε i j) :
    alexanderOrdinaryPairContactDomain (d := d) ε i j := by
  let updated := alexanderOrdinaryCollisionUpdate hε z.1 i j
    (canonicalContactNormal ε i j z.1) hij (canonicalContactNormal_contact hε i j z)
  refine ⟨updated, ?_⟩
  change dist (Boltzmann.position (configurationCollisionUpdate z.1.1.1 i j
      (canonicalContactNormal ε i j z.1) i))
    (Boltzmann.position (configurationCollisionUpdate z.1.1.1 i j
      (canonicalContactNormal ε i j z.1) j)) = ε
  rw [position_configurationCollisionUpdate _ _ _ _ _ hij,
    position_configurationCollisionUpdate _ _ _ _ _ hij]
  exact z.2

private theorem contactReflection_involutive
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j) :
    Function.Involutive (contactReflection (d := d) hε i j hij) := by
  intro z
  have normal : canonicalContactNormal ε i j (contactReflection hε i j hij z).1 =
      canonicalContactNormal ε i j z.1 := by
    unfold canonicalContactNormal
    change ε⁻¹ • (Boltzmann.position (configurationCollisionUpdate z.1.1.1 i j
        (canonicalContactNormal ε i j z.1) i) -
      Boltzmann.position (configurationCollisionUpdate z.1.1.1 i j
        (canonicalContactNormal ε i j z.1) j)) = _
    rw [position_configurationCollisionUpdate _ _ _ _ _ hij,
      position_configurationCollisionUpdate _ _ _ _ _ hij]
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change configurationCollisionUpdate
      (configurationCollisionUpdate z.1.1.1 i j (canonicalContactNormal ε i j z.1))
      i j (canonicalContactNormal ε i j (contactReflection hε i j hij z).1) = z.1.1.1
  rw [normal]
  exact configurationCollisionUpdate_twice z.1.1.1 i j
    (canonicalContactNormal ε i j z.1) hij (canonicalContactNormal_contact hε i j z).2

private theorem continuous_contactReflection
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j) :
    Continuous (contactReflection (d := d) hε i j hij) := by
  have raw : Continuous (fun z : alexanderOrdinaryPairContactDomain (d := d) ε i j =>
      z.1.1.1) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have coordinate : ∀ k, Continuous
      (fun z : alexanderOrdinaryPairContactDomain (d := d) ε i j => z.1.1.1 k) :=
    fun k => (continuous_apply k).comp raw
  have normal : Continuous
      (fun z : alexanderOrdinaryPairContactDomain (d := d) ε i j =>
        ε⁻¹ • ((z.1.1.1 i).1 - (z.1.1.1 j).1)) :=
    (continuous_const : Continuous (fun _ :
      alexanderOrdinaryPairContactDomain (d := d) ε i j => (ε⁻¹ : ℝ))).smul
        ((coordinate i).fst.sub (coordinate j).fst)
  have coefficient : Continuous
      (fun z : alexanderOrdinaryPairContactDomain (d := d) ε i j =>
        inner ℝ ((z.1.1.1 i).2 - (z.1.1.1 j).2)
          (ε⁻¹ • ((z.1.1.1 i).1 - (z.1.1.1 j).1))) :=
    ((coordinate i).snd.sub (coordinate j).snd).inner normal
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun z : alexanderOrdinaryPairContactDomain (d := d) ε i j =>
    configurationCollisionUpdate z.1.1.1 i j (canonicalContactNormal ε i j z.1))
  apply continuous_pi
  intro k
  by_cases first : k = i
  · subst k
    simp only [configurationCollisionUpdate_apply_first _ _ _ _ hij]
    simp only [phaseCollisionMap, postVelocity, postPartnerVelocity, collisionCoefficient,
      canonicalContactNormal, Boltzmann.position, Boltzmann.velocity]
    exact (coordinate i).fst.prodMk ((coordinate i).snd.sub (coefficient.smul normal))
  · by_cases second : k = j
    · subst k
      simp only [configurationCollisionUpdate_apply_second]
      simp only [phaseCollisionMap, postVelocity, postPartnerVelocity, collisionCoefficient,
        canonicalContactNormal, Boltzmann.position, Boltzmann.velocity]
      exact (coordinate j).fst.prodMk ((coordinate j).snd.add (coefficient.smul normal))
    · simp only [configurationCollisionUpdate_apply_other _ _ _ _ _ first second]
      exact coordinate k

/-- Actual elastic reflection is a homeomorphism of the closed pair
contact carrier. The same genuine map is its inverse, with unit-normal
involution proved on that carrier rather than assumed on ambient data. -/
def alexanderOrdinaryPairContactReflection
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j) :
    alexanderOrdinaryPairContactDomain (d := d) ε i j ≃ₜ
      alexanderOrdinaryPairContactDomain (d := d) ε i j where
  toFun := contactReflection hε i j hij
  invFun := contactReflection hε i j hij
  left_inv := contactReflection_involutive hε i j hij
  right_inv := contactReflection_involutive hε i j hij
  continuous_toFun := continuous_contactReflection hε i j hij
  continuous_invFun := continuous_contactReflection hε i j hij

/-- The homeomorphism is the literal configuration update at the
canonical oriented normal, with all actual particle coordinates retained. -/
theorem alexanderOrdinaryPairContactReflection_apply
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j)
    (z : alexanderOrdinaryPairContactDomain (d := d) ε i j) :
    (alexanderOrdinaryPairContactReflection hε i j hij z).1.1.1 =
      configurationCollisionUpdate z.1.1.1 i j
        (ε⁻¹ • (Boltzmann.position (z.1.1.1 i) - Boltzmann.position (z.1.1.1 j))) := rfl

private def pairReflectionImage
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j)
    (C : Set (AlexanderOrdinaryConfiguration d N ε)) : Set (AlexanderOrdinaryConfiguration d N ε) :=
  (fun z : alexanderOrdinaryPairContactDomain ε i j =>
    (alexanderOrdinaryPairContactReflection hε i j hij z).1) ''
      ((Subtype.val : alexanderOrdinaryPairContactDomain ε i j →
        AlexanderOrdinaryConfiguration d N ε) ⁻¹' C)

private theorem isClosed_pairReflectionImage
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j)
    {C : Set (AlexanderOrdinaryConfiguration d N ε)} (closed : IsClosed C) :
    IsClosed (pairReflectionImage hε i j hij C) := by
  exact ((isClosed_alexanderOrdinaryPairContactDomain ε i j).isClosedMap_subtype_val.comp
    (alexanderOrdinaryPairContactReflection hε i j hij).isClosedMap) _
      (closed.preimage continuous_subtype_val)

/-- Exact one-step saturation under the existing ordinary collision
relation, including the unchanged source set so that finite words can
be padded without inventing additional collisions. -/
def alexanderOrdinaryStepClosure
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (C : Set (AlexanderOrdinaryConfiguration d N ε)) : Set (AlexanderOrdinaryConfiguration d N ε) :=
  C ∪ {w | ∃ z ∈ C, AlexanderCollisionBoundaryGluingStep ε hε z w}

private theorem stepClosure_eq_finite_images
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (C : Set (AlexanderOrdinaryConfiguration d N ε)) :
    alexanderOrdinaryStepClosure hε C = C ∪
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ hij : i ≠ j, pairReflectionImage hε i j hij C := by
  ext w
  constructor
  · rintro (member | ⟨z, member, i, j, ω, hij, contact, rfl⟩)
    · exact Or.inl member
    · right
      apply mem_iUnion.mpr ⟨i, ?_⟩
      apply mem_iUnion.mpr ⟨j, ?_⟩
      apply mem_iUnion.mpr ⟨hij, ?_⟩
      let x : alexanderOrdinaryPairContactDomain ε i j :=
        ⟨z, contactAtNormal_dist hε.le contact⟩
      refine ⟨x, member, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change configurationCollisionUpdate z.1.1 i j (canonicalContactNormal ε i j z) =
        configurationCollisionUpdate z.1.1 i j ω
      rw [canonicalContactNormal_eq hε i j z ω contact]
  · rintro (member | member)
    · exact Or.inl member
    · obtain ⟨i, member⟩ := mem_iUnion.mp member
      obtain ⟨j, member⟩ := mem_iUnion.mp member
      obtain ⟨hij, member⟩ := mem_iUnion.mp member
      change w ∈ pairReflectionImage hε i j hij C at member
      obtain ⟨x, source, rfl⟩ := member
      right
      refine ⟨x.1, source, i, j, canonicalContactNormal ε i j x.1, hij,
        canonicalContactNormal_contact hε i j x, rfl⟩

/-- One genuine ordinary-reflection saturation of a closed set is
closed. Finiteness is only over the actual finite label pairs; closedness
of each reflection image follows from its closed-domain homeomorphism. -/
theorem isClosed_alexanderOrdinaryStepClosure
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {C : Set (AlexanderOrdinaryConfiguration d N ε)} (closed : IsClosed C) :
    IsClosed (alexanderOrdinaryStepClosure hε C) := by
  rw [stepClosure_eq_finite_images]
  apply closed.union
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  apply isClosed_iUnion_of_finite
  intro hij
  exact isClosed_pairReflectionImage hε i j hij closed

/-- The exact `n`-fold ordinary one-step saturation, allowing unchanged
steps and retaining the actual gluing relation at every nontrivial step. -/
def alexanderOrdinaryFiniteStepClosure
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ℕ → Set (AlexanderOrdinaryConfiguration d N ε) → Set (AlexanderOrdinaryConfiguration d N ε)
  | 0, C => C
  | n + 1, C => alexanderOrdinaryStepClosure hε (alexanderOrdinaryFiniteStepClosure hε n C)

/-- Every fixed finite number of genuine saturation steps preserves
closedness; this statement contains no bound on arbitrary gluing chains. -/
theorem isClosed_alexanderOrdinaryFiniteStepClosure
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {C : Set (AlexanderOrdinaryConfiguration d N ε)} (closed : IsClosed C) :
    IsClosed (alexanderOrdinaryFiniteStepClosure hε n C) := by
  induction n with
  | zero => exact closed
  | succ n ih => exact isClosed_alexanderOrdinaryStepClosure hε ih

private theorem finiteStepClosure_related
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {C : Set (AlexanderOrdinaryConfiguration d N ε)}
    {w : AlexanderOrdinaryConfiguration d N ε}
    (member : w ∈ alexanderOrdinaryFiniteStepClosure hε n C) :
    ∃ z ∈ C, Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z w := by
  induction n generalizing w with
  | zero => exact ⟨w, member, Relation.EqvGen.refl w⟩
  | succ n ih =>
    rcases member with previous | ⟨v, previous, step⟩
    · exact ih previous
    · obtain ⟨z, source, related⟩ := ih previous
      exact ⟨z, source, Relation.EqvGen.trans _ _ _ related (Relation.EqvGen.rel _ _ step)⟩

private theorem related_mem_some_finiteStepClosure
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {C : Set (AlexanderOrdinaryConfiguration d N ε)}
    {z w : AlexanderOrdinaryConfiguration d N ε} (source : z ∈ C)
    (related : Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z w) :
    ∃ n, w ∈ alexanderOrdinaryFiniteStepClosure hε n C := by
  letI : Std.Symm (AlexanderCollisionBoundaryGluingStep (d := d) (N := N) ε hε) :=
    ⟨fun _ _ step => alexanderCollisionBoundaryGluingStep_symm step⟩
  have chain : Relation.ReflTransGen (AlexanderCollisionBoundaryGluingStep ε hε) z w := by
    rw [← Relation.EqvGen.eqvGen_eq_reflTransGen]
    exact related
  clear related
  induction chain with
  | refl => exact ⟨0, source⟩
  | @tail v w _ step ih =>
    obtain ⟨n, member⟩ := ih
    exact ⟨n + 1, Or.inr ⟨v, member, step⟩⟩

/-- The union of the finite genuine saturations is exactly the full
preimage of the actual quotient image. This identifies the carrier but
does not claim the infinite union is closed; a separate uniform finite
normal-form bound is still needed for that conclusion. -/
theorem iUnion_alexanderOrdinaryFiniteStepClosure_eq_saturation
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (C : Set (AlexanderOrdinaryConfiguration d N ε)) :
    (⋃ n : ℕ, alexanderOrdinaryFiniteStepClosure hε n C) =
      alexanderCollisionQuotientMk hε ⁻¹' (alexanderCollisionQuotientMk hε '' C) := by
  ext w
  constructor
  · intro member
    obtain ⟨n, member⟩ := mem_iUnion.mp member
    obtain ⟨z, source, related⟩ := finiteStepClosure_related hε n member
    exact ⟨z, source, (alexanderCollisionQuotientMk_eq_iff z w).mpr related⟩
  · rintro ⟨z, source, same⟩
    obtain ⟨n, member⟩ := related_mem_some_finiteStepClosure hε source
      ((alexanderCollisionQuotientMk_eq_iff z w).mp same)
    exact mem_iUnion.mpr ⟨n, member⟩

end Boltzmann.HardSphere
