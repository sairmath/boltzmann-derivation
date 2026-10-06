module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Labeling
public import Boltzmann.Statistical.ConfigurationAppend
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Initial-link factor from equation (3.9)

This file formalizes paper Definition 3.22(2).  For each distinct initial-link
identity, the two linked bottom ends are transported through the certified
bottom-end/particle-line bijection and evaluated using a normalized exhaustive
particle-line labeling.

The printed cases in equation (3.9) are both non-strict: the value is `1` when
the distance is at most `epsilon`, and it is `epsilon ^ upsilon` when the
distance is at least `epsilon`, where `upsilon = 3 ^ (-d - 1)`.  Thus the
printed conditions overlap at equality.  The source-facing definition below
is a relation retaining both alternatives.  Any deterministic value or product
requires an explicit boundary convention; no convention is silently attributed
to the paper.

The exponent is a real exponent and is implemented with `Real.rpow`.  The full
factor is the finite product over the raw initial-link identity carrier;
well-formedness makes its endpoint-pair map injective, so no two identities in
that product represent the same unordered link pair.
-/

@[expose] public section

namespace Boltzmann.Molecule

open scoped BigOperators

noncomputable section

/-! ## The scalar factor in equation (3.9) -/

/-- Definition 1.6(3)'s constant `upsilon = 3 ^ (-d - 1)`.

The integer exponent is evaluated first, producing the positive real number
which is then used as the real exponent of `epsilon` in equation (3.9).
-/
def initialLinkUpsilon (d : ℕ) : ℝ :=
  (3 : ℝ) ^ (-(d : ℤ) - 1)

/-- The exponent is positive in every dimension. -/
theorem initialLinkUpsilon_pos (d : ℕ) : 0 < initialLinkUpsilon d := by
  exact zpow_pos (by norm_num) _

/-- The far-branch value `epsilon ^ upsilon` in equation (3.9), using real
exponentiation rather than a natural-number power. -/
def initialLinkFarFactor (d : ℕ) (epsilon : ℝ) : ℝ :=
  Real.rpow epsilon (initialLinkUpsilon d)

theorem initialLinkFarFactor_pos {d : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    0 < initialLinkFarFactor d epsilon :=
  Real.rpow_pos_of_pos hepsilon _

/-- The exact graph of the two cases printed in equation (3.9).

Both inequalities are non-strict in the source, so at `separation = epsilon`
both displayed values satisfy this relation.
-/
def InitialLinkDistanceFactorRelation (d : ℕ) (epsilon separation value : ℝ) : Prop :=
  (separation ≤ epsilon ∧ value = 1) ∨
    (epsilon ≤ separation ∧ value = initialLinkFarFactor d epsilon)

/-- An explicit choice used only to totalize the overlapping boundary cases
in the printed display. -/
inductive InitialLinkBoundaryConvention where
  | near
  | far
deriving DecidableEq, Fintype

/-- A deterministic selection from the relation printed in equation (3.9).
Away from equality the selection is forced.  At equality the caller must state
which of the two printed branches is selected. -/
def initialLinkDistanceFactor (convention : InitialLinkBoundaryConvention)
    (d : ℕ) (epsilon separation : ℝ) : ℝ :=
  if separation < epsilon then 1
  else if epsilon < separation then initialLinkFarFactor d epsilon
  else
    match convention with
    | .near => 1
    | .far => initialLinkFarFactor d epsilon

@[simp]
theorem initialLinkDistanceFactor_of_lt
    (convention : InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon separation : ℝ} (h : separation < epsilon) :
    initialLinkDistanceFactor convention d epsilon separation = 1 := by
  simp [initialLinkDistanceFactor, h]

@[simp]
theorem initialLinkDistanceFactor_of_gt
    (convention : InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon separation : ℝ} (h : epsilon < separation) :
    initialLinkDistanceFactor convention d epsilon separation =
      initialLinkFarFactor d epsilon := by
  simp [initialLinkDistanceFactor, h, not_lt_of_ge h.le]

@[simp]
theorem initialLinkDistanceFactor_at_boundary_near (d : ℕ) (epsilon : ℝ) :
    initialLinkDistanceFactor .near d epsilon epsilon = 1 := by
  simp [initialLinkDistanceFactor]

@[simp]
theorem initialLinkDistanceFactor_at_boundary_far (d : ℕ) (epsilon : ℝ) :
    initialLinkDistanceFactor .far d epsilon epsilon =
      initialLinkFarFactor d epsilon := by
  simp [initialLinkDistanceFactor]

/-- At equality, the exact printed relation allows precisely either displayed
branch value. -/
theorem initialLinkDistanceFactorRelation_at_boundary_iff
    (d : ℕ) (epsilon value : ℝ) :
    InitialLinkDistanceFactorRelation d epsilon epsilon value ↔
      value = 1 ∨ value = initialLinkFarFactor d epsilon := by
  simp [InitialLinkDistanceFactorRelation]

/-- Every explicit boundary convention selects a value permitted by the
literal printed relation. -/
theorem initialLinkDistanceFactor_satisfies_printed_relation
    (convention : InitialLinkBoundaryConvention)
    (d : ℕ) (epsilon separation : ℝ) :
    InitialLinkDistanceFactorRelation d epsilon separation
      (initialLinkDistanceFactor convention d epsilon separation) := by
  rcases lt_trichotomy separation epsilon with hlt | heq | hgt
  · exact Or.inl ⟨hlt.le, initialLinkDistanceFactor_of_lt convention hlt⟩
  · subst separation
    cases convention <;> simp [InitialLinkDistanceFactorRelation]
  · exact Or.inr ⟨hgt.le,
      initialLinkDistanceFactor_of_gt convention hgt⟩

/-- Away from the overlapping equality case, the printed relation determines
one value. -/
theorem initialLinkDistanceFactorRelation_unique_of_ne
    {d : ℕ} {epsilon separation first second : ℝ}
    (hne : separation ≠ epsilon)
    (hfirst : InitialLinkDistanceFactorRelation d epsilon separation first)
    (hsecond : InitialLinkDistanceFactorRelation d epsilon separation second) :
    first = second := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases hfirst with hfirst | hfirst
    · rcases hsecond with hsecond | hsecond
      · exact hfirst.2.trans hsecond.2.symm
      · exact (not_le_of_gt hlt hsecond.1).elim
    · exact (not_le_of_gt hlt hfirst.1).elim
  · rcases hfirst with hfirst | hfirst
    · exact (not_le_of_gt hgt hfirst.1).elim
    · rcases hsecond with hsecond | hsecond
      · exact (not_le_of_gt hgt hsecond.1).elim
      · exact hfirst.2.trans hsecond.2.symm

/-- Every deterministic selection is positive under the paper's ambient
hypothesis `0 < epsilon`. -/
theorem initialLinkDistanceFactor_pos
    (convention : InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon separation : ℝ} (hepsilon : 0 < epsilon) :
    0 < initialLinkDistanceFactor convention d epsilon separation := by
  unfold initialLinkDistanceFactor
  split_ifs
  · positivity
  · exact initialLinkFarFactor_pos hepsilon
  · cases convention <;> simp [initialLinkFarFactor_pos hepsilon]

/-! ## Evaluating the two linked particle lines -/

/-- Distance between the particles represented by an unordered pair of
particle lines.  `Sym2.lift` makes endpoint exchange part of the definition.
-/
def particleLinePairDistance {d N : ℕ} {M : RawIncidence}
    (labels : LineLabeling M (Fin N)) (z : Boltzmann.Configuration d N)
    (pair : Sym2 M.Line) : ℝ :=
  Sym2.lift
    ⟨fun first second =>
      dist (Boltzmann.position (z (labels first)))
        (Boltzmann.position (z (labels second))),
      fun _ _ => dist_comm _ _⟩ pair

@[simp]
theorem particleLinePairDistance_mk {d N : ℕ} {M : RawIncidence}
    (labels : LineLabeling M (Fin N)) (z : Boltzmann.Configuration d N)
    (first second : M.Line) :
    particleLinePairDistance labels z (Sym2.mk first second) =
      dist (Boltzmann.position (z (labels first)))
        (Boltzmann.position (z (labels second))) :=
  rfl

/-- Endpoint-swap symmetry of the physical separation. -/
theorem particleLinePairDistance_mk_swap {d N : ℕ} {M : RawIncidence}
    (labels : LineLabeling M (Fin N)) (z : Boltzmann.Configuration d N)
    (first second : M.Line) :
    particleLinePairDistance labels z (Sym2.mk first second) =
      particleLinePairDistance labels z (Sym2.mk second first) := by
  rw [Sym2.eq_swap]

/-- Endpoint-swap symmetry of the scalar factor in equation (3.9). -/
theorem initialLinkDistanceFactor_particleLinePair_swap
    {d N : ℕ} {M : RawIncidence}
    (labels : LineLabeling M (Fin N)) (z : Boltzmann.Configuration d N)
    (convention : InitialLinkBoundaryConvention)
    (epsilon : ℝ) (first second : M.Line) :
    initialLinkDistanceFactor convention d epsilon
        (particleLinePairDistance labels z (Sym2.mk first second)) =
      initialLinkDistanceFactor convention d epsilon
        (particleLinePairDistance labels z (Sym2.mk second first)) := by
  rw [Sym2.eq_swap]

/-- Every explicit selection of the scalar factor is Borel measurable as a
function of the separation. -/
theorem measurable_initialLinkDistanceFactor
    (convention : InitialLinkBoundaryConvention) (d : ℕ) (epsilon : ℝ) :
    Measurable (initialLinkDistanceFactor convention d epsilon) := by
  unfold initialLinkDistanceFactor
  apply Measurable.ite measurableSet_Iio measurable_const
  apply Measurable.ite measurableSet_Ioi measurable_const
  cases convention <;> exact measurable_const

/-- Distance between a fixed unordered pair of labeled particle lines varies
continuously with the ambient configuration. -/
theorem continuous_particleLinePairDistance
    {d N : ℕ} {M : RawIncidence}
    (labels : LineLabeling M (Fin N)) (pair : Sym2 M.Line) :
    Continuous (fun z : Boltzmann.Configuration d N =>
      particleLinePairDistance labels z pair) := by
  induction pair using Sym2.inductionOn with
  | _ first second =>
      simp only [particleLinePairDistance_mk, Boltzmann.position]
      fun_prop

/-- The physical distance assigned to one initial-link identity.

The link's bottom-end pair is transported using the existing certified
bottom-end/line bridge.  The normalized labeling is a bijection onto the
ambient particle carrier `Fin lineCount`, hence is exhaustive.
-/
def initialLinkDistance {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) : ℝ :=
  particleLinePairDistance labels.toLineLabeling z
    (data.links.linkLines wellFormed.lineEndWellFormed link)

/-- The distance attached to a fixed initial-link identity is measurable in
the full initial configuration. -/
theorem measurable_initialLinkDistance {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (link : data.incidence.Link) :
    Measurable (fun z : Boltzmann.Configuration d data.incidence.lineCount =>
      initialLinkDistance wellFormed labels z link) :=
  (continuous_particleLinePairDistance labels.toLineLabeling
    (data.links.linkLines wellFormed.lineEndWellFormed link)).measurable

/-- Evaluation of a link distance after exposing its two bottom ends. -/
theorem initialLinkDistance_eq_of_linkEnds_eq_mk
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link)
    (first second : data.incidence.BottomEnd)
    (hEnds : data.links.linkEnds link = Sym2.mk first second) :
    initialLinkDistance wellFormed labels z link =
      dist
        (Boltzmann.position
          (z (labels (data.incidence.lineOfEdge first.1))))
        (Boltzmann.position
          (z (labels (data.incidence.lineOfEdge second.1)))) := by
  unfold initialLinkDistance InitialLinkData.linkLines
  rw [hEnds,
    wellFormed.lineEndWellFormed.bottomEndPairEquivLinePair_apply_mk]
  rfl

/-- The exposed-endpoint evaluation is unchanged when those endpoints are
displayed in the opposite order. -/
theorem initialLinkDistance_eq_of_linkEnds_eq_mk_swap
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link)
    (first second : data.incidence.BottomEnd)
    (hEnds : data.links.linkEnds link = Sym2.mk first second) :
    initialLinkDistance wellFormed labels z link =
      dist
        (Boltzmann.position
          (z (labels (data.incidence.lineOfEdge second.1))))
        (Boltzmann.position
          (z (labels (data.incidence.lineOfEdge first.1)))) := by
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk wellFormed labels z link
    first second hEnds, dist_comm]

/-! ## Single-link and full initial-link factors -/

/-- A deterministic contribution of one distinct initial-link identity after
the boundary convention has been supplied explicitly. -/
def initialLinkSingleFactor {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (convention : InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) : ℝ :=
  initialLinkDistanceFactor convention d epsilon
    (initialLinkDistance wellFormed labels z link)

/-- The literal printed branch relation for one link. -/
def InitialLinkSingleFactorRelation {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) (value : ℝ) : Prop :=
  InitialLinkDistanceFactorRelation d epsilon
    (initialLinkDistance wellFormed labels z link) value

@[simp]
theorem initialLinkSingleFactor_of_lt
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (convention : InitialLinkBoundaryConvention)
    {epsilon : ℝ}
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link)
    (h : initialLinkDistance wellFormed labels z link < epsilon) :
    initialLinkSingleFactor wellFormed labels convention epsilon z link = 1 := by
  exact initialLinkDistanceFactor_of_lt convention h

@[simp]
theorem initialLinkSingleFactor_of_gt
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (convention : InitialLinkBoundaryConvention)
    {epsilon : ℝ}
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link)
    (h : epsilon < initialLinkDistance wellFormed labels z link) :
    initialLinkSingleFactor wellFormed labels convention epsilon z link =
      initialLinkFarFactor d epsilon := by
  exact initialLinkDistanceFactor_of_gt convention h

@[simp]
theorem initialLinkSingleFactor_at_boundary_near
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    {epsilon : ℝ}
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link)
    (h : initialLinkDistance wellFormed labels z link = epsilon) :
    initialLinkSingleFactor wellFormed labels .near epsilon z link = 1 := by
  unfold initialLinkSingleFactor
  rw [h]
  exact initialLinkDistanceFactor_at_boundary_near d epsilon

@[simp]
theorem initialLinkSingleFactor_at_boundary_far
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    {epsilon : ℝ}
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link)
    (h : initialLinkDistance wellFormed labels z link = epsilon) :
    initialLinkSingleFactor wellFormed labels .far epsilon z link =
      initialLinkFarFactor d epsilon := by
  unfold initialLinkSingleFactor
  rw [h]
  exact initialLinkDistanceFactor_at_boundary_far d epsilon

/-- Every explicit convention gives a contribution admitted by the exact
printed branch relation. -/
theorem initialLinkSingleFactor_satisfies_printed_relation
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (convention : InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) :
    InitialLinkSingleFactorRelation wellFormed labels epsilon z link
      (initialLinkSingleFactor wellFormed labels convention epsilon z link) :=
  initialLinkDistanceFactor_satisfies_printed_relation convention d epsilon _

/-- Every contribution admitted by the printed relation is positive when
`epsilon` is positive. -/
theorem InitialLinkSingleFactorRelation.pos
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {z : Boltzmann.Configuration d data.incidence.lineCount}
    {link : data.incidence.Link} {value : ℝ}
    (hvalue : InitialLinkSingleFactorRelation wellFormed labels epsilon z link value) :
    0 < value := by
  rcases hvalue with hvalue | hvalue
  · rw [hvalue.2]
    norm_num
  · rw [hvalue.2]
    exact initialLinkFarFactor_pos hepsilon

/-- Evaluation of a selected single-link factor after exposing the two linked
bottom ends. -/
theorem initialLinkSingleFactor_eq_of_linkEnds_eq_mk
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (convention : InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link)
    (first second : data.incidence.BottomEnd)
    (hEnds : data.links.linkEnds link = Sym2.mk first second) :
    initialLinkSingleFactor wellFormed labels convention epsilon z link =
      initialLinkDistanceFactor convention d epsilon
        (dist
          (Boltzmann.position
            (z (labels (data.incidence.lineOfEdge first.1))))
          (Boltzmann.position
            (z (labels (data.incidence.lineOfEdge second.1))))) := by
  unfold initialLinkSingleFactor
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk wellFormed labels z link
    first second hEnds]

/-- A deterministic product over every distinct initial-link identity.  The
boundary convention is supplied separately for each identity because the
printed equation does not determine any boundary value. -/
def initialLinkFactor {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount) : ℝ :=
  data.incidence.linkFinset.prod fun link =>
    initialLinkSingleFactor wellFormed labels (boundary link) epsilon z link

/-- Exact source-facing semantics of the complete product in equation (3.9):
each contribution satisfies one of the two printed non-strict branches, and
the result is their product. -/
def InitialLinkFactorRelation {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (value : ℝ) : Prop :=
  ∃ contribution : data.incidence.Link → ℝ,
    (∀ link, InitialLinkSingleFactorRelation wellFormed labels epsilon z link
      (contribution link)) ∧
    value = data.incidence.linkFinset.prod contribution

theorem initialLinkFactor_eq_product
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    initialLinkFactor wellFormed labels boundary epsilon z =
      data.incidence.linkFinset.prod fun link =>
        initialLinkSingleFactor wellFormed labels (boundary link) epsilon z link :=
  rfl

/-- Every explicitly selected product satisfies the source-facing product
relation. -/
theorem initialLinkFactor_satisfies_printed_relation
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    InitialLinkFactorRelation wellFormed labels epsilon z
      (initialLinkFactor wellFormed labels boundary epsilon z) := by
  refine ⟨fun link => initialLinkSingleFactor wellFormed labels (boundary link)
    epsilon z link, ?_, rfl⟩
  intro link
  exact initialLinkSingleFactor_satisfies_printed_relation
    wellFormed labels (boundary link) epsilon z link

/-- Every complete factor admitted by the literal equation-(3.9) relation is
positive under `0 < epsilon`, independently of how equality cases are chosen. -/
theorem InitialLinkFactorRelation.pos
    {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence}
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    {z : Boltzmann.Configuration d data.incidence.lineCount}
    {value : ℝ}
    (hvalue : InitialLinkFactorRelation wellFormed labels epsilon z value) :
    0 < value := by
  rcases hvalue with ⟨contribution, hcontribution, rfl⟩
  apply Finset.prod_pos
  intro link _
  exact (hcontribution link).pos hepsilon

/-- The empty-link selected product is exactly `1`. -/
@[simp]
theorem initialLinkFactor_eq_one_of_linkFinset_eq_empty
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (hEmpty : data.incidence.linkFinset = ∅) :
    initialLinkFactor wellFormed labels boundary epsilon z = 1 := by
  simp [initialLinkFactor, hEmpty]

/-- Cardinal form of the empty-link selected product. -/
@[simp]
theorem initialLinkFactor_eq_one_of_linkCount_eq_zero
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (hZero : data.incidence.linkCount = 0) :
    initialLinkFactor wellFormed labels boundary epsilon z = 1 := by
  apply initialLinkFactor_eq_one_of_linkFinset_eq_empty
  apply Finset.card_eq_zero.mp
  simpa only [data.incidence.card_linkFinset] using hZero

/-- Every explicitly selected complete product is positive under
`0 < epsilon`. -/
theorem initialLinkFactor_pos
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    0 < initialLinkFactor wellFormed labels boundary epsilon z := by
  apply Finset.prod_pos
  intro link _
  exact initialLinkDistanceFactor_pos (boundary link) hepsilon

/-- Every deterministic equation-(3.9) selection is measurable.  Thus the
printed boundary overlap requires an explicit value choice, but it creates no
additional measurability assumption once that choice is fixed per link. -/
theorem measurable_initialLinkFactor
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ) :
    Measurable (initialLinkFactor (d := d) wellFormed labels boundary epsilon) := by
  unfold initialLinkFactor initialLinkSingleFactor
  apply Finset.measurable_prod
  intro link _
  exact (measurable_initialLinkDistanceFactor (boundary link) d epsilon).comp
    (measurable_initialLinkDistance wellFormed labels link)

/-! ## Simultaneous relabeling invariance -/

/-- Relabeling both the normalized particle assignment and the ambient
configuration leaves every unordered line-pair distance unchanged.

The configuration convention is `z'(i) = z(sigma i)`, so the corresponding
new line label is `sigma.symm (labels line)`.
-/
theorem particleLinePairDistance_relabel
    {d : ℕ} {M : RawIncidence}
    (labels : NormalizedLineLabeling M)
    (sigma : Equiv.Perm (Fin M.lineCount))
    (z : Boltzmann.Configuration d M.lineCount)
    (pair : Sym2 M.Line) :
    particleLinePairDistance
        (NormalizedLineLabeling.toLineLabeling (labels.trans sigma.symm))
        (Boltzmann.Statistical.relabelConfiguration sigma z) pair =
      particleLinePairDistance labels.toLineLabeling z pair := by
  induction pair using Sym2.inductionOn with
  | _ first second =>
      simp [particleLinePairDistance,
        Boltzmann.Statistical.relabelConfiguration]

/-- Relabeling invariance of the distance attached to each initial-link
identity. -/
theorem initialLinkDistance_relabel
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (sigma : Equiv.Perm (Fin data.incidence.lineCount))
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) :
    initialLinkDistance wellFormed (labels.trans sigma.symm)
        (Boltzmann.Statistical.relabelConfiguration sigma z) link =
      initialLinkDistance wellFormed labels z link := by
  exact particleLinePairDistance_relabel labels sigma z _

/-- Relabeling invariance of every factor in the product. -/
theorem initialLinkSingleFactor_relabel
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (sigma : Equiv.Perm (Fin data.incidence.lineCount))
    (convention : InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount)
    (link : data.incidence.Link) :
    initialLinkSingleFactor wellFormed (labels.trans sigma.symm) convention
        epsilon (Boltzmann.Statistical.relabelConfiguration sigma z) link =
      initialLinkSingleFactor wellFormed labels convention epsilon z link := by
  unfold initialLinkSingleFactor
  rw [initialLinkDistance_relabel wellFormed labels sigma z link]

/-- Relabeling invariance of the full equation-(3.9) product. -/
theorem initialLinkFactor_relabel
    {d : ℕ} {data : MoleculeData}
    (wellFormed : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    (sigma : Equiv.Perm (Fin data.incidence.lineCount))
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ)
    (z : Boltzmann.Configuration d data.incidence.lineCount) :
    initialLinkFactor wellFormed (labels.trans sigma.symm) boundary epsilon
        (Boltzmann.Statistical.relabelConfiguration sigma z) =
      initialLinkFactor wellFormed labels boundary epsilon z := by
  apply Finset.prod_congr rfl
  intro link _
  exact initialLinkSingleFactor_relabel wellFormed labels sigma (boundary link)
    epsilon z link

end

end Boltzmann.Molecule
