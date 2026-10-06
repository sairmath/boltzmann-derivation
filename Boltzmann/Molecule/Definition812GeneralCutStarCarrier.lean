module

public import Boltzmann.Molecule.Definition83GeneralCutLinePath
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Exact nonfixed phase-edge carrier of the actual relined general cut

The target is the actual `generalCutIncidence`, not an independently
postulated output molecule. Untouched original edges retain their own
identity and form, including empty ends and the free/fixed distinction.
Each affected maximal class uses the proved original-bond/nearest-selected
output equivalence and the derived cut edge forms. Newly created fixed
copies are excluded from the integrated edge carrier.

This is a NONFIXED PHASE-LABEL equivalence. It is not incidence commutation:
the newly incident edge at an original port need not have that port's old
edge phase label. Local O factors and prescribed fixed phases must still
provide the separate integral correspondence. No such operator equality is
asserted here, and no cardinality equality replaces a carrier equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutStarData

open AffectedSegmentPorts OriginalCutIncidence OriginalCutArity
open GeneralCutRaw GeneralCutLinePath Definition812OrderedCut

noncomputable section

variable {M : RawIncidence}

private theorem mem_star_iff_not_fixed (N : RawIncidence) (edge : N.Edge) :
    edge ∈ N.starEdges ↔ N.edgeForm edge ≠ .nonemptyEnd .fixed := by
  rw [N.mem_starEdges]
  cases form : N.edgeForm edge with
  | bond => simp
  | nonemptyEnd status => cases status <;> simp
  | emptyEnd => simp

/-- Every original nonfixed ordered output is a bond or free end, never
one of the distinct newly created fixed-copy identities. -/
theorem orderedOutput_not_fixed {q : ℕ} (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) (output : Output A nonempty) :
    EdgeFormData.edgeForm A nonempty (Sum.inl output) ≠ .nonemptyEnd .fixed := by
  classical
  rcases output with down | boundary | internal
  · by_cases later : (Arity.selectedBelow A down.val).Nonempty <;>
      simp [EdgeFormData.edgeForm, Arity.selectedDownForm, later]
  · simp [EdgeFormData.edgeForm]
  · simp [EdgeFormData.edgeForm]

/-- The original ordered output is exactly the nonfixed part of the
independently constructed local cut edge carrier. -/
def orderedOutputNonfixedEquiv {q : ℕ} (A : Finset (Fin (q + 1)))
    (nonempty : A.Nonempty) :
    Output A nonempty ≃
      {edge : Incidence.CutEdge A nonempty //
        EdgeFormData.edgeForm A nonempty edge ≠ .nonemptyEnd .fixed} where
  toFun output := ⟨Sum.inl output, orderedOutput_not_fixed A nonempty output⟩
  invFun
    | ⟨Sum.inl output, _⟩ => output
    | ⟨Sum.inr _, notFixed⟩ => False.elim (notFixed rfl)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨output | fixed, notFixed⟩
    · rfl
    · exact False.elim (notFixed rfl)

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- The nonfixed part of one actual affected local edge block. -/
abbrev AffectedNonfixedCutEdge (edgeClass : AffectedOriginalClass hpath selection) :=
  {edge : AffectedClassCutEdge hpath hacyclic selection edgeClass //
    generalCutCarrierEdgeForm hpath hacyclic selection (Sum.inr ⟨edgeClass, edge⟩) ≠
      .nonemptyEnd .fixed}

/-- Literal original bonds label exactly the new nonfixed phase variables
in their own maximal class, with the proved nearest-selected assignment. -/
def affectedBondNonfixedEquiv (edgeClass : AffectedOriginalClass hpath selection) :
    OriginalBond (canonicalOriginalSegment hpath edgeClass.val) ≃
      AffectedNonfixedCutEdge hpath hacyclic selection edgeClass :=
  (originalBondOutputEquiv hpath hacyclic
    (canonicalOriginalSegment hpath edgeClass.val)
    (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
    (affectedClass_atoms_nonempty hpath selection edgeClass)
    selection (affectedClass_selected_nonempty hpath selection edgeClass)).trans
      (orderedOutputNonfixedEquiv _ _)

/-- The local forward map is precisely the independently proved
nearest-selected nonfixed output map, in the nonfixed summand. -/
theorem affectedBondNonfixedEquiv_val
    (edgeClass : AffectedOriginalClass hpath selection)
    (bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) :
    (affectedBondNonfixedEquiv hpath hacyclic selection edgeClass bond).val =
      Sum.inl (originalBondOutputEquiv hpath hacyclic
        (canonicalOriginalSegment hpath edgeClass.val)
        (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
        (affectedClass_atoms_nonempty hpath selection edgeClass)
        selection (affectedClass_selected_nonempty hpath selection edgeClass) bond) := rfl

/-- Common phase-label blocks: original untouched nonfixed edges and
original bonds of affected maximal classes. -/
abbrev OriginalStarBlocks :=
  {edge : UntouchedOriginalEdge hpath selection //
    M.edgeForm edge.val ≠ .nonemptyEnd .fixed} ⊕
  (Σ edgeClass : AffectedOriginalClass hpath selection,
    OriginalBond (canonicalOriginalSegment hpath edgeClass.val))

private theorem canonicalOriginalBond_class (edgeClass : M.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment hpath edgeClass)) :
    M.maximalOvSegmentOf bond.val.val = edgeClass := by
  have member : bond.val.val ∈ edgeClass.val := by
    rw [← canonicalOriginalSegment_edges hpath edgeClass]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment hpath edgeClass) bond.val).mp bond.property)
  exact (M.existsUnique_maximalOvSegment bond.val.val).unique
    (M.mem_maximalOvSegmentOf bond.val.val) member

/-- A replaced original edge lies as a literal bond in its canonical
oriented maximal representative; no extra membership premise is needed. -/
def canonicalAffectedOriginalBond (edge : M.Edge)
    (affected : OriginalEdgeAffected hpath selection edge) :
    OriginalBond (canonicalOriginalSegment hpath (M.maximalOvSegmentOf edge)) := by
  let bond : M.BondEdge := ⟨edge, affected.1⟩
  refine ⟨bond, ?_⟩
  apply (mem_bondsInSegment _ bond).mpr
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact M.mem_maximalOvSegmentOf edge

/-- Read the original star edge from either common phase-label block. -/
def originalStarBlockDecode : OriginalStarBlocks hpath selection → Definition73StarEdge M
  | Sum.inl untouched =>
      ⟨untouched.val.val, (mem_star_iff_not_fixed M _).mpr untouched.property⟩
  | Sum.inr block => ⟨block.2.val.val, (M.mem_starEdges _).mpr (Or.inl block.2.val.property)⟩

/-- Classify an original star edge by its actual maximal edge class. -/
def originalStarBlockEncode (edge : Definition73StarEdge M) : OriginalStarBlocks hpath selection := by
  classical
  exact if affected : OriginalEdgeAffected hpath selection edge.val then
    Sum.inr ⟨⟨M.maximalOvSegmentOf edge.val, affected.2⟩,
      canonicalAffectedOriginalBond hpath selection edge.val affected⟩
  else Sum.inl ⟨⟨edge.val, affected⟩, (mem_star_iff_not_fixed M edge.val).mp edge.property⟩

theorem originalStarBlockDecode_encode (edge : Definition73StarEdge M) :
    originalStarBlockDecode hpath selection (originalStarBlockEncode hpath selection edge) = edge := by
  classical
  unfold originalStarBlockEncode
  split_ifs <;> apply Subtype.ext <;> rfl

theorem originalStarBlockEncode_decode (block : OriginalStarBlocks hpath selection) :
    originalStarBlockEncode hpath selection (originalStarBlockDecode hpath selection block) = block := by
  classical
  rcases block with untouched | ⟨⟨edgeClass, classAffected⟩, ⟨⟨edge, isBond⟩, member⟩⟩
  · unfold originalStarBlockDecode originalStarBlockEncode
    rw [dite_eq_right untouched.val.property]
  · have classEq : M.maximalOvSegmentOf edge = edgeClass :=
      canonicalOriginalBond_class hpath edgeClass ⟨⟨edge, isBond⟩, member⟩
    have affected : OriginalEdgeAffected hpath selection edge := by
      refine ⟨isBond, ?_⟩
      rw [classEq]
      exact classAffected
    change originalStarBlockEncode hpath selection
      ⟨edge, (M.mem_starEdges _).mpr (Or.inl isBond)⟩ = _
    rw [originalStarBlockEncode, dite_eq_left affected]
    subst edgeClass
    rfl

/-- Exact original-edge decomposition, proved from real maximal edge
membership; no same-cardinality substitution is involved. -/
def originalStarBlockEquiv : OriginalStarBlocks hpath selection ≃ Definition73StarEdge M where
  toFun := originalStarBlockDecode hpath selection
  invFun := originalStarBlockEncode hpath selection
  left_inv := originalStarBlockEncode_decode hpath selection
  right_inv := originalStarBlockDecode_encode hpath selection

/-- Nonfixed subtype of the actual target edge carrier before finite naming. -/
abbrev GeneralCutStarCarrier :=
  {edge : GeneralCutEdgeCarrier hpath hacyclic selection //
    generalCutCarrierEdgeForm hpath hacyclic selection edge ≠ .nonemptyEnd .fixed}

/-- An affected target star block reads the original bond through the
actual nearest-selected equivalence, not through its new incident ports. -/
def generalCutStarBlockDecode :
    GeneralCutStarCarrier hpath hacyclic selection → OriginalStarBlocks hpath selection
  | ⟨Sum.inl untouched, nonfixed⟩ => Sum.inl ⟨untouched, nonfixed⟩
  | ⟨Sum.inr block, nonfixed⟩ =>
      Sum.inr ⟨block.1,
        (affectedBondNonfixedEquiv hpath hacyclic selection block.1).symm ⟨block.2, nonfixed⟩⟩

/-- Construct actual target nonfixed labels from their exact original labels. -/
def generalCutStarBlockEncode :
    OriginalStarBlocks hpath selection → GeneralCutStarCarrier hpath hacyclic selection
  | Sum.inl untouched => ⟨Sum.inl untouched.val, untouched.property⟩
  | Sum.inr block =>
      ⟨Sum.inr ⟨block.1, (affectedBondNonfixedEquiv hpath hacyclic selection block.1 block.2).val⟩,
        (affectedBondNonfixedEquiv hpath hacyclic selection block.1 block.2).property⟩

theorem generalCutStarBlockEncode_decode (edge : GeneralCutStarCarrier hpath hacyclic selection) :
    generalCutStarBlockEncode hpath hacyclic selection
      (generalCutStarBlockDecode hpath hacyclic selection edge) = edge := by
  rcases edge with ⟨untouched | ⟨edgeClass, localEdge⟩, nonfixed⟩
  · rfl
  · apply Subtype.ext
    change (Sum.inr ⟨edgeClass,
      (affectedBondNonfixedEquiv hpath hacyclic selection edgeClass
        ((affectedBondNonfixedEquiv hpath hacyclic selection edgeClass).symm
          ⟨localEdge, nonfixed⟩)).val⟩ : GeneralCutEdgeCarrier hpath hacyclic selection) = _
    rw [Equiv.apply_symm_apply]

theorem generalCutStarBlockDecode_encode (block : OriginalStarBlocks hpath selection) :
    generalCutStarBlockDecode hpath hacyclic selection
      (generalCutStarBlockEncode hpath hacyclic selection block) = block := by
  rcases block with untouched | ⟨edgeClass, bond⟩
  · rfl
  · change (Sum.inr ⟨edgeClass,
      (affectedBondNonfixedEquiv hpath hacyclic selection edgeClass).symm
        (affectedBondNonfixedEquiv hpath hacyclic selection edgeClass bond)⟩ :
          OriginalStarBlocks hpath selection) = _
    rw [Equiv.symm_apply_apply]

/-- Exact target-star/original-label block equivalence, with both inverse
identities using the real nearest-selected original-bond equivalence. -/
def generalCutStarBlockEquiv :
    GeneralCutStarCarrier hpath hacyclic selection ≃ OriginalStarBlocks hpath selection where
  toFun := generalCutStarBlockDecode hpath hacyclic selection
  invFun := generalCutStarBlockEncode hpath hacyclic selection
  left_inv := generalCutStarBlockEncode_decode hpath hacyclic selection
  right_inv := generalCutStarBlockDecode_encode hpath hacyclic selection

/-- Finite naming and actual relining preserve the derived nonfixed forms
exactly, so these are the literal Definition 7.3 target star edges. -/
def generalCutStarNamedEquiv :
    GeneralCutStarCarrier hpath hacyclic selection ≃
      Definition73StarEdge (generalCutIncidence hpath hacyclic selection) :=
  (generalCutEdgeNaming hpath hacyclic selection).subtypeEquiv (by
    intro edge
    rw [mem_star_iff_not_fixed]
    change generalCutCarrierEdgeForm hpath hacyclic selection edge ≠ .nonemptyEnd .fixed ↔
      (generalCutRaw hpath hacyclic selection).edgeForm
        (generalCutEdgeNaming hpath hacyclic selection edge) ≠ .nonemptyEnd .fixed
    rw [generalCutRaw_edgeForm_named])

/-- The named star edge has exactly the already constructed target edge
identity; its port incidence is deliberately not part of this statement. -/
theorem generalCutStarNamedEquiv_val (edge : GeneralCutStarCarrier hpath hacyclic selection) :
    (generalCutStarNamedEquiv hpath hacyclic selection edge).val =
      generalCutEdgeNaming hpath hacyclic selection edge.val := rfl

/-- The actual relined cut and original molecule have exactly equivalent
Definition 7.3 integrated edge carriers. Inherited empty/free/fixed forms
and every affected original bond identity are handled explicitly. -/
def generalCutStarEdgeEquiv :
    Definition73StarEdge (generalCutIncidence hpath hacyclic selection) ≃
      Definition73StarEdge M :=
  (generalCutStarNamedEquiv hpath hacyclic selection).symm.trans
    ((generalCutStarBlockEquiv hpath hacyclic selection).trans
      (originalStarBlockEquiv hpath selection))

theorem generalCutStarEdgeEquiv_left_inv
    (edge : Definition73StarEdge (generalCutIncidence hpath hacyclic selection)) :
    (generalCutStarEdgeEquiv hpath hacyclic selection).symm
      (generalCutStarEdgeEquiv hpath hacyclic selection edge) = edge :=
  (generalCutStarEdgeEquiv hpath hacyclic selection).symm_apply_apply edge

theorem generalCutStarEdgeEquiv_right_inv (edge : Definition73StarEdge M) :
    generalCutStarEdgeEquiv hpath hacyclic selection
      ((generalCutStarEdgeEquiv hpath hacyclic selection).symm edge) = edge :=
  (generalCutStarEdgeEquiv hpath hacyclic selection).apply_symm_apply edge

/-- An untouched target variable reads the SAME original edge, including
empty ends and inherited nonempty free ends. -/
theorem generalCutStarEdgeEquiv_untouched
    (edge : UntouchedOriginalEdge hpath selection)
    (nonfixed : M.edgeForm edge.val ≠ .nonemptyEnd .fixed) :
    (generalCutStarEdgeEquiv hpath hacyclic selection
      (generalCutStarNamedEquiv hpath hacyclic selection ⟨Sum.inl edge, nonfixed⟩)).val =
        edge.val := by
  simp only [generalCutStarEdgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- A locally named nonfixed variable reads its exact original bond, not
the original edge of an arbitrary newly incident port. -/
theorem generalCutStarEdgeEquiv_affected
    (edgeClass : AffectedOriginalClass hpath selection)
    (edge : AffectedNonfixedCutEdge hpath hacyclic selection edgeClass) :
    (generalCutStarEdgeEquiv hpath hacyclic selection
      (generalCutStarNamedEquiv hpath hacyclic selection
        ⟨Sum.inr ⟨edgeClass, edge.val⟩, edge.property⟩)).val =
      ((affectedBondNonfixedEquiv hpath hacyclic selection edgeClass).symm edge).val.val := by
  simp only [generalCutStarEdgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- In particular, the actual target phase label built from a given
original bond reads that very bond, without any port-incidence assertion. -/
theorem generalCutStarEdgeEquiv_affected_original
    (edgeClass : AffectedOriginalClass hpath selection)
    (bond : OriginalBond (canonicalOriginalSegment hpath edgeClass.val)) :
    (generalCutStarEdgeEquiv hpath hacyclic selection
      (generalCutStarNamedEquiv hpath hacyclic selection
        ⟨Sum.inr ⟨edgeClass,
          (affectedBondNonfixedEquiv hpath hacyclic selection edgeClass bond).val⟩,
          (affectedBondNonfixedEquiv hpath hacyclic selection edgeClass bond).property⟩)).val =
      bond.val.val := by
  rw [generalCutStarEdgeEquiv_affected, Equiv.symm_apply_apply]

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutStarData
