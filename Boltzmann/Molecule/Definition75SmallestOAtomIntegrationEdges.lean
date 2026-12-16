module

public import Boltzmann.Molecule.Definition75SmallestOAtomRemovalBoundary
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
# Proposition 7.5: exact integration edges after smallest-O deletion

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially equations (7.13)--(7.14).

The induction integrates over the literal complement of the bottom ends.
Deleting the smallest O atom splits this carrier into its two upper edges
and the target's non-bottom edges. Both target replacement edges are bottom
ends, including the empty-end case. Every retained coordinate is transported
by the certified deletion's actual edge map.

The non-bottom carrier in (7.13) is not the complete E_* carrier in (7.6).
An explicit full-molecule bridge below identifies it with E_* after the
bottom-end parameters have been removed. No kernel factorization, strict-time
replacement, physical indicator identity or Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

/-- The literal edge integration carrier of equations (7.10) and (7.13),
after fixing all bottom-end phases, including empty bottom ends. -/
abbrev Definition75IntegrationEdge (M : RawIncidence) :=
  {edge : M.Edge // ¬ M.IsBottomEnd edge}

/-- Under fullness, removing the bottom-end parameters from Definition 7.3's
actual E_* carrier gives exactly the integration carrier in (7.13). -/
def definition75FullStarNonBottomEdgeEquiv {M : RawIncidence}
    (hfull : M.IsFull) :
    {edge : Definition73StarEdge M // ¬ M.IsBottomEnd edge.1} ≃
      Definition75IntegrationEdge M where
  toFun edge := ⟨edge.1.1, edge.2⟩
  invFun edge := ⟨(definition73FullStarEdgeEquiv hfull).symm edge.1, edge.2⟩
  left_inv edge := by cases edge; rfl
  right_inv edge := by cases edge; rfl

@[simp]
theorem definition75FullStarNonBottomEdgeEquiv_apply_val
    {M : RawIncidence} (hfull : M.IsFull)
    (edge : {edge : Definition73StarEdge M // ¬ M.IsBottomEnd edge.1}) :
    (definition75FullStarNonBottomEdgeEquiv hfull edge).1 = edge.1.1 :=
  rfl

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

local notation "target" => input.deletionResult.target
local notation "deletion" => input.deletionResult.deletion

private theorem not_isBottomEnd_of_top_incidence
    {edge : source.incidence.Edge}
    (htop : source.incidence.EdgeAtAtomOnSide input.currentAtom .top edge) :
    ¬ source.incidence.IsBottomEnd edge := by
  intro hbottom
  have hnonempty : source.incidence.edgeForm edge ≠ .emptyEnd := by
    intro hempty
    exact input.wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_of_emptyEnd
      hempty input.currentAtom .top htop
  exact input.wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_top_of_bottomEnd
    hbottom hnonempty input.currentAtom htop

/-- The first upper edge is one of the integration variables in (7.13). -/
def firstUpperIntegrationEdge : Definition75IntegrationEdge source.incidence :=
  ⟨input.site.first.upper, input.not_isBottomEnd_of_top_incidence (by
    simpa only [input.site_atom] using input.site.first.serial.2.1)⟩

/-- The second upper edge is the other integration variable split off in
the smallest-atom step. -/
def secondUpperIntegrationEdge : Definition75IntegrationEdge source.incidence :=
  ⟨input.site.second.upper, input.not_isBottomEnd_of_top_incidence (by
    simpa only [input.site_atom] using input.site.second.serial.2.1)⟩

@[simp]
theorem firstUpperIntegrationEdge_val :
    input.firstUpperIntegrationEdge.1 = input.site.first.upper := rfl

@[simp]
theorem secondUpperIntegrationEdge_val :
    input.secondUpperIntegrationEdge.1 = input.site.second.upper := rfl

/-- Away from the four removed identities, bottom-end status is preserved
and reflected by the actual edge map. -/
theorem isBottomEnd_edgeMap_iff_of_retained
    (edge : RetainedODeletionEdge (deletion).site) :
    (target).incidence.IsBottomEnd ((deletion).edgeMap edge.1) ↔
      source.incidence.IsBottomEnd edge.1 := by
  constructor
  · intro htarget
    let sourceEnd : source.incidence.BottomEnd :=
      (deletion).bottomEndEquiv.symm ⟨(deletion).edgeMap edge.1, htarget⟩
    have hmap : (deletion).edgeMap edge.1 =
        (deletion).edgeMap sourceEnd.1 := by
      have hroundtrip := congrArg Subtype.val
        ((deletion).bottomEndEquiv.apply_symm_apply
          ⟨(deletion).edgeMap edge.1, htarget⟩)
      exact ((deletion).bottomEndEquiv_edge sourceEnd).symm.trans hroundtrip
        |>.symm
    have hedge := (deletion).edgeMap_eq_of_retained_left edge.2 hmap
    exact hedge.symm ▸ sourceEnd.2
  · intro hsource
    have hend := ((deletion).bottomEndEquiv ⟨edge.1, hsource⟩).2
    rw [(deletion).bottomEndEquiv_edge] at hend
    exact hend

/-- Every target integration edge is old: both replacement identities are
bottom ends, whether free or empty. -/
def integrationEdgeAsOldTargetEdge
    (edge : Definition75IntegrationEdge (target).incidence) :
    OldTargetEdge (target).incidence
      (deletion).firstReplacement (deletion).secondReplacement :=
  ⟨edge.1,
    fun heq ↦ edge.2 (heq.symm ▸ input.firstReplacement_isBottomEnd),
    fun heq ↦ edge.2 (heq.symm ▸ input.secondReplacement_isBottomEnd)⟩

/-- The exact retained source edge corresponding to a target integration
edge. It is selected by the deletion's actual surviving-edge equivalence. -/
def integrationEdgeRetainedSource
    (edge : Definition75IntegrationEdge (target).incidence) :
    RetainedODeletionEdge (deletion).site :=
  (deletion).survivingEdgeEquiv.symm (input.integrationEdgeAsOldTargetEdge edge)

/-- The target-to-source retained edge reads back under the certified edge
map without any renaming chosen from cardinalities. -/
@[simp]
theorem edgeMap_integrationEdgeRetainedSource
    (edge : Definition75IntegrationEdge (target).incidence) :
    (deletion).edgeMap (input.integrationEdgeRetainedSource edge).1 = edge.1 := by
  have hroundtrip := congrArg Subtype.val
    ((deletion).survivingEdgeEquiv.apply_symm_apply
      (input.integrationEdgeAsOldTargetEdge edge))
  exact ((deletion).survivingEdgeEquiv_coe
    (input.integrationEdgeRetainedSource edge)).symm.trans hroundtrip

/-- The retained inverse is itself a source integration edge. -/
def integrationEdgeSource
    (edge : Definition75IntegrationEdge (target).incidence) :
    Definition75IntegrationEdge source.incidence :=
  ⟨(input.integrationEdgeRetainedSource edge).1, by
    intro hbottom
    have htarget := (input.isBottomEnd_edgeMap_iff_of_retained
      (input.integrationEdgeRetainedSource edge)).mpr hbottom
    rw [input.edgeMap_integrationEdgeRetainedSource edge] at htarget
    exact edge.2 htarget⟩

@[simp]
theorem edgeMap_integrationEdgeSource
    (edge : Definition75IntegrationEdge (target).incidence) :
    (deletion).edgeMap (input.integrationEdgeSource edge).1 = edge.1 :=
  input.edgeMap_integrationEdgeRetainedSource edge

theorem integrationEdgeSource_retained
    (edge : Definition75IntegrationEdge (target).incidence) :
    (input.integrationEdgeSource edge).1 ∉ input.site.removedEdges := by
  have hsets : (deletion).site.removedEdges = input.site.removedEdges :=
    congrArg ODeletionSite.removedEdges input.deletionResult_site
  intro hmem
  have hmemEq := congrArg
    (fun edges : Finset source.incidence.Edge ↦
      (input.integrationEdgeSource edge).1 ∈ edges) hsets
  exact (input.integrationEdgeRetainedSource edge).2 (hmemEq.mpr hmem)

/-- The two displayed integration coordinates retain the actual ordered
upper-edge identities of the deletion site. -/
def upperIntegrationEdgeAtSlot (slot : Fin 2) :
    Definition75IntegrationEdge source.incidence :=
  if slot = 0 then input.firstUpperIntegrationEdge
  else input.secondUpperIntegrationEdge

@[simp]
theorem upperIntegrationEdgeAtSlot_zero :
    input.upperIntegrationEdgeAtSlot 0 = input.firstUpperIntegrationEdge := by
  simp [upperIntegrationEdgeAtSlot]

@[simp]
theorem upperIntegrationEdgeAtSlot_one :
    input.upperIntegrationEdgeAtSlot 1 = input.secondUpperIntegrationEdge := by
  simp [upperIntegrationEdgeAtSlot]

theorem upperIntegrationEdgeAtSlot_injective :
    Function.Injective input.upperIntegrationEdgeAtSlot := by
  intro first second heq
  fin_cases first <;> fin_cases second
  · rfl
  · exact False.elim (input.site.first_upper_ne_second_upper
      (congrArg Subtype.val (by simpa using heq)))
  · exact False.elim (input.site.first_upper_ne_second_upper
      (congrArg Subtype.val (by simpa using heq.symm)))
  · rfl

theorem upperIntegrationEdgeAtSlot_mem_removedEdges (slot : Fin 2) :
    (input.upperIntegrationEdgeAtSlot slot).1 ∈ input.site.removedEdges := by
  fin_cases slot <;> simp

/-- Insert either one of the two upper-edge variables, or an exact retained
target integration variable, into its literal source edge. -/
def integrationEdgeFromUpperOrTarget :
    Fin 2 ⊕ Definition75IntegrationEdge (target).incidence →
      Definition75IntegrationEdge source.incidence
  | .inl slot => input.upperIntegrationEdgeAtSlot slot
  | .inr edge => input.integrationEdgeSource edge

theorem integrationEdgeFromUpperOrTarget_injective :
    Function.Injective input.integrationEdgeFromUpperOrTarget := by
  intro first second heq
  cases first with
  | inl slot =>
    cases second with
    | inl other =>
      exact congrArg Sum.inl (input.upperIntegrationEdgeAtSlot_injective heq)
    | inr edge =>
      have hedge := congrArg Subtype.val heq
      exact False.elim (input.integrationEdgeSource_retained edge
        (hedge ▸ input.upperIntegrationEdgeAtSlot_mem_removedEdges slot))
  | inr edge =>
    cases second with
    | inl slot =>
      have hedge := congrArg Subtype.val heq
      exact False.elim (input.integrationEdgeSource_retained edge
        (hedge.symm ▸ input.upperIntegrationEdgeAtSlot_mem_removedEdges slot))
    | inr other =>
      apply congrArg Sum.inr
      apply Subtype.ext
      have hmap := congrArg (fun x : Definition75IntegrationEdge source.incidence ↦
        (deletion).edgeMap x.1) heq
      simpa only [integrationEdgeFromUpperOrTarget,
        input.edgeMap_integrationEdgeSource] using hmap

theorem integrationEdgeFromUpperOrTarget_surjective :
    Function.Surjective input.integrationEdgeFromUpperOrTarget := by
  intro edge
  by_cases hfirst : edge.1 = input.site.first.upper
  · refine ⟨.inl 0, ?_⟩
    apply Subtype.ext
    simpa [integrationEdgeFromUpperOrTarget] using hfirst.symm
  by_cases hsecond : edge.1 = input.site.second.upper
  · refine ⟨.inl 1, ?_⟩
    apply Subtype.ext
    simpa [integrationEdgeFromUpperOrTarget] using hsecond.symm
  have hretained : edge.1 ∉ (deletion).site.removedEdges := by
    rw [input.deletionResult_site, input.site.mem_removedEdges_iff]
    rintro (hlower | hupper | hlower | hupper)
    · exact edge.2 (hlower.symm ▸ input.firstSourceBottomEnd.2)
    · exact hfirst hupper
    · exact edge.2 (hlower.symm ▸ input.secondSourceBottomEnd.2)
    · exact hsecond hupper
  let retained : RetainedODeletionEdge (deletion).site := ⟨edge.1, hretained⟩
  let targetEdge : Definition75IntegrationEdge (target).incidence :=
    ⟨(deletion).edgeMap edge.1, fun hbottom ↦
      edge.2 ((input.isBottomEnd_edgeMap_iff_of_retained retained).mp hbottom)⟩
  refine ⟨.inr targetEdge, ?_⟩
  apply Subtype.ext
  exact (deletion).edgeMap_eq_of_retained_left
    (input.integrationEdgeRetainedSource targetEdge).2
      (input.edgeMap_integrationEdgeSource targetEdge)

/-- Exact decomposition of the phase integration carrier in (7.13): the
two literal current upper edges plus the deletion target's non-bottom edges.
This equivalence is constructed from an explicit bijection, not a count. -/
def nonBottomEdgeEquiv :
    Definition75IntegrationEdge source.incidence ≃
      Fin 2 ⊕ Definition75IntegrationEdge (target).incidence :=
  (Equiv.ofBijective input.integrationEdgeFromUpperOrTarget
    ⟨input.integrationEdgeFromUpperOrTarget_injective,
      input.integrationEdgeFromUpperOrTarget_surjective⟩).symm

@[simp]
theorem nonBottomEdgeEquiv_symm_inl (slot : Fin 2) :
    input.nonBottomEdgeEquiv.symm (.inl slot) =
      input.upperIntegrationEdgeAtSlot slot := rfl

@[simp]
theorem nonBottomEdgeEquiv_symm_inr
    (edge : Definition75IntegrationEdge (target).incidence) :
    input.nonBottomEdgeEquiv.symm (.inr edge) =
      input.integrationEdgeSource edge := rfl

@[simp]
theorem nonBottomEdgeEquiv_symm_inl_zero_val :
    (input.nonBottomEdgeEquiv.symm (.inl 0)).1 = input.site.first.upper := by
  simp only [input.nonBottomEdgeEquiv_symm_inl,
    input.upperIntegrationEdgeAtSlot_zero, input.firstUpperIntegrationEdge_val]

@[simp]
theorem nonBottomEdgeEquiv_symm_inl_one_val :
    (input.nonBottomEdgeEquiv.symm (.inl 1)).1 = input.site.second.upper := by
  simp only [input.nonBottomEdgeEquiv_symm_inl,
    input.upperIntegrationEdgeAtSlot_one, input.secondUpperIntegrationEdge_val]

/-- The right-hand summand retains its exact literal target edge under the
deletion map. -/
@[simp]
theorem edgeMap_nonBottomEdgeEquiv_symm_inr
    (edge : Definition75IntegrationEdge (target).incidence) :
    (deletion).edgeMap (input.nonBottomEdgeEquiv.symm (.inr edge)).1 = edge.1 := by
  exact input.edgeMap_integrationEdgeSource edge

@[simp]
theorem nonBottomEdgeEquiv_firstUpper :
    input.nonBottomEdgeEquiv input.firstUpperIntegrationEdge = .inl 0 := by
  have h := input.nonBottomEdgeEquiv.apply_symm_apply (.inl 0)
  simpa only [input.nonBottomEdgeEquiv_symm_inl,
    input.upperIntegrationEdgeAtSlot_zero] using h

@[simp]
theorem nonBottomEdgeEquiv_secondUpper :
    input.nonBottomEdgeEquiv input.secondUpperIntegrationEdge = .inl 1 := by
  have h := input.nonBottomEdgeEquiv.apply_symm_apply (.inl 1)
  simpa only [input.nonBottomEdgeEquiv_symm_inl,
    input.upperIntegrationEdgeAtSlot_one] using h

/-- For every retained source integration edge, the right-hand coordinate
is its actual deletion edge map, with its non-bottom certificate derived. -/
theorem nonBottomEdgeEquiv_retained
    (edge : RetainedODeletionEdge (deletion).site)
    (hbottom : ¬ source.incidence.IsBottomEnd edge.1) :
    input.nonBottomEdgeEquiv ⟨edge.1, hbottom⟩ =
      .inr ⟨(deletion).edgeMap edge.1,
        fun h ↦ hbottom ((input.isBottomEnd_edgeMap_iff_of_retained edge).mp h)⟩ := by
  apply input.nonBottomEdgeEquiv.symm.injective
  rw [input.nonBottomEdgeEquiv.symm_apply_apply,
    input.nonBottomEdgeEquiv_symm_inr]
  apply Subtype.ext
  exact (deletion).edgeMap_eq_of_retained_left edge.2
    (input.edgeMap_integrationEdgeSource
      ⟨(deletion).edgeMap edge.1,
        fun h ↦ hbottom ((input.isBottomEnd_edgeMap_iff_of_retained edge).mp h)⟩).symm

/-- The same exact split on the actual Definition-7.3 E_* carrier with
bottom parameters removed, using the proved fullness of both molecules. -/
def starNonBottomIntegratedEdgeEquiv :
    {edge : Definition73StarEdge source.incidence //
      ¬ source.incidence.IsBottomEnd edge.1} ≃
      Fin 2 ⊕ {edge : Definition73StarEdge (target).incidence //
        ¬ (target).incidence.IsBottomEnd edge.1} :=
  (definition75FullStarNonBottomEdgeEquiv input.full).trans
    (input.nonBottomEdgeEquiv.trans
      (Equiv.sumCongr (Equiv.refl (Fin 2))
        (definition75FullStarNonBottomEdgeEquiv input.deletionTarget_isFull).symm))

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
