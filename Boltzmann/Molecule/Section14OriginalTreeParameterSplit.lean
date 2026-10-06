module

public import Boltzmann.Molecule.Section14OriginalBinarySplit
public import Boltzmann.Molecule.Section14ZeroCollisionFormula
public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Proposition 14.4: original root/child angular product coordinates

The actual root and the two actual child descendant sets give a bijection
of the original atom carrier. The standard finite-product measurable
equivalences then separate exactly one native root angular triple and the
two complete child parameter families. Missing children have the native
empty-product measure. The arbitrary whole source test is retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory
open scoped ENNReal
noncomputable section

variable (M : LabeledMolecule) (root : M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf root = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)

local notation "First" => {atom : M.data.incidence.Atom // atom ∈ M.section14OriginalChildDescendants root presentation 0}
local notation "Second" => {atom : M.data.incidence.Atom // atom ∈ M.section14OriginalChildDescendants root presentation 1}

private theorem root_not_branch (slot : Fin 2) :
    root ∉ M.section14OriginalChildDescendants root presentation slot := by
  unfold section14OriginalChildDescendants
  cases equation : M.section14OriginalChildAtSlot root presentation slot with
  | none => exact Finset.notMem_empty _
  | some child =>
      intro member
      have step := (M.section14_parent_iff_original_child_slot root child presentation).mpr ⟨slot, equation⟩
      exact M.wellFormed.parentAcyclic root
        (Relation.TransGen.head' step ((M.data.incidence.mem_descendantsOf child root).mp member))

private def indexEquiv : Unit ⊕ (First ⊕ Second) ≃ M.data.incidence.Atom := by
  let read : Unit ⊕ (First ⊕ Second) → M.data.incidence.Atom := fun index =>
    match index with
    | .inl _ => root
    | .inr (.inl atom) => atom.1
    | .inr (.inr atom) => atom.1
  have split := M.section14_original_binary_root_split root allDescendants rhoZero presentation
  apply Equiv.ofBijective read
  constructor
  · intro first second equal
    cases first with
    | inl firstUnit =>
        cases second with
        | inl secondUnit => exact congrArg Sum.inl (Subsingleton.elim _ _)
        | inr atom =>
            cases atom with
            | inl atom =>
                change root = atom.1 at equal
                exact False.elim (root_not_branch M root presentation 0 (by simpa only [← equal] using atom.2))
            | inr atom =>
                change root = atom.1 at equal
                exact False.elim (root_not_branch M root presentation 1 (by simpa only [← equal] using atom.2))
    | inr first =>
        cases first with
        | inl first =>
            cases second with
            | inl _ =>
                change first.1 = root at equal
                exact False.elim (root_not_branch M root presentation 0 (by simpa only [equal] using first.2))
            | inr second =>
                cases second with
                | inl second => exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext equal)
                | inr second =>
                    change first.1 = second.1 at equal
                    exact False.elim (Finset.disjoint_left.mp split.1 first.2 (equal.symm ▸ second.2))
        | inr first =>
            cases second with
            | inl _ =>
                change first.1 = root at equal
                exact False.elim (root_not_branch M root presentation 1 (by simpa only [equal] using first.2))
            | inr second =>
                cases second with
                | inl second =>
                    change first.1 = second.1 at equal
                    exact False.elim (Finset.disjoint_left.mp split.1 (equal.symm ▸ second.2) first.2)
                | inr second => exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext equal)
  · intro atom
    have member : atom ∈ insert root
        (M.section14OriginalChildDescendants root presentation 0 ∪ M.section14OriginalChildDescendants root presentation 1) := by
      rw [← split.2.1]
      exact Finset.mem_univ _
    rcases Finset.mem_insert.mp member with equal | branches
    · exact ⟨.inl (), equal.symm⟩
    · rcases Finset.mem_union.mp branches with first | second
      · exact ⟨.inr (.inl ⟨atom, first⟩), rfl⟩
      · exact ⟨.inr (.inr ⟨atom, second⟩), rfl⟩

variable (d : ℕ)
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)
local notation "mu" => Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- The actual atom-indexed angular family split into the original root
and the complete two original child descendant families. -/
def section14OriginalTreeParameterSplit :
    (M.data.incidence.Atom → Parameters) ≃ᵐ Parameters × ((First → Parameters) × (Second → Parameters)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : M.data.incidence.Atom => Parameters)
    (indexEquiv M root allDescendants rhoZero presentation)).symm.trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ (First ⊕ Second) => Parameters)).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique (fun _ : Unit => Parameters))
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : First ⊕ Second => Parameters))))

/-- The forward chart reads precisely the original root and child labels. -/
theorem section14OriginalTreeParameterSplit_readers (values : M.data.incidence.Atom → Parameters) :
    M.section14OriginalTreeParameterSplit root allDescendants rhoZero presentation d values =
      (values root, (fun atom : First => values atom.1, fun atom : Second => values atom.1)) := by
  rfl

/-- The exact native product law separates with coefficient one, including
the empty parameter carrier of an absent child. -/
theorem measurePreserving_section14OriginalTreeParameterSplit :
    MeasurePreserving (M.section14OriginalTreeParameterSplit root allDescendants rhoZero presentation d)
      (Measure.pi (fun _ : M.data.incidence.Atom => mu))
      ((mu).prod ((Measure.pi (fun _ : First => mu)).prod (Measure.pi (fun _ : Second => mu)))) := by
  letI : SigmaFinite (mu) := inferInstance
  have initial := (measurePreserving_piCongrLeft (fun _ : M.data.incidence.Atom => mu)
    (indexEquiv M root allDescendants rhoZero presentation)).symm
  have middle := measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ (First ⊕ Second) => mu)
  have last := (measurePreserving_piUnique (fun _ : Unit => mu)).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : First ⊕ Second => mu))
  exact last.comp (middle.comp initial)

/-- Exact root/child Fubini for an arbitrary original whole angular test.
No independence or source-product identity is assumed for that test. -/
theorem section14_lintegral_original_tree_parameter_fubini
    {Q : (M.data.incidence.Atom → Parameters) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ values, Q values ∂Measure.pi (fun _ : M.data.incidence.Atom => mu)) =
      ∫⁻ rootParameters, ∫⁻ firstParameters, ∫⁻ secondParameters,
        Q ((M.section14OriginalTreeParameterSplit root allDescendants rhoZero presentation d).symm
          (rootParameters, (firstParameters, secondParameters)))
        ∂Measure.pi (fun _ : Second => mu)
        ∂Measure.pi (fun _ : First => mu) ∂mu := by
  letI : SigmaFinite (mu) := inferInstance
  let chart := M.section14OriginalTreeParameterSplit root allDescendants rhoZero presentation d
  have htest := hQ.comp chart.symm.measurable
  calc
    _ = ∫⁻ point, Q (chart.symm point)
        ∂(mu).prod ((Measure.pi (fun _ : First => mu)).prod (Measure.pi (fun _ : Second => mu))) :=
      ((M.measurePreserving_section14OriginalTreeParameterSplit root allDescendants rhoZero presentation d).symm.lintegral_comp hQ).symm
    _ = _ := by
      change (∫⁻ point, (Q ∘ chart.symm) point ∂(mu).prod
        ((Measure.pi (fun _ : First => mu)).prod (Measure.pi (fun _ : Second => mu)))) = _
      rw [lintegral_prod _ htest.aemeasurable]
      apply lintegral_congr
      intro rootParameters
      exact lintegral_prod _ ((htest.comp (measurable_const.prodMk measurable_id)).aemeasurable)

end
end Boltzmann.Molecule.LabeledMolecule
