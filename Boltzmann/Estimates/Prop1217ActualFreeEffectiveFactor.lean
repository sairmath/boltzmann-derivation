module

public import Boltzmann.Estimates.Prop1217ActualFreeEffectivePairs
public import Boltzmann.Molecule.Section10.Proposition101Molecule

/-!
# Actual native OWN factors read the original physical configuration

The existing free-output splitting data reads the constructed OWN pair at
exactly its original bottom-end positions. Normalized original labels
give the identical distance, hence the identical relaxed factor with the
same boundary convention. The relaxed threshold is precisely the actual
Definition9.4 position threshold. Equality belongs to the geometric near
case; the strict far case keeps the original epsilon^upsilon factor.
No initialLink field or other physical splitting-data field is replaced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

/-- Normalized labels read any original unordered bottom pair at the
literal original physical positions, without a label-alignment premise. -/
theorem q1217_original_bottom_pair_distance (data : MoleculeData) (wf : data.WellFormed)
    {d : ℕ} (labels : NormalizedLineLabeling data.incidence)
    (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (pair : Sym2 data.incidence.BottomEnd) :
    particleLinePairDistance labels.toLineLabeling
      (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed labels source)
      (Sym2.map (fun ending => data.incidence.lineOfEdge ending.val) pair) =
        initialLinkPairDistance (fun ending => (source ending.val).1) pair := by
  induction pair using Sym2.inductionOn with
  | _ first second =>
    simp only [Sym2.map_mk, particleLinePairDistance_mk,
      NormalizedLineLabeling.toLineLabeling_apply,
      definition73NormalizedBottomEndConfiguration_apply,
      wf.lineEndWellFormed.bottomEndOf_lineOfEdge]
    rfl

/-- The actual free splitting-data reader preserves the distance of
the SAME reached OWN pair, on the original physical source D. -/
theorem q1217_actual_free_effective_distance (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (edge : q1217ActualFreeEffectiveEdge M lowest A candidate) :
    initialLinkPairDistance
      (fun ending => (p1218_actual_output_splittingData M.data M.wellFormed A true D).x ending.val)
      (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge) =
        initialLinkPairDistance (fun ending => D.x ending.val)
          (initialLinkReplacementBottomEndpoints M lowest candidate edge.val) := by
  have phases := q1217_actual_free_effective_phase_pair M lowest A closed candidate
    (fun e => (D.x e, D.v e)) edge
  have distance := congrArg (fun pair => initialLinkPairDistance Prod.fst pair) phases
  simp only [initialLinkPairDistance_map, Function.comp_def] at distance
  exact distance

/-- The native OWN factor is the exact original replacement factor's
single term, including its original boundary convention. -/
theorem q1217_actual_free_effective_single_factor (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (labels : NormalizedLineLabeling M.data.incidence) (convention : InitialLinkBoundaryConvention)
    (edge : q1217ActualFreeEffectiveEdge M lowest A candidate) :
    initialLinkRelaxedFactor convention d D.eps
      (initialLinkPairDistance
        (fun ending => (p1218_actual_output_splittingData M.data M.wellFormed A true D).x ending.val)
        (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge)) =
      initialLinkRelaxedFactor convention d D.eps
        (particleLinePairDistance labels.toLineLabeling
          (definition73NormalizedBottomEndConfiguration M.wellFormed.lineEndWellFormed labels
            (fun e => (D.x e, D.v e)))
          (Sym2.map (fun ending => M.data.incidence.lineOfEdge ending.val)
            (initialLinkReplacementBottomEndpoints M lowest candidate edge.val))) := by
  rw [q1217_actual_free_effective_distance,
    q1217_original_bottom_pair_distance M.data M.wellFormed labels
      (fun e => (D.x e, D.v e)) (initialLinkReplacementBottomEndpoints M lowest candidate edge.val)]

/-- The true native geometric threshold is the original relaxed-factor
threshold, on the SAME unchanged physical epsilon and dimension. -/
theorem q1217_actual_relaxed_threshold (data : MoleculeData) (wf : data.WellFormed)
    (A : Finset data.incidence.Atom) (side : Bool) {d : ℕ} (D : data.incidence.SplittingData d) :
    initialLinkRelaxedThreshold d D.eps =
      (p1218_actual_output_splittingData data wf A side D).epsOneMinusUpsilon := rfl

/-- Every actual native OWN term belongs either to the genuine geometric
near case, INCLUDING equality, or pays its original strict-far factor. -/
theorem q1217_actual_free_effective_near_or_far (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : M.data.incidence.SplittingData d) (convention : InitialLinkBoundaryConvention)
    (edge : q1217ActualFreeEffectiveEdge M lowest A candidate) :
    let native := p1218_actual_output_splittingData M.data M.wellFormed A true D
    let separation := initialLinkPairDistance (fun ending => native.x ending.val)
      (q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge)
    separation ≤ native.epsOneMinusUpsilon ∨
      native.epsOneMinusUpsilon < separation ∧
        initialLinkRelaxedFactor convention d D.eps separation = initialLinkFarFactor d D.eps := by
  intro native separation
  rcases le_or_gt separation native.epsOneMinusUpsilon with near | far
  · exact Or.inl near
  · exact Or.inr ⟨far, initialLinkRelaxedFactor_of_gt convention far⟩

end Boltzmann.HardSphere
