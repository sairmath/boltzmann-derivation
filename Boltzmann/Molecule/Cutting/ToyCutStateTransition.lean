module

public import Boltzmann.Molecule.Cutting.ToyCutIncidenceMap
public import Boltzmann.Molecule.Cutting.ToyCutRefinementResidual
public import Boltzmann.Molecule.Cutting.ToyRefinementEntries

/-!
# The next actual fixed state retains the original state correspondence

An existing local correspondence from the fixed raw state on `S` is
updated by an actual cut of the corresponding selected atoms. The new
map is the composition of the original residual collapse, the refinement
functor, and the actual standalone fixed-output map. Its atom decoder
keeps the same original identity. This is one state transition, not a
proof of a complete Model I run or its count bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

private def residualInverseMap (M : RawIncidence) (S S' : Finset M.Atom)
    (hsub : S' ⊆ S) (hC : M.IsCMolecule) :
    (M.toyRefinementPiece S' S').ToyCutIncidenceMap
      ((M.toyRefinementPiece S S).toyRefinementPiece
        (M.toyRefinementAtoms S S') (M.toyRefinementAtoms S S')) := by
  have hp := M.toyRefinementResidual_symm_preserves S S' hsub hC
  exact
    { atoms := (M.toyRefinementResidualAtomEquiv S S' hsub).symm
      ports := (M.toyRefinementResidualPortEquiv S S' hsub).symm
      edges := (M.toyRefinementResidualEdgeEquiv S S' hsub).symm.toEmbedding
      atomKind := hp.1
      portAtom := hp.2.1
      portSide := hp.2.2.1
      portEdge := hp.2.2.2.1
      edgeForm := hp.2.2.2.2 }

private def refinementAt {R N : RawIncidence} (map : R.ToyCutIncidenceMap N)
    (hC : R.IsCMolecule) (T : Finset R.Atom) (Q : Finset N.Atom)
    (hQ : T.map map.atoms.toEmbedding = Q) :
    (R.toyRefinementPiece T T).ToyCutIncidenceMap (N.toyRefinementPiece Q Q) :=
  hQ ▸ map.refinement hC T T

private theorem refinementAt_atom {R N : RawIncidence} (map : R.ToyCutIncidenceMap N)
    (hC : R.IsCMolecule) (T : Finset R.Atom) (Q : Finset N.Atom)
    (hQ : T.map map.atoms.toEmbedding = Q) (a : (R.toyRefinementPiece T T).Atom) :
    (N.toyFreeAtomEquiv Q ((refinementAt map hC T Q hQ).atoms a)).1 =
      map.atoms (R.toyFreeAtomEquiv T a).1 := by
  subst Q
  exact toyRelineRefinement_atom_decode map.atoms T T a

variable (M : RawIncidence) (S : Finset M.Atom) {data : MoleculeData}
  (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)

/-- Select original atoms through the current actual state's atom correspondence. -/
def toyCutStateSelection (A : Finset M.Atom) : Finset data.incidence.Atom :=
  (M.toyRefinementAtoms S A).map stateMap.atoms.toEmbedding

/-- Selection membership is read on the same original atom identity. -/
@[simp] theorem mem_toyCutStateSelection (A : Finset M.Atom) (a : data.incidence.Atom) :
    a ∈ M.toyCutStateSelection S stateMap A ↔
      (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).1 ∈ A := by
  simp only [toyCutStateSelection, Finset.mem_map_equiv]
  exact M.mem_toyRefinementAtoms S A _

/-- The complement in the actual molecule is exactly the mapped original
residual carrier. This also holds when selection is restricted implicitly to `S`. -/
theorem toyCutStateSelection_compl (A : Finset M.Atom) :
    (M.toyRefinementAtoms S (S \ A)).map stateMap.atoms.toEmbedding =
      (M.toyCutStateSelection S stateMap A)ᶜ := by
  rw [M.toyRefinementAtoms_sdiff, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl S),
    Finset.map_sdiff, Finset.map_univ_equiv]
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compl]
  rfl

/-- For a genuine source-state selection `A ⊆ S`, decoding the actual
selected atoms recovers all and only the original `A`. -/
theorem toyCutStateSelection_original (A : Finset M.Atom) (hAS : A ⊆ S) :
    (M.toyCutStateSelection S stateMap A).image
      (fun a => (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).1) = A := by
  ext a
  constructor
  · rintro ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    exact (M.mem_toyCutStateSelection S stateMap A n).mp hn
  · intro ha
    let n := (M.toyFreeAtomEquiv S).symm ⟨a, hAS ha⟩
    refine Finset.mem_image.mpr ⟨stateMap.atoms n, ?_, ?_⟩
    · apply (M.mem_toyCutStateSelection S stateMap A _).mpr
      simpa [n] using ha
    · simp [n]

/-- Update the local state correspondence by cutting only the actual fixed
remainder. All three component maps are the existing explicit maps. -/
def toyCutStateTransition (hC : M.IsCMolecule) (hdata : data.WellFormed)
    (A : Finset M.Atom) :
    (M.toyRefinementPiece (S \ A) (S \ A)).ToyCutIncidenceMap
      (data.toyCutOutput hdata (M.toyCutStateSelection S stateMap A) false).incidence :=
  ((residualInverseMap M S (S \ A) Finset.sdiff_subset hC).trans
    (refinementAt stateMap (M.toyRefinementPiece_isCMolecule hC S S)
      (M.toyRefinementAtoms S (S \ A)) (M.toyCutStateSelection S stateMap A)ᶜ
      (M.toyCutStateSelection_compl S stateMap A))).trans
    (data.toyCutFixedStateMap hdata
      (stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule hC S S))
      (M.toyCutStateSelection S stateMap A))

/-- Following the new output atom through the old actual-state decoder
returns precisely the original atom in `S \ A`. -/
theorem toyCutStateTransition_atom_decode (hC : M.IsCMolecule) (hdata : data.WellFormed)
    (A : Finset M.Atom) (a : (M.toyRefinementPiece (S \ A) (S \ A)).Atom) :
    (M.toyFreeAtomEquiv S (stateMap.atoms.symm
      (data.toyCutOutputAtoms hdata (M.toyCutStateSelection S stateMap A) false
        ((M.toyCutStateTransition S stateMap hC hdata A).atoms a)).1)).1 =
      (M.toyFreeAtomEquiv (S \ A) a).1 := by
  let T := M.toyRefinementAtoms S (S \ A)
  let Q := (M.toyCutStateSelection S stateMap A)ᶜ
  let collapse := residualInverseMap M S (S \ A) Finset.sdiff_subset hC
  let refineMap := refinementAt stateMap (M.toyRefinementPiece_isCMolecule hC S S)
    T Q (M.toyCutStateSelection_compl S stateMap A)
  change (M.toyFreeAtomEquiv S (stateMap.atoms.symm
    (data.incidence.toyCutOutputAtomEquiv (M.toyCutStateSelection S stateMap A)
      (data.toyCutLayers hdata _) (data.toyCutLinks hdata _)
      (data.toyCutData_wellFormed hdata _) false
      (data.incidence.toyCutOutputFixedAtomEquiv (M.toyCutStateSelection S stateMap A)
        (data.toyCutLayers hdata _) (data.toyCutLinks hdata _)
        (data.toyCutData_wellFormed hdata _) (refineMap.atoms (collapse.atoms a)))).1)).1 = _
  rw [data.incidence.toyCutOutputFixed_atom_decode]
  rw [refinementAt_atom, Equiv.symm_apply_apply]
  have h := M.toyRefinementResidual_atom_decode S (S \ A) Finset.sdiff_subset
    ((M.toyRefinementResidualAtomEquiv S (S \ A) Finset.sdiff_subset).symm a)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end

end Boltzmann.Molecule.RawIncidence
