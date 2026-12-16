module

public import Boltzmann.Molecule.Cutting.ToyCutOutputFixed
public import Boltzmann.Molecule.Cutting.ToyCutRelineShapes
public import Boltzmann.Molecule.Cutting.ToyRefinementEntries
public import Boltzmann.Molecule.Cutting.ToyCutIncidence

/-!
# Current forms on the genuine fixed output

The actual fixed-output maps transport the existing current-state forms
and shape predicates. In particular a subsequent cut selects original
atoms `B ⊆ Aᶜ` in the standalone fixed molecule and has exactly the
original `piecePortForm Aᶜ B` at its selected ports. The first free output
is not an input to this second cut. This file proves local forms and
shapes, not a complete multi-step molecule or link decomposition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section

variable (M : RawIncidence) (A : Finset M.Atom)
  (layers : LayerData (M.toyCutRaw A).toyCutReline)
  (links : InitialLinkData (M.toyCutRaw A).toyCutReline)
  (hcut : (⟨(M.toyCutRaw A).toyCutReline, layers, links⟩ : MoleculeData).WellFormed)

private abbrev residual : RawIncidence := M.toyRefinementPiece Aᶜ Aᶜ
private abbrev output : MoleculeData := M.toyCutOutputData A layers links hcut false
private abbrev atoms := M.toyCutOutputFixedAtomEquiv A layers links hcut
private abbrev ports := M.toyCutOutputFixedPortEquiv A layers links hcut
private abbrev edges := M.toyCutOutputFixedEdgeEmbedding A layers links hcut

/-- Every actual fixed-output atom retains its original C-kind. -/
theorem toyCutOutputFixed_isCMolecule (hC : M.IsCMolecule) :
    (output M A layers links hcut).incidence.IsCMolecule := by
  intro a
  rw [M.toyCutOutput_atomKind]
  exact hC _

/-- Every current-state free-piece form is transported through the actual maps. -/
theorem toyCutOutputFixed_piecePortForm (hC : M.IsCMolecule)
    (S T : Finset (residual M A).Atom) (p : (residual M A).Port) :
    (output M A layers links hcut).incidence.piecePortForm
      (S.map (atoms M A layers links hcut).toEmbedding)
      (T.map (atoms M A layers links hcut).toEmbedding)
      (ports M A layers links hcut p) = (residual M A).piecePortForm S T p := by
  obtain ⟨_, ha, hs, he, hf⟩ := M.toyCutOutputFixed_preserves A layers links hcut hC
  exact toyReline_piecePortForm (atoms M A layers links hcut)
    (ports M A layers links hcut) (edges M A layers links hcut)
    (M.toyRefinementPiece_isCMolecule hC Aᶜ Aᶜ)
    (M.toyCutOutputFixed_isCMolecule A layers links hcut hC) ha hs he hf S T p

/-- All elementary alternatives agree on the exact mapped current state and piece. -/
theorem toyCutOutputFixed_elementary (hC : M.IsCMolecule)
    (S T : Finset (residual M A).Atom) :
    (output M A layers links hcut).incidence.PieceIsElementary
      (S.map (atoms M A layers links hcut).toEmbedding)
      (T.map (atoms M A layers links hcut).toEmbedding) ↔
        (residual M A).PieceIsElementary S T := by
  obtain ⟨_, ha, hs, he, hf⟩ := M.toyCutOutputFixed_preserves A layers links hcut hC
  exact toyReline_pieceIsElementary (atoms M A layers links hcut)
    (ports M A layers links hcut) (edges M A layers links hcut)
    (M.toyRefinementPiece_isCMolecule hC Aᶜ Aᶜ)
    (M.toyCutOutputFixed_isCMolecule A layers links hcut hC) ha hs he hf S T

/-- The original thirty-three predicate agrees on the same actual mapped atoms. -/
theorem toyCutOutputFixed_thirtyThree (hC : M.IsCMolecule)
    (S T : Finset (residual M A).Atom) :
    (output M A layers links hcut).incidence.PieceIsThirtyThree
      (S.map (atoms M A layers links hcut).toEmbedding)
      (T.map (atoms M A layers links hcut).toEmbedding) ↔
        (residual M A).PieceIsThirtyThree S T := by
  obtain ⟨_, ha, hs, he, hf⟩ := M.toyCutOutputFixed_preserves A layers links hcut hC
  exact toyReline_pieceIsThirtyThree (atoms M A layers links hcut)
    (ports M A layers links hcut) (edges M A layers links hcut)
    (M.toyRefinementPiece_isCMolecule hC Aᶜ Aᶜ)
    (M.toyCutOutputFixed_isCMolecule A layers links hcut hC) ha hs he hf S T

/-- Selecting original surviving atoms in the fixed output reads precisely
the original next-piece form, including the previously fixed boundary. -/
theorem toyCutOutputFixed_next_piecePortForm
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (B : Finset M.Atom) (hBA : B ⊆ Aᶜ) (p : (residual M A).Port)
    (hp : M.portAtom (M.toyFreePortEquiv Aᶜ p).1 ∈ B) :
    (output M A layers links hcut).incidence.piecePortForm Finset.univ
      ((M.toyRefinementAtoms Aᶜ B).map (atoms M A layers links hcut).toEmbedding)
      (ports M A layers links hcut p) =
        M.piecePortForm Aᶜ B (M.toyFreePortEquiv Aᶜ p).1 := by
  have hn := M.toyRefinementPiece_nested_form hpath hC
    (S := Aᶜ) (A := Aᶜ) (B := ∅) (C := B)
    (Finset.Subset.refl _) (Finset.empty_subset _) (by simpa using hBA) p hp
  have ht := M.toyCutOutputFixed_piecePortForm A layers links hcut hC
    Finset.univ (M.toyRefinementAtoms Aᶜ B) p
  rw [Finset.map_univ_equiv] at ht
  rw [ht]
  simpa only [Finset.sdiff_empty,
    M.toyRefinementAtoms_eq_univ (Finset.Subset.refl Aᶜ)] using hn

/-- The actual next cut is performed on the standalone fixed molecule.
At every selected port its emitted form is the original current-state form. -/
theorem toyCutOutputFixed_next_cut_portForm
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (B : Finset M.Atom) (hBA : B ⊆ Aᶜ) (p : (residual M A).Port)
    (hp : M.portAtom (M.toyFreePortEquiv Aᶜ p).1 ∈ B) :
    let F := (output M A layers links hcut).incidence
    let selected := (M.toyRefinementAtoms Aᶜ B).map
      (atoms M A layers links hcut).toEmbedding
    let port := ports M A layers links hcut p
    (F.toyCutIncidence selected).edgeForm ((F.toyCutIncidence selected).portEdge port) =
      M.piecePortForm Aᶜ B (M.toyFreePortEquiv Aᶜ p).1 := by
  dsimp only
  have ha := (M.toyCutOutputFixed_preserves A layers links hcut hC).2.1 p
  have hmem : (output M A layers links hcut).incidence.portAtom
      (ports M A layers links hcut p) ∈
      (M.toyRefinementAtoms Aᶜ B).map (atoms M A layers links hcut).toEmbedding := by
    rw [ha]
    apply Finset.mem_map.mpr
    refine ⟨(residual M A).portAtom p, ?_, rfl⟩
    rw [M.mem_toyRefinementAtoms, M.toyFreePiece_portAtom]
    exact hp
  change ((output M A layers links hcut).incidence.toyCutRaw _).edgeForm
    (((output M A layers links hcut).incidence.toyCutRaw _).portEdge _) = _
  rw [(output M A layers links hcut).incidence.toyCutRaw_free_portForm _
    (M.toyCutOutputData_wellFormed A layers links hcut false).linePathWellFormed
    (M.toyCutOutputFixed_isCMolecule A layers links hcut hC) _ hmem]
  exact M.toyCutOutputFixed_next_piecePortForm A layers links hcut hpath hC B hBA p hp

end

end Boltzmann.Molecule.RawIncidence
