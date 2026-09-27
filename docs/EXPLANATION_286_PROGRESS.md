# Explanation batch 286: actual L0 and L1 in crowded preprocessing

For the same actual crowded trace, each recorded segment remains intact in the original starting state, and the original maximal-segment labels in the selected list are pairwise distinct. Cutting a selected atom makes that whole original segment non-intact, so it cannot be selected again.

A segment with at least two original lower M2 atoms necessarily meets upper: orient the segment between two such atoms, turn the upper atom's sight line around, and use the lower selected atom's every-top-port upper witness. This includes O-atoms and uses actual maximal-segment identity. Hence for threshold A >= 2, the actual chosen-label set L0 is included in the upper-crossing segments L1 touched by the same cut atom set. Their literal counts satisfy |L0| = number of operations and |L1| <= 2|L0|, reusing the proved top-port charge.

Strict target and isolated public audit pass pinned Lean4.32.1 trust=0, warnings as errors, autoImplicit=false and default budgets, with std3 only. This proves the first source relation for actual L0/L1, not the auxiliary-forest boundary inequalities13.2 or final gain13.1. Initial13.3 and original13.13/13.23 remain open.
