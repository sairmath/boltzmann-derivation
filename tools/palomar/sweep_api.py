#!/usr/bin/env python3
"""Pre-build sweep for the Lean v4.35.0-rc3 / Mathlib v4.35.0-rc3 upgrade.

Applies only verified, mechanical renames, and only inside Lean code (comments
and string literals are left alone).  Every drop-in rename below was checked
with Lean against the new Mathlib: the deprecated name and its replacement have
alpha-equivalent statements with identical binder information.  The API rules
encode signature changes seen in the old (v4.32.1) vs new signatures:

* ``Finset.prod_le_prod`` / ``prod_le_one`` / ``prod_le_prod_of_subset_of_*``:
  the unprimed names now denote the ordered-monoid lemmas (formerly primed);
  the nonnegative-semiring lemmas used here are now suffixed ``₀`` with the same
  arguments.  The ``₀`` renames run before the primed -> unprimed renames.
  These run only with ``--finset-one-shot``; see FINSET_ONE_SHOT.
* ``measurable_pi_lambda f hf`` became ``Measurable.of_eval hf`` (the function
  argument is now implicit).

``--dry-run`` (default) prints counts; ``--apply`` edits files.
"""

import argparse
import collections
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
B = r"(?<![A-Za-z0-9_'.!?₀-₉])"   # not inside a longer identifier
A = r"(?![A-Za-z0-9_'!?₀-₉])"

# One-shot renames of names whose meaning changed (old unprimed -> `₀`, then
# old primed -> unprimed).  NOT idempotent: a second run would turn the renamed
# monoid lemmas into `₀` lemmas.  Applied once in the commit that added this
# file; only `--finset-one-shot` runs them again (on an unswept tree).
FINSET_ONE_SHOT = [
    (B + r"Finset\.prod_le_prod_of_subset_of_one_le" + A, "Finset.prod_le_prod_of_subset_of_one_le₀"),
    (B + r"Finset\.prod_le_prod_of_subset_of_le_one" + A, "Finset.prod_le_prod_of_subset_of_le_one₀"),
    (B + r"Finset\.prod_le_prod" + A, "Finset.prod_le_prod₀"),
    (B + r"Finset\.prod_le_one" + A, "Finset.prod_le_one₀"),
    (B + r"Finset\.prod_le_prod'" + A, "Finset.prod_le_prod"),
    (B + r"Finset\.prod_le_one'" + A, "Finset.prod_le_one"),
]

# Idempotent API rules, in application order
API_RULES = [
    (B + r"measurable_pi_lambda\s+_\s+", "Measurable.of_eval "),
    (B + r"measurable_pi_lambda" + A, "Measurable.of_eval"),
    (B + r"setOf\.\{", "Set.ofPred.{"),
    (B + r"cond_true" + A, "Bool.cond_true"),
    (B + r"cond_false" + A, "Bool.cond_false"),
]

# verified drop-in deprecated renames (same statement and binder information)
DROP_IN = {
    "if_pos": "ite_eq_left", "if_neg": "ite_eq_right",
    "dif_pos": "dite_eq_left", "dif_neg": "dite_eq_right",
    "if_true": "ite_true", "if_false": "ite_false",
    "Set.mem_setOf_eq": "Set.mem_ofPred_eq",
    "Set.setOf_and": "Set.ofPred_and", "Set.setOf_exists": "Set.ofPred_exists",
    "Set.setOf_false": "Set.ofPred_false", "Set.setOf_forall": "Set.ofPred_forall",
    "Set.setOf_mem_eq": "Set.ofPred_mem_eq", "Set.setOf_or": "Set.ofPred_or",
    "Set.setOf_true": "Set.ofPred_true", "Set.compl_setOf": "Set.compl_ofPred",
    "Set.iInter_setOf": "Set.iInter_ofPred", "Set.preimage_setOf_eq": "Set.preimage_ofPred_eq",
    "Set.range_restrict": "Set.range_domRestrict", "Set.restrict_def": "Set.domRestrict_def",
    "Set.setOf_eq_eq_singleton'": "Set.ofPred_eq_eq_singleton'",
    "Polynomial.finite_setOf_isRoot": "Polynomial.finite_setOfPred_isRoot",
    "List.getElem?_inj": "List.Nodup.getElem?_inj",
    "List.sum_le_card_nsmul": "List.sum_le_length_nsmul",
    "SimpleGraph.Walk.concat_isPath_iff": "SimpleGraph.Walk.isPath_concat",
    "continuousOn_iff_continuous_restrict": "continuousOn_iff_continuous_domRestrict",
    "Filter.eventuallyEq_univ": "Filter.eventuallyEqSet_univ",
    # the same lemmas through an opened namespace (no other candidate exists)
    "mem_setOf_eq": "mem_ofPred_eq", "setOf_and": "ofPred_and",
    "setOf_forall": "ofPred_forall", "setOf_or": "ofPred_or", "setOf_true": "ofPred_true",
    "eventuallyEq_univ": "eventuallyEqSet_univ",
}
RULES = API_RULES + [(B + re.escape(old) + A, new) for old, new in DROP_IN.items()]


def code_spans(text):
    """Yield (start, end, is_code) segments; comments and strings are not code."""
    i, n, start = 0, len(text), 0
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            yield start, i, True
            yield i, j, False
            i = start = j
        elif text.startswith("/-", i):
            depth, j = 0, i
            while j < n:
                if text.startswith("/-", j):
                    depth += 1; j += 2
                elif text.startswith("-/", j):
                    depth -= 1; j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            yield start, i, True
            yield i, j, False
            i = start = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            yield start, i, True
            yield i, j + 1, False
            i = start = j + 1
        else:
            i += 1
    yield start, n, True


def sweep(text, counts, rules):
    out = []
    for s, e, is_code in code_spans(text):
        seg = text[s:e]
        if is_code:
            for pattern, new in rules:
                seg, k = re.subn(pattern, new, seg)
                if k:
                    counts[new] += k
        out.append(seg)
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--apply", action="store_true")
    parser.add_argument("--finset-one-shot", action="store_true",
                        help="also run the non-idempotent Finset renames (unswept tree only)")
    args = parser.parse_args()
    rules = (FINSET_ONE_SHOT if args.finset_one_shot else []) + RULES
    counts = collections.Counter()
    files = 0
    for path in sorted((ROOT / "Boltzmann").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        new = sweep(text, counts, rules)
        if new != text:
            files += 1
            if args.apply:
                path.write_text(new, encoding="utf-8")
    for name, k in counts.most_common():
        print("%6d  -> %s" % (k, name))
    print("%s %d file(s), %d replacement(s)" % ("changed" if args.apply else "would change",
                                                files, sum(counts.values())))


if __name__ == "__main__":
    sys.exit(main())
