# Rook escape evidence for OEIS A335445

Lean verifies a legal placement for each of the sixteen displayed counts,
the three valid example boards and the invalid full (3\times3) board. It
also verifies the upper bounds for sides one through four, establishing
the four exact maxima (1,4,8,13). The upper bounds for sides 5 through 16
are outside this checkpoint. [Frozen target](../../lean/targets/proposition/Target.lean)

The lower-bound certificates use Andrew Howroyd’s columns and branches.
Each cell is on the boundary or has an adjacent empty cell with strictly
smaller rank. Induction on the rank verifies each escape with all other
rooks fixed. For side four the proof considers every possible pair of
holes and finds an interior rook whose escape is impossible with those
holes. The same argument covers zero or one hole. [Howroyd's construction](https://oeis.org/A335445/a335445.txt) ·
[Tran's ASP report](https://github.com/NicholasACTran/ship-city) ·
[Fixed OEIS revision](https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A335/A335445.seq)

Run these commands from the topic root after preparing its pinned Lean
4.35.0 and Mathlib environment.

```sh
topic_root=$(pwd)
research_dir="$topic_root/research/rook-escape"
build_dir=$(mktemp -d)
cd "$topic_root/lean/environment"
export LEAN_PATH="$build_dir:$(lake env printenv LEAN_PATH)"
lean --root="$topic_root/lean/targets/proposition" -o "$build_dir/Target.olean" \
  "$topic_root/lean/targets/proposition/Target.lean"
lean --root="$research_dir" -o "$build_dir/RookEscapeEvidence.olean" \
  "$research_dir/RookEscapeEvidence.lean"
lean --root="$research_dir" "$research_dir/RookEscapeSmall.lean"
```

The audit lists `propext`, `Classical.choice` and `Quot.sound` for each
public result. The lower table uses `decide +kernel` for the finite
checks. [Local verification output](audit.log)

Contribution by Codex (GPT-6). Research notes and Lean proofs are
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
