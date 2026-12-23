import Target
import Mathlib

namespace RookEscapeEvidence

local instance {n : ℕ} (p : EscapeCell n) : Decidable (escapeEdge p) := by
  unfold escapeEdge
  infer_instance

local instance {n : ℕ} (p q : EscapeCell n) : Decidable (escapeAdjacent p q) := by
  unfold escapeAdjacent
  infer_instance

private def previous {n : ℕ} (x : Fin n) : Fin n :=
  ⟨x.val - 1, (Nat.sub_le x.val 1).trans_lt x.isLt⟩

private def following {n : ℕ} (x : Fin n) : Fin n :=
  if h : x.val + 1 < n then ⟨x.val + 1, h⟩ else x

private def neighbor {n : ℕ} (p : EscapeCell n) (direction : Fin 4) : EscapeCell n :=
  ![(previous p.1, p.2), (following p.1, p.2), (p.1, previous p.2), (p.1, following p.2)]
    direction

/-- For each cell, either it is already on the boundary or it has a checked
adjacent empty cell at lower rank. -/
private def Certificate {n : ℕ} (board : Finset (EscapeCell n)) (rank : EscapeCell n → ℕ) :
    Prop :=
  ∀ p, escapeEdge p ∨ ∃ dir : Fin 4,
    escapeAdjacent p (neighbor p dir) ∧ neighbor p dir ∉ board ∧ rank (neighbor p dir) < rank p

private instance {n : ℕ} (board : Finset (EscapeCell n)) (rank : EscapeCell n → ℕ) :
    Decidable (Certificate board rank) := by
  unfold Certificate
  infer_instance

private theorem legal_of_certificate {n : ℕ} {board : Finset (EscapeCell n)}
    {rank : EscapeCell n → ℕ} (h : Certificate board rank) : escapeLegal board := by
  suffices reaches : ∀ p : EscapeCell n,
      ∃ q, escapeEdge q ∧ Relation.ReflTransGen
        (fun x y => escapeAdjacent x y ∧ y ∉ board) p q by
    exact fun p _ => reaches p
  intro p
  induction e : rank p using Nat.strong_induction_on generalizing p with
  | h r ih =>
    rcases h p with hb | ⟨dir, hAdj, hFree, hRank⟩
    · exact ⟨p, hb, Relation.ReflTransGen.refl⟩
    · obtain ⟨q, hq, hpath⟩ := ih (rank (neighbor p dir)) (by omega) (neighbor p dir) rfl
      exact ⟨q, hq, hpath.head ⟨hAdj, hFree⟩⟩

/-- Howroyd's column construction, with zero-based row and column numbers. -/
private def columnHole (n r c : ℕ) : Bool :=
  decide (r + 1 < n ∧ c % 3 = 2 ∧ c + (if n % 3 = 0 then 3 else 1) < n)

private def branchHole (n r c : ℕ) : Bool :=
  decide (n % 3 = 0 ∧
    ((r = 1 ∧ c + 1 = n) ∨
      (0 < r ∧ r + 1 < n ∧ r % 3 = 0 ∧ (c + 3 = n ∨ c + 2 = n))))

private def sourceBoard (n : ℕ) : Finset (EscapeCell n) :=
  Finset.univ.filter fun p => !(columnHole n p.1.val p.2.val || branchHole n p.1.val p.2.val)

private def sourceRank {n : ℕ} (p : EscapeCell n) : ℕ :=
  if columnHole n p.1.val p.2.val then p.1.val
  else if branchHole n p.1.val p.2.val then
    p.1.val + (p.2.val + 4 - n)
  else n + 4

def tableValues : Fin 16 → ℕ :=
  ![1, 4, 8, 13, 21, 28, 37, 50, 60, 73, 91, 104, 121, 144, 160, 181]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem source_certificates :
    ∀ i : Fin 16, Certificate (sourceBoard (i.val + 1)) sourceRank ∧
      (sourceBoard (i.val + 1)).card = tableValues i := by
  decide +kernel

/-- All sixteen lower bounds for the exact frozen escape rule. -/
theorem source_lower_at (i : Fin 16) :
    ∃ s : Finset (EscapeCell (i.val + 1)), escapeLegal s ∧ s.card = tableValues i :=
  ⟨_, legal_of_certificate (source_certificates i).1, (source_certificates i).2⟩

theorem source_table_lower :
    ∃ ms : Fin 16 → ℕ, List.ofFn ms = [1,4,8,13,21,28,37,50,60,73,91,104,121,144,160,181] ∧
      ∀ i : Fin 16, ∃ s : Finset (EscapeCell (i.val + 1)), escapeLegal s ∧ s.card = ms i := by
  refine ⟨tableValues, by decide, fun i => ?_⟩
  exact source_lower_at i

#print axioms source_table_lower


def sampleBoard (n : ℕ) (holes : List (ℕ × ℕ)) : Finset (EscapeCell n) :=
  Finset.univ.filter fun p => (p.1.val + 1, p.2.val + 1) ∉ holes

theorem sampleBoard_except (n : ℕ) (holes : List (ℕ × ℕ)) :
    escapeExcept holes (sampleBoard n holes) := by
  intro p
  simp [sampleBoard]

private theorem legal_of_boundary {n : ℕ} {s : Finset (EscapeCell n)}
    (h : ∀ p ∈ s, escapeEdge p) : escapeLegal s :=
  fun p hp => ⟨p, h p hp, Relation.ReflTransGen.refl⟩

private def rankFour (p : EscapeCell 4) : ℕ :=
  if p ∈ sampleBoard 4 [(2,4),(3,1),(3,2)] then 3
  else if p = (2,1) then 1 else 0

theorem legal_samples :
    (∃ s : Finset (EscapeCell 2), escapeExcept [] s ∧ escapeLegal s ∧ s.card = 4) ∧
    (∃ s : Finset (EscapeCell 3), escapeExcept [(2,2)] s ∧ escapeLegal s ∧ s.card = 8) ∧
    (∃ s : Finset (EscapeCell 4), escapeExcept [(2,4),(3,1),(3,2)] s ∧ escapeLegal s ∧ s.card = 13) := by
  refine ⟨⟨_, sampleBoard_except 2 [], legal_of_boundary (by decide), by decide⟩,
    ⟨_, sampleBoard_except 3 [(2,2)], legal_of_boundary (by decide), by decide⟩,
    ⟨_, sampleBoard_except 4 [(2,4),(3,1),(3,2)], ?_, by decide⟩⟩
  exact legal_of_certificate (show Certificate _ rankFour from by decide)

#print axioms legal_samples

end RookEscapeEvidence
