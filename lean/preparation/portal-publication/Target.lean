import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

abbrev EscapeCell (n : ℕ) := Fin n × Fin n

def escapeAdjacent {n : ℕ} (p q : EscapeCell n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

def escapeEdge {n : ℕ} (p : EscapeCell n) : Prop :=
  p.1.val = 0 ∨ p.2.val = 0 ∨ p.1.val + 1 = n ∨ p.2.val + 1 = n

def escapeLegal {n : ℕ} (s : Finset (EscapeCell n)) : Prop :=
  ∀ p ∈ s, ∃ q : EscapeCell n, escapeEdge q ∧
    Relation.ReflTransGen (fun x y => escapeAdjacent x y ∧ y ∉ s) p q

def escapeMaximum (n m : ℕ) : Prop :=
  (∃ s : Finset (EscapeCell n), escapeLegal s ∧ s.card = m) ∧
    ∀ t : Finset (EscapeCell n), escapeLegal t → t.card ≤ m

def escapeExcept {n : ℕ} (holes : List (ℕ × ℕ)) (s : Finset (EscapeCell n)) : Prop :=
  ∀ x : EscapeCell n, x ∈ s ↔ (x.1.val + 1, x.2.val + 1) ∉ holes

def wishpool_target_prop : Prop :=
  (∃ ms : Fin 16 → ℕ, List.ofFn ms = [1,4,8,13,21,28,37,50,60,73,91,104,121,144,160,181] ∧
    ∀ i : Fin 16, escapeMaximum (i.val + 1) (ms i)) ∧
  (∃ s : Finset (EscapeCell 2), escapeExcept [] s ∧ escapeLegal s ∧ s.card = 4) ∧
  (∃ s : Finset (EscapeCell 3), escapeExcept [] s ∧ ¬ escapeLegal s) ∧
  (∃ s : Finset (EscapeCell 3), escapeExcept [(2,2)] s ∧ escapeLegal s ∧ s.card = 8) ∧
  (∃ s : Finset (EscapeCell 4), escapeExcept [(2,4),(3,1),(3,2)] s ∧ escapeLegal s ∧ s.card = 13)
