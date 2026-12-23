import RookEscapeEvidence

namespace RookEscapeEvidence

local instance {n : ℕ} (p : EscapeCell n) : Decidable (escapeEdge p) := by
  unfold escapeEdge
  infer_instance

local instance {n : ℕ} (p q : EscapeCell n) : Decidable (escapeAdjacent p q) := by
  unfold escapeAdjacent
  infer_instance

private theorem adjacent_irrefl {n : ℕ} (p : EscapeCell n) : ¬ escapeAdjacent p p := by
  simp [escapeAdjacent]

private def candidate {n : ℕ} (a b p : EscapeCell n) : Prop :=
  escapeEdge p ∨
    (escapeAdjacent p a ∧ (escapeEdge a ∨ (escapeAdjacent a b ∧ escapeEdge b))) ∨
      (escapeAdjacent p b ∧ (escapeEdge b ∨ (escapeAdjacent b a ∧ escapeEdge a)))

private instance {n : ℕ} (a b p : EscapeCell n) : Decidable (candidate a b p) := by
  unfold candidate
  infer_instance

private theorem candidate_step {n : ℕ} {a b u v : EscapeCell n}
    (huv : escapeAdjacent u v) (hv : v = a ∨ v = b) :
    candidate a b v → candidate a b u := by
  rcases hv with rfl | rfl
  · rintro (h | ⟨h, _⟩ | ⟨hab, h | ⟨_, h⟩⟩)
    · exact Or.inr (Or.inl ⟨huv, Or.inl h⟩)
    · exact (adjacent_irrefl _ h).elim
    · exact Or.inr (Or.inl ⟨huv, Or.inr ⟨hab, h⟩⟩)
    · exact Or.inr (Or.inl ⟨huv, Or.inl h⟩)
  · rintro (h | ⟨hba, h | ⟨_, h⟩⟩ | ⟨h, _⟩)
    · exact Or.inr (Or.inr ⟨huv, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨huv, Or.inr ⟨hba, h⟩⟩)
    · exact Or.inr (Or.inr ⟨huv, Or.inl h⟩)
    · exact (adjacent_irrefl _ h).elim

private theorem escape_of_two_holes {n : ℕ} {s : Finset (EscapeCell n)}
    {a b p q : EscapeCell n} (hholes : ∀ v ∉ s, v = a ∨ v = b)
    (hq : escapeEdge q)
    (hpath : Relation.ReflTransGen (fun x y => escapeAdjacent x y ∧ y ∉ s) p q) :
    candidate a b p := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hq
  | head hstep _ ih => exact candidate_step hstep.1 (hholes _ hstep.2) ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem infeasible_hole_pairs :
    ∀ (a b : EscapeCell 4), ∃ p : EscapeCell 4, p ≠ a ∧ p ≠ b ∧ ¬ candidate a b p := by
  decide +kernel

private theorem holes_at_most_two {V : Type} [DecidableEq V] {s : Finset V}
    (h : s.card ≤ 2) (v₀ : V) : ∃ a b : V, ∀ v ∈ s, v = a ∨ v = b := by
  by_cases he : s = ∅
  · subst s
    exact ⟨v₀, v₀, by simp⟩
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hecard : (s.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
  have : Nonempty V := ⟨v₀⟩
  obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.mp hecard
  refine ⟨a, b, fun v hv => ?_⟩
  by_cases hv' : v = a
  · exact Or.inl hv'
  · exact Or.inr (Finset.mem_singleton.mp (hb (Finset.mem_erase.mpr ⟨hv', hv⟩)))

/-- The upper bound from the frozen table at side four. -/
theorem side_four_upper (s : Finset (EscapeCell 4)) (hs : escapeLegal s) : s.card ≤ 13 := by
  classical
  by_contra! hh
  let holes : Finset (EscapeCell 4) := Finset.univ \ s
  have hc : holes.card ≤ 2 := by
    rw [show holes = Finset.univ \ s from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp at hh ⊢
    omega
  obtain ⟨a, b, hab⟩ := holes_at_most_two hc (0, 0)
  obtain ⟨p, hpa, hpb, hno⟩ := infeasible_hole_pairs a b
  have hholes (v : EscapeCell 4) (hv : v ∉ s) := hab v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
  have hp : p ∈ s := by
    by_contra hn
    exact (hholes p hn).elim hpa hpb
  obtain ⟨q, hq, hpath⟩ := hs p hp
  exact hno (escape_of_two_holes hholes hq hpath)

/-- The upper bound from the frozen table at side three. -/
theorem side_three_upper (s : Finset (EscapeCell 3)) (hs : escapeLegal s) : s.card ≤ 8 := by
  classical
  by_contra! hh
  have hc : s.card = (Finset.univ : Finset (EscapeCell 3)).card := by
    have hle := Finset.card_le_card (Finset.subset_univ s)
    simp at hle ⊢
    omega
  have he : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hc.ge
  subst s
  obtain ⟨q, he, hpath⟩ := hs (1, 1) (Finset.mem_univ _)
  have hholes (v : EscapeCell 3) (hv : v ∉ (Finset.univ : Finset (EscapeCell 3))) :
      v = (0, 0) ∨ v = (0, 0) := (hv (Finset.mem_univ _)).elim
  have hbad : ¬ candidate ((0, 0) : EscapeCell 3) (0, 0) (1, 1) := by decide
  exact hbad (escape_of_two_holes hholes he hpath)

#print axioms side_three_upper
#print axioms side_four_upper


theorem invalid_sample :
    ∃ s : Finset (EscapeCell 3), escapeExcept [] s ∧ ¬ escapeLegal s := by
  refine ⟨sampleBoard 3 [], sampleBoard_except 3 [], fun h => ?_⟩
  have := side_three_upper _ h
  have hc : (sampleBoard 3 []).card = 9 := by decide
  omega

/-- The first four exact maxima. -/
theorem initial_exact_maxima :
    escapeMaximum 1 1 ∧ escapeMaximum 2 4 ∧ escapeMaximum 3 8 ∧ escapeMaximum 4 13 := by
  refine ⟨⟨source_lower_at 0, fun s _ => ?_⟩,
    ⟨source_lower_at 1, fun s _ => ?_⟩,
    ⟨source_lower_at 2, side_three_upper⟩,
    ⟨source_lower_at 3, side_four_upper⟩⟩
  · simpa using Finset.card_le_card (Finset.subset_univ s)
  · simpa using Finset.card_le_card (Finset.subset_univ s)

#print axioms invalid_sample
#print axioms initial_exact_maxima

end RookEscapeEvidence
