import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open scoped BigOperators
namespace Wowii393b

variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section
open Finset

def twoDominates (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ 2 ≤ (D.filter fun w => G.Adj v w).card

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def supportNeighbors (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => G.Adj v w

def zero (S : Finset V) : Finset V :=
  univ.filter fun v => (supportNeighbors G S v).card = 0

def one (S : Finset V) : Finset V :=
  univ.filter fun v => (supportNeighbors G S v).card = 1

def large (S : Finset V) : Finset V :=
  S.filter fun v => 2 ≤ (supportNeighbors G S v).card

theorem witness (S : Finset V) :
    ∃ D : Finset V, twoDominates G D ∧
      D.card ≤ (zero G S).card + (G.induce (S : Set V)).edgeFinset.card + (one G S).card := by
  classical
  let D := (zero G S ∪ large G S) ∪ one G S
  have hS : S ⊆ D := by
    intro v hv
    have hvCases : (supportNeighbors G S v).card = 0 ∨
        (supportNeighbors G S v).card = 1 ∨ 2 ≤ (supportNeighbors G S v).card := by omega
    rcases hvCases with h | h | h
    · simp [D, zero, card_eq_zero.mp h]
    · simp [D, one, h]
    · simp [D, large, hv, h]
  have hD : twoDominates G D := by
    intro v
    by_cases hv : v ∈ D
    · exact Or.inl hv
    right
    have hz : (supportNeighbors G S v).card ≠ 0 := by
      intro h
      exact hv (by simp [D, zero, card_eq_zero.mp h])
    have ho : (supportNeighbors G S v).card ≠ 1 := by
      intro h
      exact hv (by simp [D, one, h])
    have hsub : supportNeighbors G S v ⊆ D.filter (fun w => G.Adj v w) := by
      intro w hw
      obtain ⟨hs, ha⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hS hs, ha⟩
    have hcard := card_le_card hsub
    omega
  have hl : (large G S).card ≤ (G.induce (S : Set V)).edgeFinset.card := by
    let H := G.induce (S : Set V)
    let Q : Finset (S : Set V) := univ.filter (fun v => 2 ≤ H.degree v)
    have deg_eq (v : (S : Set V)) :
        H.degree v = (supportNeighbors G S v.val).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (w : (S : Set V)) _ => w.val) ?_ ?_ ?_
      · intro w hw
        have ha : G.Adj v.val w.val := (H.mem_neighborFinset v w).mp hw
        exact mem_filter.mpr ⟨w.property, ha⟩
      · intro a _ b _ h
        exact Subtype.ext h
      · intro w hw
        obtain ⟨hS, ha⟩ := mem_filter.mp hw
        exact ⟨⟨w,hS⟩, (H.mem_neighborFinset v ⟨w,hS⟩).mpr ha, rfl⟩
    have hc : Q.card = (large G S).card := by
      refine Finset.card_bij (fun (w : (S : Set V)) _ => w.val) ?_ ?_ ?_
      · intro w hw
        have hdeg := (mem_filter.mp hw).2
        rw [deg_eq] at hdeg
        exact mem_filter.mpr ⟨w.property, hdeg⟩
      · intro a _ b _ h
        exact Subtype.ext h
      · intro w hw
        obtain ⟨hs, hd⟩ := mem_filter.mp hw
        let w' : (S : Set V) := ⟨w,hs⟩
        exact ⟨w', mem_filter.mpr ⟨mem_univ _, by rw [deg_eq]; exact hd⟩, rfl⟩
    have hsum : 2 * Q.card ≤ ∑ v ∈ Q, H.degree v := by
      calc
        2 * Q.card = ∑ _v ∈ Q, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ Q, H.degree v := Finset.sum_le_sum (fun v hv => (mem_filter.mp hv).2)
    have hb : (∑ v ∈ Q, H.degree v) ≤ ∑ v, H.degree v :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ Q) (fun _ _ _ => Nat.zero_le _)
    have he := H.sum_degrees_eq_twice_card_edges
    change (large G S).card ≤ H.edgeFinset.card
    omega
  refine ⟨D, hD, ?_⟩
  have h1 := card_union_le (zero G S) (large G S)
  have h2 := card_union_le (zero G S ∪ large G S) (one G S)
  dsimp [D]
  omega

def leaves : Finset V := univ.filter fun v => G.degree v = 1
def supports : Finset V := univ.filter fun v => ∃ w ∈ leaves G, G.Adj v w

/-- WOWII #393b, in witness form. In fact connectivity and the order bound are unnecessary. -/
theorem conjecture393b :
    ∃ D : Finset V, twoDominates G D ∧
      D.card ≤ (zero G (supports G)).card +
      (G.induce (supports G : Set V)).edgeFinset.card + (one G (supports G)).card :=
  witness G (supports G)

#print axioms conjecture393b
end
end Wowii393b
