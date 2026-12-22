import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

def wishpool_target_prop : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (a b : E → V), (∀ e, a e ≠ b e) →
    let degree := fun (D : Finset E) (v : V) =>
      ∑ e ∈ D, ((if a e = v then 1 else 0 : ℕ) + (if b e = v then 1 else 0))
    let connected := fun (A : Set V) (D : Finset E) =>
      ∀ U : Set V, (∀ e ∈ D, a e ∈ A → b e ∈ A → (a e ∈ U ↔ b e ∈ U)) →
        ∀ v ∈ A, ∀ w ∈ A, (v ∈ U ↔ w ∈ U)
    let regular := fun D : Finset E => ∀ v, degree D v = 0 ∨ degree D v = 2
    let cycle := fun D : Finset E =>
      D.Nonempty ∧ regular D ∧ connected {v | degree D v ≠ 0} D
    2 < Fintype.card V → connected Set.univ Finset.univ →
    (∀ x : V, connected {v | v ≠ x} Finset.univ) →
    (∀ v, degree Finset.univ v = 3) →
    ∀ S : Finset E, regular S → connected Set.univ (Finset.univ \ S) →
      ∃ cover : Finset (Finset E), (∀ C ∈ cover, cycle C) ∧
        (∀ e : E, (cover.filter fun C => e ∈ C).card = 2) ∧
        ∀ C : Finset E, C ⊆ S → cycle C → C ∈ cover
