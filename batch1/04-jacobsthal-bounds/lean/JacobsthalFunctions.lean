import JacobsthalFormal.UniformTailBound
import Mathlib.Data.Nat.Squarefree

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

theorem primorial_pos (x : ℕ) : 0 < primorial x :=
  Finset.prod_pos (fun p hp => (mem_prefixPrimes.mp hp).1.pos)

theorem primorial_primeFactors (x : ℕ) : (primorial x).primeFactors = prefixPrimes x :=
  Nat.primeFactors_prod (fun p hp => (mem_prefixPrimes.mp hp).1)

theorem primorial_omega (x : ℕ) : (primorial x).primeFactors.card = x := by
  rw [primorial_primeFactors, prefixPrimes_card]

/-- The usual primorial Jacobsthal function h(x). -/
noncomputable def smallH (x : ℕ) : ℕ := jacobsthal (primorial x)

def jacobsthalValues (x : ℕ) : Set ℕ :=
  {v | ∃ m : ℕ, 0 < m ∧ m.primeFactors.card = x ∧ jacobsthal m = v}

/-- The supremum formulation of H(x). Every certified uniform bound below also
    proves boundedness and attainment, so it really is a maximum on that range. -/
noncomputable def largeH (x : ℕ) : ℕ := sSup (jacobsthalValues x)

theorem jacobsthalValues_nonempty (x : ℕ) : (jacobsthalValues x).Nonempty :=
  ⟨smallH x, primorial x, primorial_pos x, primorial_omega x, rfl⟩

theorem UniformBound.smallH_le {x G : ℕ} (h : UniformBound x G) : smallH x ≤ G :=
  h.jacobsthal_le (primorial_pos x) (primorial_omega x).le

theorem UniformBound.values_bounded {x G : ℕ} (h : UniformBound x G) :
    BddAbove (jacobsthalValues x) := by
  refine ⟨G, ?_⟩
  rintro v ⟨m, hm, hc, rfl⟩
  exact h.exact_omega hm hc

theorem UniformBound.largeH_le {x G : ℕ} (h : UniformBound x G) : largeH x ≤ G := by
  apply csSup_le (jacobsthalValues_nonempty x)
  rintro v ⟨m, hm, hc, rfl⟩
  exact h.exact_omega hm hc

theorem UniformBound.largeH_attained {x G : ℕ} (h : UniformBound x G) :
    ∃ m : ℕ, 0 < m ∧ m.primeFactors.card = x ∧ jacobsthal m = largeH x :=
  Nat.sSup_mem (jacobsthalValues_nonempty x) h.values_bounded

theorem UniformBound.le_largeH {x G m : ℕ} (h : UniformBound x G)
    (hm : 0 < m) (hc : m.primeFactors.card = x) : jacobsthal m ≤ largeH x :=
  le_csSup h.values_bounded ⟨m, hm, hc, rfl⟩

theorem largeH_of_tail {x n l : ℕ} (u : ℕ → ℕ)
    (hl : Lower (oddPrimorial x) n l)
    (hu : ∀ j < x, Upper (oddPrimorial x) ((n + primeAt (x + j) - 1) / primeAt (x + j)) (u j))
    (hb : (∑ j ∈ Finset.range x, u j) + 1 ≤ l) : largeH x ≤ 2 * n :=
  (uniformBound_of_tail u hl hu hb).largeH_le

theorem smallH_of_odd_lower {x n : ℕ} (hx : 0 < x)
    (h : Lower (oddPrimorial x) n 1) : smallH x ≤ 2 * n := by
  apply (jacobsthal_le_iff (primorial_pos x)).mpr
  rw [primorial_parity hx]
  exact jacobsthal_of_odd_lower (oddPrimorial_odd x) h

end JacobsthalFormal
