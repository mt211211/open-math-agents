import FormalConjectures.ErdosProblems.«409»
import Mathlib

/-! A square-root upper bound for the prime hitting time of the totient iteration. -/

namespace OMA.Erdos409Bound

open Filter

-- Multiples of a prime factor cannot contribute to Euler's totient.
theorem totient_add_quotient_le (p q : ℕ) (hp : p.Prime) :
    (p * q).totient + q ≤ p * q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    by_cases hd : p ∣ q
    · obtain ⟨r, rfl⟩ := hd
      rw [Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right p r), ← Nat.mul_add]
      exact Nat.mul_le_mul_left p (ih r (by nlinarith [hp.two_le]))
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have h := Nat.mul_le_mul_left (p - 1) (Nat.totient_le q)
      have he : p - 1 + 1 = p := by have := hp.pos; omega
      nlinarith [congrArg (· * q) he]

abbrev next (n : ℕ) : ℕ := n.totient + 1

theorem sqrt_decrease (n : ℕ) (hn : 9 ≤ n) (hprime : ¬ n.Prime) :
    Real.sqrt (next n : ℝ) ≤ Real.sqrt (n : ℝ) - 1 / 3 := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ : p ∣ n := Nat.minFac_dvd n
  have hpSq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hprime
  have hpq : p ≤ q := by
    rw [hq, pow_two] at hpSq
    exact Nat.le_of_mul_le_mul_left hpSq hp.pos
  have hnSq : n ≤ q ^ 2 := by
    rw [hq, pow_two]
    exact Nat.mul_le_mul_right q hpq
  have hroot : Real.sqrt (n : ℝ) ≤ (q : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by exact_mod_cast hnSq⟩
  have hdec : n.totient + q ≤ n := by
    rw [hq]
    exact totient_add_quotient_le p q hp
  have hdecReal : (n.totient : ℝ) + q ≤ (n : ℝ) := by exact_mod_cast hdec
  have h2 : (3 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity)
  apply Real.sqrt_le_iff.mpr
  push_cast
  constructor <;> nlinarith

theorem step_bound (c : ℕ → ℕ)
    (hc : ∀ n > 0, IsLeast {i | (next^[i] n).Prime} (c n))
    (n : ℕ) (hn : 0 < n) : c n ≤ c (next n) + 1 := by
  apply (hc n hn).2
  change (next^[c (next n) + 1] n).Prime
  rw [Function.iterate_succ_apply]
  exact (hc (next n) (by positivity)).1

theorem bound (c : ℕ → ℕ)
    (hc : ∀ n > 0, IsLeast {i | (next^[i] n).Prime} (c n))
    (n : ℕ) (hn : 0 < n) : (c n : ℝ) ≤ 3 * Real.sqrt (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · have h : c n = 0 := Nat.eq_zero_of_le_zero ((hc n hn).2 (by simpa using hp))
      simp [h]
    by_cases hn9 : 9 ≤ n
    swap
    · have hc1 : c n ≤ 1 := (hc n hn).2 (by
        interval_cases n <;> decide)
      have hs : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
      exact le_trans (by exact_mod_cast hc1 : (c n : ℝ) ≤ 1) (by linarith)
    have hh := sqrt_decrease n hn9 hp
    have hlt : next n < n := by
      by_contra! hh'
      have hmono := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (next n : ℝ) by exact_mod_cast hh')
      linarith
    have hi := ih (next n) hlt (by positivity)
    have hstep : (c n : ℝ) ≤ (c (next n) : ℝ) + 1 := by exact_mod_cast step_bound c hc n hn
    linarith

end OMA.Erdos409Bound

open Filter Asymptotics

noncomputable def OMA.answer : ℕ → ℝ := fun n => Real.sqrt n

theorem OMA.solution : Erdos409.erdos_409.parts.i.isBigO.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.parts.i.isBigO := by
  intro h
  rw [h]
  intro c hc
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [OMA.answer, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (c n : ℝ) from Nat.cast_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))]
  exact OMA.Erdos409Bound.bound c hc n (by omega)
