import Target

open Finset

private def ComaximalThirty.maximal (types family : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ family, ∀ B ∈ family, (A ∩ B).Nonempty) ∧
    ∀ A ∈ types, (∀ B ∈ family, (A ∩ B).Nonempty) → A ∈ family

private instance (types family : Finset (Finset ℕ)) :
    Decidable (ComaximalThirty.maximal types family) := by
  unfold ComaximalThirty.maximal
  infer_instance

private def ComaximalThirty.coeff (primes : Finset ℕ) (j : ℕ) : ℕ :=
  let types := (primes.powerset.erase ∅).erase primes
  let weight (A : Finset ℕ) : ℕ :=
    (30 / primes.prod id) * (primes \ A).prod (fun p => p - 1)
  (types.powerset.filter fun family =>
    ComaximalThirty.maximal types family ∧ family.sum weight = j).card

private theorem ComaximalThirty.primes : (30 : ℕ).primeFactors = {2, 3, 5} := by
  decide +kernel

private theorem ComaximalThirty.coefficients :
    ComaximalThirty.coeff {2, 3, 5} 5 = 1 ∧
    ComaximalThirty.coeff {2, 3, 5} 6 = 0 ∧
    ComaximalThirty.coeff {2, 3, 5} 7 = 1 := by
  decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have h5 := h 30 (by decide) 5
  change ComaximalThirty.coeff (30 : ℕ).primeFactors 5 *
    ComaximalThirty.coeff (30 : ℕ).primeFactors 7 ≤
    ComaximalThirty.coeff (30 : ℕ).primeFactors 6 ^ 2 at h5
  obtain ⟨h₁, h₂, h₃⟩ := ComaximalThirty.coefficients
  rw [ComaximalThirty.primes, h₁, h₂, h₃] at h5
  norm_num at h5
