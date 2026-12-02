import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

/-! An unbounded supply of prime values in the three residue classes gives infinitely many roots. -/

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro bound
  obtain ⟨q, hq, hp⟩ := h (bound + 1)
  rcases hp with hp | hp | hp
  · refine ⟨10 * q, Nat.prime_iff.mp ?_, by omega⟩
    convert hp using 1
    ring
  · refine ⟨10 * q + 4, Nat.prime_iff.mp ?_, by omega⟩
    convert hp using 1
    ring
  · refine ⟨10 * q + 6, Nat.prime_iff.mp ?_, by omega⟩
    convert hp using 1
    ring
