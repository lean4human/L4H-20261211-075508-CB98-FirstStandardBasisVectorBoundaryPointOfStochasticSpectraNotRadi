import Target

open scoped BigOperators Matrix

private theorem StochasticSpectra.trace_im_zero {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ}
    (hz : z ∈ SL1 n) : (∑ k, z k).im = 0 := by
  obtain ⟨_, A, _, hA⟩ := hz
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htrace : (A.map (algebraMap ℝ ℂ)).trace = ∑ k, z k := by
    rw [Matrix.trace_eq_neg_charpoly_coeff, hA]
    have hcoeff := Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ z (by simpa using hn)
    rw [Finset.card_univ] at hcoeff
    rw [hcoeff, neg_neg]
  rw [← htrace]
  simp [Matrix.trace, Matrix.diag, Complex.im_sum]

private theorem StochasticSpectra.frontier_of_path {Y : Type*} [TopologicalSpace Y]
    {s : Set Y} {f : ℝ → Y} (hf : Continuous f) (h₀ : f 0 ∈ s)
    (h : ∀ t, f t ∈ s → t = 0) : f 0 ∈ frontier s := by
  apply (mem_frontier_iff_notMem_interior h₀).2
  intro hi
  have hpre : f ⁻¹' s ⊆ ({0} : Set ℝ) := fun t ht => h t ht
  have hz : (0 : ℝ) ∈ interior ({0} : Set ℝ) :=
    interior_mono hpre (preimage_interior_subset_interior_preimage hf hi)
  simp [interior_singleton] at hz

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  let x : Fin n → ℂ := fun k => if k.val = 0 then 1 else 0
  change x ∈ frontier (SL1 n) ∧
    (∃ hx : x ∈ HnC n,
      (⟨x, hx⟩ : HnC n) ∈ frontier ((Subtype.val : HnC n → Fin n → ℂ) ⁻¹' SL1 n)) ∧
    ¬ IsRadExtremal x
  let zeroIndex : Fin n := ⟨0, by omega⟩
  let A : Matrix (Fin n) (Fin n) ℝ := fun _ j => if j = zeroIndex then 1 else 0
  have hx : x ∈ HnC n := by
    intro k hk
    simp [x, hk]
  have hmem : x ∈ SL1 n := by
    refine ⟨hx, A, ⟨?_, ?_⟩, ?_⟩
    · intro i j
      by_cases h : j = zeroIndex <;> simp [A, h]
    · intro i
      simp [A]
    · rw [← Matrix.charpoly_transpose,
        Matrix.charpoly_of_isUpperTriangular _]
      · have hdiag (i : Fin n) : ((A.map (algebraMap ℝ ℂ))ᵀ) i i = x i := by
          change (algebraMap ℝ ℂ) (A i i) = x i
          simp [A, x, zeroIndex, Fin.ext_iff, apply_ite]
        simp only [hdiag]
      · intro i j hij
        have hi : i ≠ zeroIndex := by
          intro heq
          have hval : j.val < i.val := hij
          simp [heq, zeroIndex] at hval
        change (algebraMap ℝ ℂ) (A j i) = 0
        simp [A, hi]
  let j : Fin n := ⟨1, by omega⟩
  let path : ℝ → Fin n → ℂ := fun t k => x k + if k = j then (t : ℂ) * Complex.I else 0
  have hpath : Continuous path := by
    apply continuous_pi
    intro k
    by_cases hk : k = j <;> simp only [path, hk, ite_true, ite_false] <;> fun_prop
  have hpath₀ : path 0 = x := by
    funext k
    simp [path]
  have hpath_mem (t : ℝ) : path t ∈ HnC n := by
    intro k hk
    have hkj : k ≠ j := by
      intro h
      simp [h, j] at hk
    simp [path, x, hk, hkj]
  have hexclude (t : ℝ) (h : path t ∈ SL1 n) : t = 0 := by
    have him := StochasticSpectra.trace_im_zero (by omega : 0 < n) h
    have hxreal (k : Fin n) : (x k).im = 0 := by
      by_cases hk : k.val = 0 <;> simp [x, hk]
    simpa [path, Finset.sum_add_distrib, Complex.add_im, Complex.im_sum, hxreal] using him
  refine ⟨?_, ⟨hx, ?_⟩, ?_⟩
  · rw [← hpath₀]
    exact StochasticSpectra.frontier_of_path hpath (hpath₀.symm ▸ hmem) hexclude
  · let relativePath : ℝ → HnC n := fun t => ⟨path t, hpath_mem t⟩
    have hrelative₀ : relativePath 0 = ⟨x, hx⟩ := Subtype.ext hpath₀
    have hrelative_mem : relativePath 0 ∈ (Subtype.val : HnC n → Fin n → ℂ) ⁻¹' SL1 n := by
      change path 0 ∈ SL1 n
      rwa [hpath₀]
    rw [← hrelative₀]
    exact StochasticSpectra.frontier_of_path (hpath.subtype_mk hpath_mem)
      hrelative_mem hexclude
  · intro hext
    have hfixed : radialScale 2 x = x := by
      funext k
      by_cases hk : k.val = 0 <;> simp [radialScale, x, hk]
    exact hext 2 (by norm_num) (hfixed.symm ▸ hmem)
