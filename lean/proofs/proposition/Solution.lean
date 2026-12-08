-- trureturing-ref: 6a75e45ffa17e072af804ba14016546336421869
import Target
import D5.S3.Quantum.Analysis.RefinedBMV.ThreeSpectrum.GroupedBinding
import D5.S3.Quantum.Analysis.RefinedBMV.ThreeSpectrum.GroupedRows0
import D5.S3.Quantum.Analysis.RefinedBMV.ThreeSpectrum.GroupedRows1
import D5.S3.Quantum.Analysis.RefinedBMV.ThreeSpectrum.GroupedRows2
import D5.S3.Quantum.Analysis.RefinedBMV.ThreeSpectrum.GroupedRows3
import D5.S3.Quantum.Analysis.RefinedBMVThreeSpectrumReduction

open RefinedBMV.DividedDifference
open SparseExpansion SparseExpansion.GroupedMasks

private theorem term_degree_and_rates (c : Certificate) (hc : c.checkRates = true)
    (hdegree : c.columns.all (fun col => col.2.all fun g =>
      g.coefficients.all fun a => decide (a.1 ≤ 8)) = true)
    (t : Term) (ht : t ∈ c.terms) :
    t.exponents.p ≤ 8 ∧ t.rateX ∈ c.rootsX ∧ t.rateY ∈ c.rootsY := by
  obtain ⟨col, hcol, hterm⟩ := List.mem_flatMap.mp ht
  obtain ⟨g, hg, hterm⟩ := List.mem_flatMap.mp hterm
  obtain ⟨⟨d, a⟩, ha, rfl⟩ := List.mem_map.mp hterm
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc col hcol) g hg
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hd := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hdegree col hcol) g hg) (d, a) ha
  refine ⟨of_decide_eq_true hd, List.mem_of_getElem? h.1, ?_⟩
  change g.rateY ∈ c.columns.map Prod.fst
  rw [h.2]
  exact List.mem_map_of_mem hcol

private theorem quartic_degree :
    GroupedMasks.quartic.columns.all (fun col => col.2.all fun g =>
      g.coefficients.all fun a => decide (a.1 ≤ 8)) = true := by
  have h0 : columns0.all (fun col => col.2.all fun g =>
      g.coefficients.all fun a => decide (a.1 ≤ 8)) = true := by decide +kernel
  have h1 : columns1.all (fun col => col.2.all fun g =>
      g.coefficients.all fun a => decide (a.1 ≤ 8)) = true := by decide +kernel
  have h2 : columns2.all (fun col => col.2.all fun g =>
      g.coefficients.all fun a => decide (a.1 ≤ 8)) = true := by decide +kernel
  have h3 : columns3.all (fun col => col.2.all fun g =>
      g.coefficients.all fun a => decide (a.1 ≤ 8)) = true := by decide +kernel
  simp only [GroupedMasks.quartic, List.all_append, h0, h1, h2, h3, Bool.true_and]

private def columnWeight (col : Column) : ℤ :=
  (col.2.map fun g => (g.coefficients.map fun a => |a.2| * 2 ^ a.1).sum).sum

private theorem sum_flatMap (xs : List α) (f : α → List β) (w : β → ℤ) :
    ((xs.flatMap f).map w).sum = (xs.map fun x => ((f x).map w).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih]

private theorem weight_terms (c : Certificate) :
    (c.terms.map (fun t => |t.coefficient| * 2 ^ t.exponents.p)).sum =
      (c.columns.map columnWeight).sum := by
  unfold Certificate.terms
  rw [sum_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro col _
  rw [sum_flatMap]
  unfold columnWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  simp only [Group.terms, List.map_map, Function.comp_def]

private theorem quartic_weight :
    (GroupedMasks.quartic.terms.map (fun t => |t.coefficient| * 2 ^ t.exponents.p)).sum ≤ 181066048 := by
  have h0 : (columns0.map columnWeight).sum = 32484384 := by decide +kernel
  have h1 : (columns1.map columnWeight).sum = 77623552 := by decide +kernel
  have h2 : (columns2.map columnWeight).sum = 63478496 := by decide +kernel
  have h3 : (columns3.map columnWeight).sum = 7479616 := by decide +kernel
  rw [weight_terms]
  change ((columns0 ++ columns1 ++ columns2 ++ columns3).map columnWeight).sum ≤ _
  simp only [List.map_append, List.sum_append, h0, h1, h2, h3]
  decide

private theorem quartic_static :
    staticCheck GroupedMasks.quartic.terms GroupedMasks.quartic.rootsX GroupedMasks.quartic.rootsY = true := by
  simp only [staticCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨by decide +kernel, term_degree_and_rates GroupedMasks.quartic rates_checked quartic_degree⟩,
    by decide +kernel⟩, by decide +kernel⟩, quartic_weight⟩

private theorem quartic_masks : GroupedMasks.quartic.checkMasks = true := by
  have hx : GroupedMasks.quartic.rootsX.length = 65 := by decide +kernel
  have hparts : List.range 65 =
      List.range' 0 16 ++ List.range' 16 16 ++ List.range' 32 16 ++ List.range' 48 17 := by
    decide +kernel
  unfold Certificate.checkMasks
  rw [rates_checked, hx, hparts]
  simp only [List.all_append, rows_0, rows_1, rows_2, rows_3, Bool.true_and]

private theorem quartic_on_log_gaps (p s t : ℝ) (hp : 1 ≤ p) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ clearedQuartic p (Real.exp (3 * s)) (Real.exp (3 * (s + t)))
      (Real.exp (p * s)) (Real.exp (p * (s + t))) :=
  nonneg_of_static_check GroupedMasks.quartic.terms GroupedMasks.quartic.rootsX GroupedMasks.quartic.rootsY
    quartic_matches_grouped quartic_static
    (GroupedMasks.quartic.masks_of_check quartic_masks) p s t hp hs ht

private theorem words_eq (n m : ℕ) : HageleThreeLetter.words n m = RefinedBMV.balancedWords n m := by
  induction n, m using HageleThreeLetter.words.induct with
  | case1 => simp only [HageleThreeLetter.words, RefinedBMV.balancedWords]
  | case2 m ih => simp only [HageleThreeLetter.words, RefinedBMV.balancedWords, ih]
  | case3 n ih => simp only [HageleThreeLetter.words, RefinedBMV.balancedWords, ih]
  | case4 n m ih₁ ih₂ => simp only [HageleThreeLetter.words, RefinedBMV.balancedWords, ih₁, ih₂]

private theorem evalWord_eq (A B : HageleThreeLetter.Mat) (w : List Bool) :
    HageleThreeLetter.evalWord A B w = RefinedBMV.evalWord A B w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [HageleThreeLetter.evalWord, RefinedBMV.evalWord, ih]

private theorem meanTrace_eq (n : ℕ) (A B : HageleThreeLetter.Mat) :
    HageleThreeLetter.meanTrace n 3 A B = RefinedBMV.DimThree.wordMean n A B := by
  simp only [HageleThreeLetter.meanTrace, RefinedBMV.DimThree.wordMean, words_eq, evalWord_eq]

open scoped ComplexOrder in
theorem wishpool_solution : wishpool_target_prop := by
  intro n H K hn hH hK
  have hnPos : 0 < n := (by decide : 0 < 5).trans_le hn
  have hnReal : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have hSpectrum : (Finset.univ.image hH.eigenvalues).card ≤ 3 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  rw [meanTrace_eq]
  exact (Complex.le_def.mp
    (exponential_bound_of_log_gaps n H K hH hK hSpectrum
      (fun s t hs ht => quartic_on_log_gaps n s t hnReal hs ht))).1
