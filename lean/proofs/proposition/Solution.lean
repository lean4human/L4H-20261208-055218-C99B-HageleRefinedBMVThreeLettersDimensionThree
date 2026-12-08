-- trureturing-ref: 6a75e45ffa17e072af804ba14016546336421869
import Target
import D5.S3.Quantum.Analysis.RefinedBMVThreeSpectrumCertificate

open HageleThreeLetter

private theorem words_eq (n m : ℕ) : words n m = RefinedBMV.balancedWords n m := by
  induction n, m using words.induct with
  | case1 => simp only [words, RefinedBMV.balancedWords]
  | case2 m ih => simp only [words, RefinedBMV.balancedWords, ih]
  | case3 n ih => simp only [words, RefinedBMV.balancedWords, ih]
  | case4 n m ih₁ ih₂ => simp only [words, RefinedBMV.balancedWords, ih₁, ih₂]

private theorem evalWord_eq (A B : Mat) (w : List Bool) :
    evalWord A B w = RefinedBMV.evalWord A B w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [evalWord, RefinedBMV.evalWord, ih]

private theorem meanTrace_eq (n : ℕ) (A B : Mat) :
    meanTrace n 3 A B = RefinedBMV.DimThree.wordMean n A B := by
  simp only [meanTrace, RefinedBMV.DimThree.wordMean, words_eq, evalWord_eq]

open scoped ComplexOrder in
theorem wishpool_solution : wishpool_target_prop := by
  intro n H K hn hH hK
  have hnPos : 0 < n := (by decide : 0 < 5).trans_le hn
  have hSpectrum : (Finset.univ.image hH.eigenvalues).card ≤ 3 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  rw [meanTrace_eq]
  exact (Complex.le_def.mp
    (RefinedBMV.DividedDifference.three_spectrum_exponential n hnPos H K hH hK hSpectrum)).1
