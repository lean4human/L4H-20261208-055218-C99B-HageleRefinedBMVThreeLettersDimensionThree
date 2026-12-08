import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/- Word enumeration and evaluation adapted from trureturing (Apache-2.0),
   D5/S3/Quantum/Analysis/RefinedBMVWords.lean at
   6a75e45ffa17e072af804ba14016546336421869. -/

abbrev HageleThreeLetter.Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- Enumerate the ordered words with the given first and second letter counts. -/
def HageleThreeLetter.words : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, b + 1 => (words 0 b).map (false :: ·)
  | a + 1, 0 => (words a 0).map (true :: ·)
  | a + 1, b + 1 =>
    (words a (b + 1)).map (true :: ·) ++ (words (a + 1) b).map (false :: ·)

/-- Evaluate a word by multiplying in order, with true denoting the first matrix. -/
def HageleThreeLetter.evalWord (A B : HageleThreeLetter.Mat) :
    List Bool → HageleThreeLetter.Mat
  | [] => 1
  | true :: w => A * evalWord A B w
  | false :: w => B * evalWord A B w

/-- The ordinary trace averaged over the words of the two specified counts. -/
noncomputable def HageleThreeLetter.meanTrace (n m : ℕ) (A B : HageleThreeLetter.Mat) : ℂ :=
  let wordsOfCounts := words n m
  (wordsOfCounts.map (fun w ↦ Matrix.trace (evalWord A B w))).sum / wordsOfCounts.length

/-- Hägele's exponential lower bound in dimension three with counts (n,3), for all n ≥ 5. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (H K : HageleThreeLetter.Mat), 5 ≤ n → H.IsHermitian → K.IsHermitian →
    (Matrix.trace (NormedSpace.exp ((n : ℝ) • H + (3 : ℝ) • K))).re ≤
      (HageleThreeLetter.meanTrace n 3 (NormedSpace.exp H) (NormedSpace.exp K)).re
