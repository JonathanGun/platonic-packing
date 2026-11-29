-- Review of #150 (29 Nov 2026), written for the review: a far segment `runR … toks s i j` only reads the tokens i … j - 1,
-- so it equals the same run over the one or two chunks of the token list that hold them. With this lemma the kernel
-- evaluates the segment inside those chunks instead of walking the whole list up to step i (whose memory grows with i).
import PackLean.D16.KernelSegR

namespace PackLean.Review150
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR

theorem runR_in2 {P : Prob} {sb : Int × Nat} {toks A B C : List Tok} {s : WState} {o i j LA LB : Nat}
    (h : toks.drop o = A ++ (B ++ C)) (hA : A.length = LA) (hB : B.length = LB)
    (hoi : o ≤ i) (hio : i - o ≤ LA) (hj : j - o ≤ LA + LB) :
    runR P sb toks s i j = (((A ++ B).drop (i - o)).take (j - i)).foldl (wstepR P sb) s := by
  unfold runR
  have e1 : toks.drop i = (toks.drop o).drop (i - o) := by rw [List.drop_drop]; congr 1; omega
  rw [e1, h, ← List.append_assoc, List.drop_append_of_le_length (by simp only [List.length_append, hA, hB]; omega),
    List.take_append_of_le_length (by simp only [List.length_drop, List.length_append, hA, hB]; omega)]

end PackLean.Review150
