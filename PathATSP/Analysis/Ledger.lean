import PathATSP.Analysis.Budget

section

namespace PathATSP.CutLedger

/-- Discrete harmonic version of the §8.2 width cap, with binary logarithms.
The initial product of weight and width is x. -/
def capacity (x H p : Nat) := 2 ^ (5*(2+x.log2)*H^p)

theorem initial_le_capacity (x H p : Nat) (hH : 0<H) : x ≤ capacity x H p := by
  by_cases hx : x=0
  · simp [hx]
  have h := (Nat.log2_lt hx).mp (Nat.lt_succ_self x.log2)
  have scale := Nat.le_mul_of_pos_right (5*(2+x.log2)) (Nat.pow_pos (n:=p) hH)
  exact Nat.le_trans (Nat.le_of_lt h) (Nat.pow_le_pow_right (by decide) (by omega))

end PathATSP.CutLedger

end

namespace PathATSP.CutLedger

/-- Integer form of the payment (24), width update (23), and allowance update (19).
The two costs are the newly separated occurrences in each family. -/
def pays (A C delta B D : Nat) : List Budget.CutRound → Prop
  | [] => True
  | r :: rest =>
    3*(D*A)*r.h ≤ 4*(C*B)*(1+(A*B).log2)*(A*r.optCut+r.refCut) ∧
    pays A C delta (B+4*r.h) (D+delta*r.optCut) rest

end PathATSP.CutLedger
