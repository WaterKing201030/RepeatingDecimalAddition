import Ct4mathlib.Infdec.CycAdd
import Ct4mathlib.Infdec.CycAddProps
import Ct4mathlib.Infdec.CycEqv

open Function

set_option linter.style.commandStart false
set_option linter.style.longLine false
set_option linter.style.show false

namespace CycDec

variable {n:ℕ}
variable {h:n ≥ 2}

def nil_repeated_zero:CycDec n h:=⟨[], [⟨0, StrNat.n_pos h⟩], 0, by{simp}⟩
def nil_repeated_one:CycDec n h:=⟨[], [⟨1, StrNat.n_gt1 h⟩], 0, by{simp}⟩
def nil_repeated_last:CycDec n h:=⟨[], [⟨n - 1, Nat.pred_lt_of_lt (StrNat.n_pos h)⟩], 0, by{simp}⟩
def one_repeated_zero:CycDec n h:=⟨[⟨1, StrNat.n_gt1 h⟩], [⟨0, StrNat.n_pos h⟩], 0, by{simp}⟩
def one_repeated_one:CycDec n h:=⟨[⟨1, StrNat.n_gt1 h⟩], [⟨1, StrNat.n_gt1 h⟩], 0, by{simp}⟩

theorem ofNat'_zero:ofNat' (h:=h) 0 = nil_repeated_zero:=by{
  unfold nil_repeated_zero
  unfold ofNat'
  simp
}
theorem ofNat'_one:ofNat' (h:=h) 1 = one_repeated_zero:=by{
  unfold ofNat'
  unfold one_repeated_zero
  simp
  unfold StrNat.ofNat'
  simp[StrNat.n_gt1 h]
}

theorem nil_repeated_last_add_nil_repeated_one:add (nil_repeated_last (h:=h)) nil_repeated_one = one_repeated_one:=by{
  unfold nil_repeated_last
  unfold nil_repeated_one
  unfold one_repeated_one
  unfold add
  simp[rotateLeftTo]
  repeat rw[List.flatten_singleton]
  simp[Digit.half_add_out, Digit.half_add_out', Nat.mod_eq_of_lt (StrNat.n_gt1 h), StrNat.ofDigit2, Nat.sub_add_cancel (StrNat.n_pos h)]
}
theorem one_repeated_zero_add_nil_repeated_one:add (one_repeated_zero (h:=h)) nil_repeated_one = one_repeated_one:=by{
  unfold one_repeated_one
  unfold one_repeated_zero
  unfold nil_repeated_one
  unfold add
  simp[rotateLeftTo]
  repeat rw[List.flatten_singleton]
  simp[Digit.half_add_out, Digit.half_add_out', StrNat.n_gt1 h, Digit.half_add_carry, Digit.half_add_carry', (Nat.div_eq_zero_iff.mpr (Or.inr (StrNat.n_gt1 h))), StrNat.ofDigit2, Nat.mod_eq_of_lt (StrNat.n_gt1 h)]
}

theorem nil_repeated_last_not_cycEq_one_repeated_zero:¬(nil_repeated_last (h:=h)).cycEq one_repeated_zero:=by{
  rw[←decimalEq_iff_cycEq]
  unfold nil_repeated_last one_repeated_zero
  simp[decimalEq, funext_iff]
  use 0
  simp[toDecimal]
  simp[StrNat.toDecimal]
  rw[←Fin.val_eq_val]
  simp
}
theorem nil_repeated_last_real_one_repeated_zero:(nil_repeated_last (h:=h)).realEq one_repeated_zero:=by{
  rw[realEq_iff_toRatEq]
  unfold nil_repeated_last one_repeated_zero
  simp[toRat]
  rw[←Rat.natCast_sub (StrNat.n_pos h)]
  simp
  rw[div_self]
  apply sub_ne_zero_of_ne
  simp
  apply Nat.ne_of_gt (StrNat.n_gt1 h)
}

end CycDec
