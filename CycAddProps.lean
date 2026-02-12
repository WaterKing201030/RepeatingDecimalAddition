import Ct4mathlib.Infdec.CycAdd

open Function

set_option linter.style.commandStart false
set_option linter.style.longLine false
set_option linter.style.show false
namespace List
theorem length_flatten_replicate{α:Sort _}{x:List α}{k:ℕ}:(replicate k x).flatten.length = k * x.length:=by{simp}
end List
namespace Nat
theorem succ_mod_ne_mod{x n:ℕ}(hn:n ≠ 1):(x + 1) % n ≠ x % n:=by{
  match n with
  | 0 => simp
  | n' + 2 => {
    match hx:(x + 1) % (n' + 2) with
    | 0 => {
      rw[succ_mod_succ_eq_zero_iff] at hx
      rw[hx]
      simp
    }
    | r + 1 => {
      symm
      have hx':=mod_eq_of_succ_mod_eq_succ hx
      rw[hx']
      simp
    }
  }
}
theorem lt_mul_right{x n:ℕ}(hn:n > 0)(hx:x > 1):n < n * x:=by{
  apply (Nat.lt_of_lt_of_le · (Nat.mul_le_mul_left _ hx))
  simp[Nat.mul_two]
  exact hn
}
theorem lt_mul_left{x n:ℕ}(hn:n > 0)(hx:x > 1):n < x * n:=by{
  rw[Nat.mul_comm]
  exact lt_mul_right hn hx
}
end Nat

namespace Digit

theorem zero_digit2:(⟨0, by{simp}⟩:Fin 2) = 0:=rfl
theorem one_digit2:(⟨1, by{simp}⟩:Fin 2) = 1:=rfl

variable {n:ℕ}

theorem half_add_carry'_comm{x y:Digit n}{c:Digit 2}:half_add_carry' x y c = half_add_carry' y x c:=by{
  unfold half_add_carry'
  rw[Nat.add_comm x.val]
}

theorem half_add_carry_comm{x y:Digit n}{c:Digit 2}:half_add_carry x y c = half_add_carry y x c:=by{
  unfold half_add_carry
  apply Fin.eq_of_val_eq
  simp
  rw[half_add_carry'_comm]
}

theorem half_add_out'_comm{x y:Digit n}{c:Digit 2}:half_add_out' x y c = half_add_out' y x c:=by{
  unfold half_add_out'
  rw[Nat.add_comm x.val]
}

theorem half_add_out_comm{x y:Digit n}{c:Digit 2}:half_add_out x y c = half_add_out y x c:=by{
  unfold half_add_out
  apply Fin.eq_of_val_eq
  simp
  rw[half_add_out'_comm]
}

end Digit

namespace StrNat

variable {n:ℕ}
variable {h:n ≥ 2}

theorem add'_comm{x y:StrNat n h}{c:Digit 2}:add' x y c = add' y x c:=by{
  match x, y with
  | [], [] | [], _::_ | _::_, [] => rfl
  | a::x', b::y' => {
    simp
    rw[add'_comm]
    rw[Digit.half_add_out_comm]
    rw[Digit.half_add_carry_comm]
  }
}
theorem add_comm{x y:StrNat n h}:add x y = add y x:=by{
  unfold add
  apply add'_comm
}

theorem addCarry_carry_comm{x:StrNat n h}{c d:Digit 2}:addCarry (addCarry x c) d = addCarry (addCarry x d) c:=by{
  match x with
  | [] => {
    simp
    match c, d with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp[ofDigit2, Digit.half_add_out, Digit.half_add_out', Digit.half_add_carry, Digit.half_add_carry', Nat.mod_eq_of_lt (n_gt1 h), Nat.div_eq_zero_iff.mpr (Or.inr (n_gt1 h))]
  }
  | a::x' => {
    simp
    rw[List.cons_eq_cons]
    apply And.intro
    · {
      simp[Digit.half_add_out, Digit.half_add_out']
      simp[Nat.add_right_comm]
    }
    · {
      simp[Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out, Digit.half_add_out']
      cases lt_or_eq_of_le (Nat.le_pred_of_lt a.is_lt) with
      | inl ha => {
        have h_lemma{c:Digit 2}:a.val + c.val < n:=by{
          apply Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le ha c.is_le)
          simp[Nat.sub_add_cancel (n_pos h)]
        }
        simp[Nat.div_eq_zero_iff.mpr (Or.inr h_lemma), Nat.mod_eq_of_lt h_lemma]
        simp[Nat.add_right_comm]
      }
      | inr ha => {
        match c, d with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
        | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => {
          simp[ha]
          rw[addCarry_carry_comm]
        }
      }
    }
  }
}
theorem ofDigit2_addCarry_comm{c d:Digit 2}:(ofDigit2 (h:=h) c).addCarry d = (ofDigit2 d).addCarry c:=by{
  have h':=addCarry_carry_comm (x:=[]) (c:=c) (d:=d) (h:=h)
  simp at h'
  exact h'
}

theorem ofDigit2_add'_carry_comm{c d:Digit 2}{y:StrNat n h}:add' (ofDigit2 (h:=h) c) y d = add' (ofDigit2 d) y c:=by{
  match y with
  | [] => simp; rw[ofDigit2_addCarry_comm]
  | a::y' => {
    match c, d with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => {
      simp[ofDigit2, Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out, Digit.half_add_out']
      simp[Nat.add_comm 1]
    }
  }
}

theorem add'_nil{x:StrNat n h}{c:Digit 2}:x.add' [] c = x.addCarry c:=by{simp}
theorem addCarry_add'_carry_comm{x y:StrNat n h}{c d:Digit 2}:add' (addCarry x c) y d = add' (addCarry x d) y c:=by{
  match y with
  | [] => rw[add'_nil, add'_nil, addCarry_carry_comm]
  | s::y' => match x with
    | [] => simp; rw[ofDigit2_add'_carry_comm]
    | r::x' => {
      match c, d with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => {
        simp[Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out, Digit.half_add_out']
        simp[Nat.add_right_comm _ 1]
        simp[Nat.mod_eq_of_lt r.is_lt]
        rw[List.cons_eq_cons]
        simp
        cases lt_or_eq_of_le (Nat.le_pred_of_lt r.is_lt) with
        | inl hr => {
          have h':r.val + 1 < n:=Nat.succ_lt_of_lt_pred hr
          simp[Nat.mod_eq_of_lt h', Nat.add_right_comm _ 1, Nat.div_eq_zero_iff.mpr (Or.inr r.is_lt), Nat.div_eq_zero_iff.mpr (Or.inr h')]
        }
        | inr hr => {
          simp[hr, Nat.sub_add_cancel (n_pos h), Nat.add_right_comm _ _ 1, Nat.add_div_left _ (n_pos h), Nat.div_self (n_pos h), Nat.div_eq_zero_iff.mpr (Or.inr s.is_lt)]
          rw[addCarry_add'_carry_comm]
        }
      }
    }
}
theorem add'_addCarry_carry_comm{x y:StrNat n h}{c d:Digit 2}:addCarry (add' x y c) d = addCarry (add' x y d) c:=by{
  match x with
  | [] => simp; rw[addCarry_carry_comm]
  | r::x' => match y with
    | [] => rw[add'_nil, add'_nil, addCarry_carry_comm]
    | s::y' => {
      match c, d with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => {
        simp[Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out, Digit.half_add_out']
        match Nat.lt_trichotomy (r.val + s.val) n.pred with
        | Or.inl h' => {
          have h'':r.val + s.val < n:=Nat.lt_of_lt_pred h'
          have h''':=Nat.succ_lt_of_lt_pred h'
          simp at h'''
          simp[Nat.div_eq_zero_iff.mpr (Or.inr h''), Nat.div_eq_zero_iff.mpr (Or.inr h'''), Nat.mod_eq_of_lt h'']
        }
        | Or.inr (Or.inl h') => {
          simp[h', Nat.sub_add_cancel (n_pos h), Nat.div_self (n_pos h)]
          rw[add'_addCarry_carry_comm]
        }
        | Or.inr (Or.inr h') => {
          have h'':=Nat.le_of_pred_lt h'
          have h0:(r.val + s.val) / n = 1:=by{
            apply Nat.div_eq_one_of_le_and_lt_two
            · exact h''
            · {
              rw[←Nat.mod_eq_of_lt (Fin.is_lt r), ←Nat.mod_eq_of_lt (Fin.is_lt s)]
              apply Nat.lt_of_lt_of_le (Nat.mod_add_mod_lt_mul_two_pred (n_pos h))
              · simp
            }
          }
          have h1':(r.val + s.val) % n + 1 < n:=by{
            have h':=Nat.mod_add_mod_lt_mul_two_pred (x:=r.val) (y:=s.val) (n_pos h)
            rw[Nat.mod_add_mod_eq] at h'
            simp[Nat.mod_eq_of_lt (Fin.is_lt _)] at h'
            simp[Nat.not_lt_of_ge h'', Nat.add_comm] at h'
            rw[Nat.add_sub_assoc (n_pos h)] at h'
            have h'':=Nat.lt_of_add_lt_add_left h'
            apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right h'' 1)
            simp[Nat.sub_add_cancel (n_pos h)]
          }
          have h0':(r.val + s.val + 1) / n = 1:=by{
            rw[Nat.add_div (n_pos h)]
            rw[Nat.mod_eq_of_lt (n_gt1 h)]
            simp[Nat.not_le_of_gt h1', h0, n_gt1 h]
          }
          have h1:((r.val + s.val) % n + 1) / n = 0:=by{
            rw[Nat.div_eq_zero_iff]
            simp[h1']
          }
          simp[h0, h1, h0']
        }
      }
    }
}

theorem add'_carry_comm{x y z:StrNat n h}{c d:Digit 2}:add' (add' x y c) z d = add' (add' x y d) z c:=by{
  match x,y,z with
  | [], [], [] => simp; rw[ofDigit2_addCarry_comm]
  | [], [], _::_ => simp; rw[ofDigit2_add'_carry_comm]
  | [], _::_, [] => rw[nil_add', add'_nil, nil_add', add'_nil, addCarry_carry_comm]
  | _::_, [], [] => rw[add'_nil, add'_nil, add'_nil, add'_nil, addCarry_carry_comm]
  | _::_, [], _::_ => rw[add'_nil, add'_nil, addCarry_add'_carry_comm]
  | [], _::_, _::_ => rw[nil_add', nil_add', addCarry_add'_carry_comm]
  | _::_, _::_, [] => rw[add'_nil, add'_nil, add'_addCarry_carry_comm]
  | r::x', s::y', t::z' => {
    simp[Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out, Digit.half_add_out']
    rw[List.cons_eq_cons]
    apply And.intro
    · {
      simp[Nat.add_assoc, Nat.mod_add_mod]
      simp[Nat.add_left_comm _ t.val]
      simp[Nat.add_comm]
    }
    · {
      match c, d with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => {
        simp
        match Nat.lt_trichotomy (r.val + s.val) n.pred with
        | Or.inl h' => {
          have h'':r.val + s.val < n:=Nat.lt_of_lt_pred h'
          have h''':=Nat.succ_lt_of_lt_pred h'
          simp at h'''
          simp[Nat.div_eq_zero_iff.mpr (Or.inr h''), Nat.div_eq_zero_iff.mpr (Or.inr h'''), Nat.mod_eq_of_lt h'', Nat.mod_eq_of_lt h''', Nat.add_right_comm _ 1 _]
        }
        | Or.inr (Or.inl h') => {
          simp[h', Nat.sub_add_cancel (n_pos h), Nat.div_self (n_pos h)]
          simp[Nat.add_right_comm _ _ 1, Nat.sub_add_cancel (n_pos h)]
          simp[Nat.div_eq_zero_iff.mpr (Or.inr (Fin.is_lt t))]
          simp[Nat.add_div_left _ (n_pos h), Nat.div_eq_zero_iff.mpr (Or.inr (Fin.is_lt t))]
          rw[add'_carry_comm]
        }
        | Or.inr (Or.inr h') => {
          have h'':=Nat.le_of_pred_lt h'
          have h0:(r.val + s.val) / n = 1:=by{
            apply Nat.div_eq_one_of_le_and_lt_two
            · exact h''
            · {
              rw[←Nat.mod_eq_of_lt (Fin.is_lt r), ←Nat.mod_eq_of_lt (Fin.is_lt s)]
              apply Nat.lt_of_lt_of_le (Nat.mod_add_mod_lt_mul_two_pred (n_pos h))
              · simp
            }
          }
          have h1':(r.val + s.val) % n + 1 < n:=by{
            have h':=Nat.mod_add_mod_lt_mul_two_pred (x:=r.val) (y:=s.val) (n_pos h)
            rw[Nat.mod_add_mod_eq] at h'
            simp[Nat.mod_eq_of_lt (Fin.is_lt _)] at h'
            simp[Nat.not_lt_of_ge h'', Nat.add_comm] at h'
            rw[Nat.add_sub_assoc (n_pos h)] at h'
            have h'':=Nat.lt_of_add_lt_add_left h'
            apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right h'' 1)
            simp[Nat.sub_add_cancel (n_pos h)]
          }
          have h0':(r.val + s.val + 1) / n = 1:=by{
            rw[Nat.add_div (n_pos h)]
            rw[Nat.mod_eq_of_lt (n_gt1 h)]
            simp[Nat.not_le_of_gt h1', h0, n_gt1 h]
          }
          have h1:((r.val + s.val) % n + 1) / n = 0:=by{
            rw[Nat.div_eq_zero_iff]
            simp[h1']
          }
          have h2:(r.val + s.val + 1) % n = (r.val + s.val) % n + 1:=by{
            symm
            nth_rw 1 [←Nat.mod_eq_of_lt (n_gt1 h)]
            rw[Nat.mod_add_mod_eq]
            simp[Nat.ne_zero_of_lt (n_pos h)]
            simp[Nat.mod_eq_of_lt (n_gt1 h)]
            exact h1'
          }
          simp[h0, h0', h2, Nat.add_right_comm _ 1]
        }
      }
    }
  }
}

theorem addCarry_zero{x:StrNat n h}:x.addCarry ⟨0, by{simp}⟩=x:=by{
  match x with
  | [] => simp[ofDigit2]
  | a::x => {
    simp[Digit.half_add_out, Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out', Nat.mod_eq_of_lt a.is_lt, Nat.div_eq_zero_iff.mpr (Or.inr a.is_lt)]
    have ih:=addCarry_zero (x:=x)
    simp at ih
    rw[ih]
  }
}

theorem addCarry_addCarry_eq_ofDigit2_add'{x:StrNat n h}{c d:Digit 2}:(x.addCarry c).addCarry d = x.add' (ofDigit2 c) d:=by{
  match x with
  | [] => rw[nil_add', addCarry_nil]
  | a::x' => match c, d with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => {
      have h_lemma{x:StrNat n h}:x.addCarry ⟨0, by{simp}⟩=x:=addCarry_zero
      simp at h_lemma
      simp[Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out, Digit.half_add_out', ofDigit2, h_lemma]
    }
    | ⟨1, _⟩, ⟨1, _⟩ => {
      have h_lemma{x:StrNat n h}:x.addCarry ⟨0, by{simp}⟩=x:=addCarry_zero
      simp at h_lemma
      simp[Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out, Digit.half_add_out', ofDigit2]
      apply congrArg
      cases lt_or_eq_of_le (Nat.le_pred_of_lt a.is_lt) with
      | inl ha => {
        have ha':=Nat.succ_lt_of_lt_pred ha
        simp at ha'
        simp[Nat.div_eq_zero_iff.mpr (Or.inr ha'), Nat.mod_eq_of_lt ha', h_lemma]
      }
      | inr ha => {
        simp[ha, Nat.sub_add_cancel (n_pos h), Nat.succ_div, Nat.ne_of_gt (n_gt1 h), h_lemma]
      }
    }
}
theorem add'_eq_add'_zero_addCarry{x y:StrNat n h}{c:Digit 2}:x.add' y c = (x.add' y ⟨0, by{simp}⟩).addCarry c:=by{
  match c with
  | ⟨0, _⟩ => rw[addCarry_zero]
  | ⟨1, _⟩ => match x, y with
    | [], _ => rw[nil_add', nil_add', addCarry_zero]
    | _, [] => rw[add'_nil, add'_nil, addCarry_zero]
    | a::x', b::y' => {
      simp[Digit.half_add_out, Digit.half_add_carry, Digit.half_add_carry', Digit.half_add_out']
      apply congrArg
      have h_lemma{x:StrNat n h}:x.addCarry ⟨0, by{simp}⟩=x:=addCarry_zero
      simp at h_lemma
      match Nat.lt_trichotomy (a.val + b.val) n.pred with
      | Or.inl hab => {
        have hab':=Nat.lt_of_lt_of_le hab (Nat.pred_le _)
        have hab'':=Nat.succ_lt_of_lt_pred hab
        simp at hab''
        simp[Nat.div_eq_zero_iff.mpr (Or.inr hab''), Nat.div_eq_zero_iff.mpr (Or.inr hab'), Nat.mod_eq_of_lt hab', h_lemma]
      }
      | Or.inr (Or.inl hab) => {
        simp[hab, Nat.sub_add_cancel (n_pos h)]
        rw[add'_eq_add'_zero_addCarry]
        simp
      }
      | Or.inr (Or.inr hab) => {
        have hab':=Nat.le_of_pred_lt hab
        have h0:(a.val + b.val) / n = 1:=by{
          apply Nat.div_eq_one_of_le_and_lt_two hab'
          apply Nat.add_lt_add a.is_lt b.is_lt
        }
        have h0':(a.val + b.val) % n + 1 < n:=by{
          have ih:=Nat.mod_add_mod_lt_mul_two_pred (x:=a.val) (y:=b.val) (n_pos h)
          rw[Nat.mod_add_mod_eq] at ih
          simp[Nat.mod_eq_of_lt] at ih
          simp[Nat.not_lt_of_ge hab'] at ih
          rw[Nat.add_sub_assoc (n_pos h)] at ih
          rw[Nat.add_comm] at ih
          simp at ih
          exact Nat.succ_lt_of_lt_pred ih
        }
        have h1':((a.val + b.val) % n + 1) / n = 0:=Nat.div_eq_zero_iff.mpr (Or.inr h0')
        have h1:(a.val + b.val + 1) / n = 1:=by{
          rw[Nat.add_div (n_pos h)]
          simp[Nat.mod_eq_of_lt (n_gt1 h), Nat.not_le_of_lt h0', Nat.div_eq_zero_iff.mpr (Or.inr (n_gt1 h)), h0]
        }
        simp[h1', h1, h0, h_lemma]
      }
    }
}

theorem add'_addCarry_comm{x y:StrNat n h}{c d:Digit 2}:add' (addCarry x c) y d = addCarry (add' x y c) d:=by{
  match y with
  | [] => rw[add'_nil, add'_nil]
  | s::y' => match x with
    | [] => rw[addCarry_nil, nil_add', add'_comm, ←addCarry_addCarry_eq_ofDigit2_add'];
    | r::x' => {
      have h_lemma{x:StrNat n h}:x.addCarry ⟨0, by{simp}⟩=x:=addCarry_zero
      simp at h_lemma
      simp[Digit.half_add_out, Digit.half_add_out', Digit.half_add_carry, Digit.half_add_carry']
      match c, d with
      | ⟨0, _⟩, ⟨0, _⟩ => {
        simp[Nat.mod_eq_of_lt r.is_lt, Nat.div_eq_zero_iff.mpr (Or.inr r.is_lt), h_lemma]
      }
      | ⟨0, _⟩, ⟨1, _⟩ => {
        simp[Nat.mod_eq_of_lt r.is_lt, Nat.div_eq_zero_iff.mpr (Or.inr r.is_lt), h_lemma]
        apply congrArg
        match Nat.lt_trichotomy (r.val + s.val) n.pred with
        | Or.inl hv => {
          have hv':=Nat.lt_of_lt_of_le hv (Nat.pred_le _)
          have hv'':=Nat.succ_lt_of_lt_pred hv
          simp at hv'
          simp[Nat.div_eq_zero_iff.mpr (Or.inr hv'), Nat.div_eq_zero_iff.mpr (Or.inr hv''), Nat.mod_eq_of_lt hv', h_lemma]
        }
        | Or.inr (Or.inl hv) => {
          simp[hv, Nat.sub_add_cancel (n_pos h), Nat.div_self (n_pos h)]
          rw[add'_eq_add'_zero_addCarry]
          simp
        }
        | Or.inr (Or.inr hv) => {
          have hv':=Nat.le_of_pred_lt hv
          have h0:(r.val + s.val) / n = 1:=by{
            apply Nat.div_eq_one_of_le_and_lt_two hv'
            apply Nat.add_lt_add r.is_lt s.is_lt
          }
          have h0':(r.val + s.val) % n + 1 < n:=by{
            have ih:=Nat.mod_add_mod_lt_mul_two_pred (x:=r.val) (y:=s.val) (n_pos h)
            rw[Nat.mod_add_mod_eq] at ih
            simp[Nat.mod_eq_of_lt] at ih
            simp[Nat.not_lt_of_ge hv'] at ih
            rw[Nat.add_sub_assoc (n_pos h)] at ih
            rw[Nat.add_comm] at ih
            simp at ih
            exact Nat.succ_lt_of_lt_pred ih
          }
          have h1':((r.val + s.val) % n + 1) / n = 0:=Nat.div_eq_zero_iff.mpr (Or.inr h0')
          have h1:(r.val + s.val + 1) / n = 1:=by{
            rw[Nat.add_div (n_pos h)]
            simp[Nat.mod_eq_of_lt (n_gt1 h), Nat.not_le_of_lt h0', Nat.div_eq_zero_iff.mpr (Or.inr (n_gt1 h)), h0]
          }
          simp[h1', h1, h0, h_lemma]
        }
      }
      | ⟨1, _⟩, ⟨0, _⟩ => {
        simp[Nat.add_right_comm _ 1, h_lemma]
        apply congrArg
        cases lt_or_eq_of_le (Nat.le_pred_of_lt r.is_lt) with
        | inl hr => {
          have hr':=Nat.succ_lt_of_lt_pred hr
          simp at hr'
          simp[Nat.div_eq_zero_iff.mpr (Or.inr hr'), Nat.mod_eq_of_lt hr', Nat.add_right_comm _ _ 1]
          symm
          rw[add'_eq_add'_zero_addCarry]
          simp
          rw[add'_addCarry_comm]
        }
        | inr hr => {
          simp[hr, Nat.sub_add_cancel (n_pos h), Nat.add_right_comm _ _ 1, Nat.add_div_left _ (n_pos h), Nat.div_eq_zero_iff.mpr (Or.inr s.is_lt), Nat.div_self (n_pos h)]
          rw[add'_addCarry_comm, h_lemma]
        }
      }
      | ⟨1, _⟩, ⟨1, _⟩ => {
        simp[Nat.add_assoc _ s.val, Nat.add_right_comm _ _ 1]
        apply congrArg
        rw[add'_addCarry_comm]
        simp[←Nat.add_assoc, Nat.add_right_comm _ _ 1]
        cases lt_or_eq_of_le (Nat.le_pred_of_lt r.is_lt) with
        | inl hr => {
          have hr':=Nat.succ_lt_of_lt_pred hr
          simp at hr'
          simp[Nat.div_eq_zero_iff.mpr (Or.inr hr'), Nat.mod_eq_of_lt hr', Nat.add_right_comm (r.val + 1) _ s.val]
          match Nat.lt_trichotomy (r.val + 1 + s.val) n.pred with
          | Or.inl hrs => {
            have hrs':=Nat.lt_of_lt_of_le hrs (Nat.pred_le _)
            have hrs'':=Nat.succ_lt_of_lt_pred hrs
            simp at hrs''
            simp[Nat.div_eq_zero_iff.mpr (Or.inr hrs''), Nat.div_eq_zero_iff.mpr (Or.inr hrs'), Nat.mod_eq_of_lt hrs']
          }
          | Or.inr (Or.inl hrs) => {
            simp[hrs]
          }
          | Or.inr (Or.inr hrs) => {
            have hrs':=Nat.le_of_pred_lt hrs
            have h0:(r.val + 1 + s.val) / n = 1:=by{
              apply Nat.div_eq_one_of_le_and_lt_two hrs'
              rw[Nat.add_right_comm]
              apply Nat.succ_lt_of_lt_pred
              rw[←Nat.mod_eq_of_lt r.is_lt, ←Nat.mod_eq_of_lt s.is_lt]
              apply Nat.mod_add_mod_lt_mul_two_pred (n_pos h)
            }
            have h1:(r.val + 1 + s.val) % n + 1 < n:=by{
              have ih:=Nat.mod_add_mod_lt_mul_two_pred (x:=r.val + 1) (y:=s.val) (n_pos h)
              rw[Nat.mod_add_mod_eq] at ih
              simp[Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt s.is_lt] at ih
              simp[Nat.not_lt_of_ge hrs'] at ih
              simp[Nat.add_sub_assoc (n_pos h), Nat.add_comm _ n] at ih
              exact Nat.succ_lt_of_lt_pred ih
            }
            have h2:(r.val + 1 + s.val + 1) / n = 1:=by{
              rw[Nat.add_div (n_pos h)]
              rw[Nat.mod_eq_of_lt (n_gt1 h)]
              simp[Nat.not_le_of_lt h1, h0, n_gt1 h]
            }
            have h3:((r.val + 1 + s.val) % n + 1) / n = 0:=Nat.div_eq_zero_iff.mpr (Or.inr h1)
            simp[h0, h2, h3, h_lemma]
            symm
            rw[add'_eq_add'_zero_addCarry]
            simp
          }
        }
        | inr hr => {
          simp[hr, Nat.sub_add_cancel (n_pos h), Nat.div_self (n_pos h), Nat.add_div_left _ (n_pos h), Nat.mod_eq_of_lt, Nat.div_eq_zero_iff.mpr (Or.inr s.is_lt), Nat.add_comm 1]
        }
      }
    }
}

theorem add_nil{x:StrNat n h}:x.add [] = x:=by{
  unfold add
  rw[add'_nil, addCarry_zero]
}
theorem nil_add{x:StrNat n h}:add [] x = x:=by{
  rw[add_comm, add_nil]
}

theorem addCarry_add'_comm{x y:StrNat n h}{c d:Digit 2}:add' x (addCarry y c) d = addCarry (add' x y c) d:=by{
  rw[add'_comm, add'_addCarry_comm, add'_comm]
}

theorem addCarry_addCarry_tricycle{x:StrNat n h}{a b c:Digit n}:(x.addCarry ⟨(a.val + b.val) / n, by{
  apply Nat.div_lt_of_lt_mul
  rw[mul_two]
  apply Nat.add_lt_add a.is_lt b.is_lt
}⟩).addCarry ⟨((a.val + b.val) % n + c.val) / n, by{
  apply Nat.div_lt_of_lt_mul
  rw[mul_two]
  apply Nat.add_lt_add (Nat.mod_lt _ (n_pos h)) c.is_lt
}⟩ = (x.addCarry ⟨(b.val + c.val) / n, by{
  apply Nat.div_lt_of_lt_mul
  rw[mul_two]
  apply Nat.add_lt_add b.is_lt c.is_lt
}⟩).addCarry ⟨(a.val + (b.val + c.val) % n) / n, by{
  apply Nat.div_lt_of_lt_mul
  rw[mul_two]
  apply Nat.add_lt_add a.is_lt (Nat.mod_lt _ (n_pos h))
}⟩ := by{
  cases lt_or_ge (a.val + b.val) n with
  | inl hab => {
    cases lt_or_ge (b.val + c.val) n with
    | inl hbc => {
      simp[Nat.div_eq_zero_iff.mpr (Or.inr hab), Nat.div_eq_zero_iff.mpr (Or.inr hbc), Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hbc, Nat.add_assoc]
    }
    | inr hbc => {
      have hbc':(b.val + c.val) / n = 1:=by{
        apply Nat.div_eq_one_of_le_and_lt_two hbc
        apply Nat.add_lt_add b.is_lt c.is_lt
      }
      have habc:(a.val + b.val + c.val) / n = 1:=by{
        apply Nat.div_eq_one_of_le_and_lt_two
        · rw[Nat.add_assoc]; apply Nat.le_add_left_of_le hbc
        · apply Nat.add_lt_add hab c.is_lt
      }
      have hbc'':(b.val + c.val) % n = b.val + c.val - n:=by{
        apply Nat.eq_sub_of_add_eq
        symm
        nth_rw 1 [←Nat.mod_eq_of_lt b.is_lt, ←Nat.mod_eq_of_lt c.is_lt]
        rw[Nat.mod_add_mod_eq]
        simp[Nat.ne_zero_of_lt (n_pos h), Eq.comm, Nat.mod_eq_of_lt]
        exact hbc
      }
      have habc':(a.val + (b.val + c.val) % n) / n = 0:=by{
        rw[hbc'', ←Nat.add_sub_assoc hbc]
        simp
        apply Or.inr
        apply Nat.sub_lt_left_of_lt_add (Nat.le_add_left_of_le hbc)
        rw[←Nat.add_assoc]
        apply Nat.add_lt_add hab c.is_lt
      }
      simp[hbc', habc', Nat.mod_eq_of_lt hab, habc, Nat.div_eq_zero_iff.mpr (Or.inr hab), addCarry_carry_comm]
    }
  }
  | inr hab => {
    have hab':(a.val + b.val) / n = 1:=by{
      apply Nat.div_eq_one_of_le_and_lt_two hab
      apply Nat.add_lt_add a.is_lt b.is_lt
    }
    have hab'':(a.val + b.val) % n = a.val + b.val - n:=by{
      apply Nat.eq_sub_of_add_eq
      symm
      nth_rw 1 [←Nat.mod_eq_of_lt a.is_lt, ←Nat.mod_eq_of_lt b.is_lt]
      rw[Nat.mod_add_mod_eq]
      simp[Nat.ne_zero_of_lt (n_pos h), Eq.comm, Nat.mod_eq_of_lt]
      exact hab
    }
    have habc:((a.val + b.val) % n + c.val) / n = (a.val + b.val + c.val) / n - 1:=by{
      rw[hab'']
      rw[←Nat.sub_add_comm hab]
      rw[Nat.sub_div_of_dvd (by{simp})]
      simp[Nat.div_self (n_pos h)]
    }
    simp[hab', habc]
    cases lt_or_ge (b.val + c.val) n with
    | inl hbc => {
      have habc':(a.val + b.val + c.val) / n = 1:=by{
        apply Nat.div_eq_one_of_le_and_lt_two
        · apply Nat.le_add_right_of_le hab
        · rw[Nat.add_assoc]; apply Nat.add_lt_add a.is_lt hbc
      }
      simp[Nat.div_eq_zero_iff.mpr (Or.inr hbc), Nat.mod_eq_of_lt hbc, ←Nat.add_assoc, habc']
      rw[addCarry_carry_comm]
    }
    | inr hbc => {
      have hbc':(b.val + c.val) / n = 1:=by{
        apply Nat.div_eq_one_of_le_and_lt_two hbc
        apply Nat.add_lt_add b.is_lt c.is_lt
      }
      have hbc'':(b.val + c.val) % n = b.val + c.val - n:=by{
        apply Nat.eq_sub_of_add_eq
        symm
        nth_rw 1 [←Nat.mod_eq_of_lt b.is_lt, ←Nat.mod_eq_of_lt c.is_lt]
        rw[Nat.mod_add_mod_eq]
        simp[Nat.ne_zero_of_lt (n_pos h), Eq.comm, Nat.mod_eq_of_lt]
        exact hbc
      }
      have habc':(a.val + (b.val + c.val) % n) / n = (a.val + b.val + c.val) / n - 1:=by{
        rw[hbc'', ←Nat.add_sub_assoc hbc, ←Nat.add_assoc]
        rw[Nat.sub_div_of_dvd (by{simp})]
        simp[Nat.div_self (n_pos h)]
      }
      simp[hbc', habc']
    }
  }
}

theorem add_assoc{x y z:StrNat n h}:add (add x y) z = add x (add y z):=by{
  match x, y, z with
  | [], _, _ | _, [], _ | _, _, [] => simp[add_nil, nil_add]
  | a::x', b::y', c::z' => {
    simp[add, Digit.half_add_out, Digit.half_add_carry, Digit.half_add_out', Digit.half_add_carry', ←Nat.add_assoc]
    apply congrArg
    rw[add'_eq_add'_zero_addCarry (x:=x'), add'_addCarry_comm, add'_eq_add'_zero_addCarry (y:=z')]
    rw[add'_eq_add'_zero_addCarry (x:=y'), addCarry_add'_comm, add'_eq_add'_zero_addCarry (x:=x') (y:=add' _ _ _)]
    rw[←add, ←add, ←add, ←add, add_assoc]
    rw[addCarry_addCarry_tricycle]
  }
}
theorem ofDigit2_cancel{c d:Digit 2}(hcd:ofDigit2 (h:=h) c = ofDigit2 d):c = d:=by{
  match c, d with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => simp[ofDigit2] at hcd
}
theorem addCarry_cancel_left{x:StrNat n h}{c d:Digit 2}(hcd:x.addCarry c = x.addCarry d):c = d:=by{
  match x with
  | [] => simp at hcd; exact ofDigit2_cancel hcd
  | a::x' => {
    simp[Digit.half_add_out, Digit.half_add_out', Digit.half_add_carry, Digit.half_add_carry'] at hcd
    rw[List.cons_eq_cons] at hcd
    match c, d with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => {
      simp at hcd
      have hcd:=hcd.left
      have hcd:=Fin.val_eq_of_eq hcd
      simp at hcd
      have hcd':=Nat.succ_mod_ne_mod (x:=a.val) (Nat.ne_of_gt (n_gt1 h))
      simp[hcd] at hcd'
    }
  }
}
theorem addCarry_addCarry_cancel_left{x:StrNat n h}{c₁ c₂ d₁ d₂:Digit 2}(hcd:(x.addCarry c₁).addCarry d₁ = (x.addCarry c₂).addCarry d₂):c₁.val + d₁.val = c₂.val + d₂.val:=by{
  have hcd':=congrArg toNat hcd
  simp[Nat.add_assoc] at hcd'
  exact hcd'
}
theorem addCarry_addCarry_cancel_left_iff{x:StrNat n h}{c₁ c₂ d₁ d₂:Digit 2}:((x.addCarry c₁).addCarry d₁ = (x.addCarry c₂).addCarry d₂)=(c₁.val + d₁.val = c₂.val + d₂.val):=by{
  simp
  apply Iff.intro
  · exact addCarry_addCarry_cancel_left
  · {
    intro h'
    match c₁, c₂ with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp[Fin.val_eq_val] at h'; simp[h']
    | ⟨0, _⟩, ⟨1, _⟩ =>
      match d₁, d₂ with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp at h'
      | ⟨1, _⟩, ⟨0, _⟩ => simp; rw[addCarry_carry_comm]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      match d₁, d₂ with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => simp at h'
      | ⟨0, _⟩, ⟨1, _⟩ => simp; rw[addCarry_carry_comm]
  }
}

theorem add'_le_length_iff_of_length_eq{x y:StrNat n h}{c:Digit 2}(hxy:x.length = y.length):(x.toNat + y.toNat + c.val < n ^ x.length) = ((add' x y c).take x.length = add' x y c):=by{
  match x, y with
  | [], [] => match c with | ⟨0, _⟩ | ⟨1, _⟩ => simp[ofDigit2]
  | a::x', b::y' => {
    simp at hxy
    simp
    have ih:=add'_le_length_iff_of_length_eq hxy (c:=a.half_add_carry b c)
    simp at ih
    rw[←ih]
    rw[Nat.add_right_comm _ a.val, ←Nat.add_assoc, Nat.add_right_comm _ b.val, ←Nat.mul_add, Nat.add_assoc, Nat.add_assoc, ←Nat.add_assoc a.val, Nat.pow_succ']
    simp[Digit.half_add_carry, Digit.half_add_carry']
    rw[←Nat.mul_lt_mul_left (n_pos h) (c:=n ^ x'.length)]
    rw[Nat.mul_add (k:=_ / _)]
    apply Iff.intro
    · {
      apply Nat.lt_of_le_of_lt
      simp
      apply Nat.mul_div_le
    }
    · {
      intro habc
      rw[←Nat.mul_add] at habc
      rw[Nat.mul_lt_mul_left (n_pos h)] at habc
      have habc':a.val + b.val + c.val < n + n:=by{
        apply Nat.lt_of_le_of_lt (Nat.add_le_add_left c.is_le _)
        apply Nat.succ_lt_of_lt_pred
        simp
        rw[Nat.add_sub_assoc (n_pos h)]
        apply Nat.add_lt_add_of_lt_of_le a.is_lt
        apply Nat.le_pred_of_lt b.is_lt
      }
      cases lt_or_ge (a.val + b.val + c.val) n with
      | inl habc'' => {
        simp[Nat.div_eq_zero_iff.mpr (Or.inr habc'')] at habc
        apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.le_pred_of_lt habc)) _)
        apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left habc'' _)
        simp[Nat.mul_sub]
        rw[Nat.sub_add_cancel]
        apply Nat.le_mul_of_pos_right _ (Nat.pow_pos (n_pos h))
      }
      | inr habc'' => {
        have habc''':=Nat.div_eq_one_of_le_and_lt_two habc'' habc'
        simp[habc'''] at habc
        have habc0:=Nat.le_pred_of_lt (Nat.lt_pred_of_succ_lt habc)
        apply Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left n habc0) habc')
        simp[Nat.mul_sub]
        rw[Nat.sub_sub]
        rw[Nat.sub_add_cancel]
        rw[←Nat.mul_two]
        apply Nat.mul_le_mul_left
        apply Nat.succ_le_of_lt
        simp[Nat.pow_gt_one_iff, n_gt1 h]
        apply Nat.pos_of_ne_zero
        intro hn
        simp[hn] at habc
      }
    }
  }
}
theorem add'_ge_length_iff_length_eq{x y:StrNat n h}{c:Digit 2}(hxy:x.length = y.length):(x.toNat + y.toNat + c.val ≥ n ^ x.length) = ((add' x y c).length = x.length + 1):=by{
  match x, y with
  | [], [] => match c with | ⟨0, _⟩ | ⟨1, _⟩ => simp[ofDigit2]
  | a::x', b::y' => {
    simp at hxy
    simp
    rw[←add'_ge_length_iff_length_eq hxy]
    simp[Digit.half_add_carry, Digit.half_add_carry']
    rw[Nat.add_right_comm _ a.val, ←Nat.add_assoc, Nat.add_right_comm _ b.val, ←Nat.mul_add, Nat.add_assoc, Nat.add_assoc, ←Nat.add_assoc a.val, Nat.pow_succ']
    have habc0:a.val + b.val + c.val < n + n:=by{
      apply Nat.lt_of_le_of_lt (Nat.add_le_add_left c.is_le _)
      apply Nat.succ_lt_of_lt_pred
      simp
      rw[Nat.add_sub_assoc (n_pos h)]
      apply Nat.add_lt_add_of_lt_of_le a.is_lt
      apply Nat.le_pred_of_lt b.is_lt
    }
    apply Iff.intro
    · {
      intro habc
      apply Nat.le_of_not_lt
      intro habc'
      apply Nat.not_lt_of_le habc
      cases lt_or_ge (a.val + b.val + c.val) n with
      | inl habc'' => {
        simp[Nat.div_eq_zero_iff.mpr (Or.inr habc'')] at habc'
        apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.le_pred_of_lt habc')) _)
        apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left habc'' _)
        simp[Nat.mul_sub]
        rw[Nat.sub_add_cancel]
        apply Nat.le_mul_of_pos_right _ (Nat.pow_pos (n_pos h))
      }
      | inr habc'' => {
        have habc''':=Nat.div_eq_one_of_le_and_lt_two habc'' habc0
        simp[habc'''] at habc'
        have habc0':=Nat.le_pred_of_lt (Nat.lt_pred_of_succ_lt habc')
        apply Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left n habc0') habc0)
        simp[Nat.mul_sub]
        rw[Nat.sub_sub]
        rw[Nat.sub_add_cancel]
        rw[←Nat.mul_two]
        apply Nat.mul_le_mul_left
        apply Nat.succ_le_of_lt
        simp[Nat.pow_gt_one_iff, n_gt1 h]
        apply Nat.pos_of_ne_zero
        intro hn
        simp[hn] at habc'
      }
    }
    · {
      intro habc
      have habc':=Nat.mul_le_mul_left n habc
      rw[Nat.mul_add] at habc'
      apply Nat.le_trans habc'
      simp
      apply Nat.mul_div_le
    }
  }
}

theorem add'_cycle3_assoc{x y z:StrNat n h}(hx:x ≠ [])(hy:y ≠ [])(hz:z ≠ []):StrNat.toNat (h:=h)
    (List.take (x.length * y.length * z.length) (StrNat.add' (h:=h)
    (List.replicate z.length
        (List.take (x.length * y.length)
          (StrNat.add' (h:=h) (List.replicate y.length x).flatten
            (List.replicate x.length y).flatten
            (if
                StrNat.toNat (h:=h) (List.replicate y.length x).flatten +
                    StrNat.toNat (h:=h) (List.replicate x.length y).flatten <
                  n ^ (x.length * y.length) then
              ⟨0, by{simp}⟩
            else ⟨1, by{simp}⟩)))).flatten
    (List.replicate (x.length * y.length) z).flatten
    (if
        StrNat.toNat (h:=h)
              (List.replicate z.length
                  (List.take (x.length * y.length)
                    (StrNat.add' (h:=h) (List.replicate y.length x).flatten
                      (List.replicate x.length y).flatten
                      (if
                          StrNat.toNat (h:=h) (List.replicate y.length x).flatten +
                              StrNat.toNat (h:=h) (List.replicate x.length y).flatten <
                            n ^ (x.length * y.length) then
                        ⟨0, by{simp}⟩
                      else ⟨1, by{simp}⟩)))).flatten +
            StrNat.toNat (h:=h) (List.replicate (x.length * y.length) z).flatten <
          n ^ (x.length * y.length * z.length) then
      ⟨0, by{simp}⟩
    else ⟨1, by{simp}⟩))) =
  StrNat.toNat (h:=h)
    (List.take (x.length * y.length * z.length) (StrNat.add' (h:=h) (List.replicate (y.length * z.length) x).flatten
    (List.replicate (x.length)
        (List.take (y.length * z.length)
          (StrNat.add' (h:=h) (List.replicate z.length y).flatten
            (List.replicate y.length z).flatten
            (if
                StrNat.toNat (h:=h) (List.replicate z.length y).flatten +
                    StrNat.toNat (h:=h) (List.replicate y.length z).flatten <
                  n ^ (y.length * z.length) then
              ⟨0, by{simp}⟩
            else ⟨1, by{simp}⟩)))).flatten
    (if
        StrNat.toNat (h:=h) (List.replicate (y.length * z.length) x).flatten +
            StrNat.toNat (h:=h)
              (List.replicate x.length
                  (List.take (y.length * z.length)
                    (StrNat.add' (h:=h) (List.replicate z.length y).flatten
                      (List.replicate y.length z).flatten
                      (if
                          StrNat.toNat (h:=h) (List.replicate z.length y).flatten +
                              StrNat.toNat (h:=h) (List.replicate y.length z).flatten <
                            n ^ (y.length * z.length) then
                        ⟨0, by{simp}⟩
                      else ⟨1, by{simp}⟩)))).flatten <
          n ^ (x.length * y.length * z.length) then
      ⟨0, by{simp}⟩
    else ⟨1, by{simp}⟩))):=by{
  simp
  cases lt_or_ge (StrNat.toNat (h:=h) (List.replicate y.length x).flatten + StrNat.toNat (h:=h) (List.replicate x.length y).flatten) (n ^ (x.length * y.length)) with
  | inl hxy => {
    simp[hxy]
    have hxy':List.take (List.length x * List.length y) (add' (h:=h) (List.replicate (List.length y) x).flatten (List.replicate (List.length x) y).flatten ⟨0, by{simp}⟩) = add' (h:=h) (List.replicate (List.length y) x).flatten (List.replicate (List.length x) y).flatten ⟨0, by{simp}⟩:=by{
      rw[Nat.mul_comm x.length, ←List.length_flatten_replicate]
      rw[←add'_le_length_iff_of_length_eq (by{simp[Nat.mul_comm]})]
      simp
      rw[Nat.mul_comm y.length]
      exact hxy
    }
    have hxy'':(add' (h:=h) (List.replicate (List.length y) x).flatten (List.replicate (List.length x) y).flatten ⟨0, by{simp}⟩).length = x.length * y.length:=by{
      simp at hxy'
      simp
      apply le_antisymm hxy'
      apply (Nat.le_trans · le_add'_length)
      simp
    }
    have hxy0:x.toNat * ((n ^ (x.length * y.length * z.length) - 1) / (n ^ x.length - 1)) + y.toNat * ((n ^ (x.length * y.length * z.length) - 1) / (n ^ y.length - 1)) < n ^ (x.length * y.length * z.length):=by{
      simp[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hxy
      have hxy0:=Nat.mul_le_mul_right ((n ^ (x.length * y.length * z.length) - 1) / (n ^ (x.length * y.length) - 1)) (Nat.le_pred_of_lt hxy)
      simp at hxy0
      rw[Nat.mul_comm y.length x.length] at hxy0
      rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred'] at hxy0
      rw[Nat.add_mul] at hxy0
      rw[Nat.mul_right_comm x.toNat, Nat.mul_assoc x.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred'] at hxy0
      rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred'] at hxy0
      apply Nat.lt_of_le_pred (Nat.pow_pos (n_pos h)) hxy0
    }
    rw[Digit.zero_digit2] at hxy' hxy''
    rw[hxy']
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=z.length)]
    simp[hxy'']
    rw[Nat.add_mul]
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=y.length)]
    simp
    rw[Nat.mul_comm y.length]
    rw[Nat.mul_right_comm, Nat.mul_assoc _ (_ / _)]
    rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=y.length * z.length)]
    simp
    rw[Nat.mul_comm (y.length * z.length), ←Nat.mul_assoc x.length y.length z.length, Nat.mul_comm z.length (x.length * y.length)]
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.length) (x:=y)]
    simp
    rw[Nat.mul_right_comm _ (_ / _), Nat.mul_assoc _ (_ / _), ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
    simp[Nat.add_assoc]
    cases lt_or_ge (StrNat.toNat (h:=h) (List.replicate z.length y).flatten + StrNat.toNat (h:=h) (List.replicate y.length z).flatten) (n ^ (y.length * z.length)) with
    | inl hyz => {
      apply congrArg (· % _)
      simp[hyz]
      have hyz':List.take (List.length y * List.length z) (add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten ⟨0, by{simp}⟩) = add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten ⟨0, by{simp}⟩:=by{
        rw[Nat.mul_comm y.length, ←List.length_flatten_replicate]
        rw[←add'_le_length_iff_of_length_eq (by{simp[Nat.mul_comm]})]
        simp
        rw[Nat.mul_comm z.length]
        exact hyz
      }
      have hyz'':(add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten ⟨0, by{simp}⟩).length = y.length * z.length:=by{
        simp at hyz'
        simp
        apply le_antisymm hyz'
        apply (Nat.le_trans · le_add'_length)
        simp
      }
      rw[Digit.zero_digit2] at hyz' hyz''
      rw[hyz']
      repeat rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
      simp[hyz'']
      repeat rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
      rw[Nat.add_mul]
      symm
      simp
      rw[Nat.mul_comm z.length y.length]
      rw[Nat.mul_right_comm, Nat.mul_assoc _ (_ / _), ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[Nat.mul_right_comm, Nat.mul_assoc _ (_ / _), ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      simp[Nat.add_assoc, apply_ite Fin.val, ←Nat.mul_assoc]
    }
    | inr hyz => {
      simp[not_lt_of_ge hyz]
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.length * y.length)]
      simp
      have hyz':(y.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length y - 1)) + z.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length z - 1))) ≥ n ^ (x.length * y.length * z.length):=by{
        simp[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hyz
        rw[Nat.mul_comm z.length] at hyz
        have hyz':=Nat.mul_le_mul_right ((n ^ (x.length * (y.length * z.length)) - 1) / (n ^ (y.length * z.length) - 1)) hyz
        rw[Nat.add_mul] at hyz'
        rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred] at hyz'
        rw[Nat.mul_right_comm z.toNat, Nat.mul_assoc z.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred] at hyz'
        rw[←Nat.mul_assoc x.length] at hyz'
        apply (Nat.le_trans · hyz')
        rw[Nat.mul_assoc x.length]
        rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred]
        rw[Nat.le_div_iff_mul_le (by{
          apply Nat.lt_pred_of_succ_lt
          simp[Nat.pow_gt_one_iff, n_gt1 h]
          exact Nat.mul_pos (List.length_pos_of_ne_nil hy) (List.length_pos_of_ne_nil hz)
        })]
        rw[Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (_ ^ _)]
        apply Nat.sub_le_sub_left
        apply Nat.pow_le_pow_right (n_pos h)
        exact Nat.le_mul_of_pos_left _ (List.length_pos_of_ne_nil hx)
      }
      have hyz'':(add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten (1:Fin (1 + 1))).length = y.length * z.length + 1:=by{
        rw[Nat.mul_comm y.length, ←List.length_flatten_replicate]
        rw[←add'_ge_length_iff_length_eq (by{simp[Nat.mul_comm]})]
        simp
        rw[Nat.mul_comm z.length]
        exact Nat.le_succ_of_le hyz
      }
      have hyz0:toNat (h:=h) ((add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten (1:Fin (1 + 1))).take (y.length * z.length)) = (add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten (1:Fin (1 + 1))).toNat - n ^ (y.length * z.length):=by{
        simp
        apply Nat.eq_sub_of_add_eq
        apply (Eq.trans · (Nat.mod_add_div _ (n ^ (y.length * z.length))))
        simp
        symm
        rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (n_pos h)))]
        apply Nat.div_eq_one_of_le_and_lt_two (Nat.le_succ_of_le hyz)
        apply Nat.add_lt_add_of_lt_of_le (c:=Nat.succ _)
        · {
          apply Nat.lt_of_lt_of_le (toNat_lt_pow _)
          simp[Nat.mul_comm]
        }
        · {
          apply Nat.succ_le_of_lt
          apply Nat.lt_of_lt_of_le (toNat_lt_pow _)
          simp
        }
      }
      simp[Nat.not_lt_of_ge (Nat.le_add_left_of_le hyz')]
      symm
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.length), List.length_take, hyz'', min_eq_left (Nat.le_succ _)]
      rw[hyz0]
      simp[hyz'']
      rw[←Nat.sub_sub_right _ (Nat.pow_pos (n_pos h))]
      rw[Nat.sub_mul, Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred]
      rw[Nat.add_mul]
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred, replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
      simp
      rw[Nat.mul_comm z.length y.length, Nat.mul_assoc x.length y.length z.length]
      rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[Nat.mul_right_comm z.toNat, Nat.mul_assoc z.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[←Nat.mul_assoc]
      rw[←Nat.add_sub_assoc (by{simp; exact Nat.le_succ_of_le hyz'})]
      rw[ite_iff (Nat.sub_lt_iff_lt_add (by{
        apply Nat.le_trans (Nat.pred_le _)
        apply Nat.le_trans hyz'
        apply Nat.le_add_left
      }))]
      rw[←Nat.add_assoc (x.toNat * _) (y.toNat * _) (z.toNat * _)]
      have hxyz:x.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length x - 1)) +
                    y.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length y - 1)) +
                  z.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length z - 1)) <
                n ^ (List.length x * List.length y * List.length z) +
                  (n ^ (List.length x * List.length y * List.length z) - 1):=by{
        apply Nat.add_lt_add_of_lt_of_le hxy0
        apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (toNat_lt_pow _)))
        simp
        rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred]
      }
      simp[hxyz]
      rw[←Nat.add_sub_assoc (by{
        apply Nat.le_trans (Nat.pred_le _)
        exact hyz'
      })]
      rw[Nat.sub_sub_right _ (Nat.pow_pos (n_pos h))]
      rw[←Nat.mod_eq_sub_mod (by{
        apply Nat.le_add_right_of_le
        apply Nat.le_add_left_of_le
        exact hyz'
      })]
      simp[←Nat.add_assoc]
    }
  }
  | inr hxy => {
    simp[not_lt_of_ge hxy]
    have hxy':(x.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length x - 1)) + y.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length y - 1))) ≥ n ^ (x.length * y.length * z.length):=by{
      simp[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hxy
      rw[Nat.mul_comm y.length] at hxy
      have hxy':=Nat.mul_le_mul_right ((n ^ (x.length * y.length * z.length) - 1) / (n ^ (x.length * y.length) - 1)) hxy
      rw[Nat.add_mul] at hxy'
      rw[Nat.mul_right_comm x.toNat, Nat.mul_assoc x.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred'] at hxy'
      rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred'] at hxy'
      apply (Nat.le_trans · hxy')
      rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred']
      rw[Nat.le_div_iff_mul_le (by{
        apply Nat.lt_pred_of_succ_lt
        simp[Nat.pow_gt_one_iff, n_gt1 h]
        exact Nat.mul_pos (List.length_pos_of_ne_nil hx) (List.length_pos_of_ne_nil hy)
      })]
      rw[Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (_ ^ _)]
      apply Nat.sub_le_sub_left
      apply Nat.pow_le_pow_right (n_pos h)
      exact Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil hz)
    }
    have hxy'':(add' (h:=h) (List.replicate (List.length y) x).flatten (List.replicate (List.length x) y).flatten (1:Fin (1 + 1))).length = x.length * y.length + 1:=by{
      rw[Nat.mul_comm x.length, ←List.length_flatten_replicate]
      rw[←add'_ge_length_iff_length_eq (by{simp[Nat.mul_comm]})]
      simp
      rw[Nat.mul_comm y.length]
      exact Nat.le_succ_of_le hxy
    }
    have hxy0:toNat (h:=h) ((add' (h:=h) (List.replicate (List.length y) x).flatten (List.replicate (List.length x) y).flatten (1:Fin (1 + 1))).take (x.length * y.length)) = (add' (h:=h) (List.replicate (List.length y) x).flatten (List.replicate (List.length x) y).flatten (1:Fin (1 + 1))).toNat - n ^ (x.length * y.length):=by{
      simp
      apply Nat.eq_sub_of_add_eq
      apply (Eq.trans · (Nat.mod_add_div _ (n ^ (x.length * y.length))))
      simp
      symm
      rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (n_pos h)))]
      apply Nat.div_eq_one_of_le_and_lt_two (Nat.le_succ_of_le hxy)
      apply Nat.add_lt_add_of_lt_of_le (c:=Nat.succ _)
      · {
        apply Nat.lt_of_lt_of_le (toNat_lt_pow _)
        simp[Nat.mul_comm]
      }
      · {
        apply Nat.succ_le_of_lt
        apply Nat.lt_of_lt_of_le (toNat_lt_pow _)
        simp
      }
    }
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=z.length), hxy0]
    simp[hxy'']
    rw[Nat.mul_comm z.length (x.length * y.length)]
    rw[←Nat.sub_sub_right _ (Nat.pow_pos (n_pos h))]
    rw[Nat.sub_mul, Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred']
    rw[Nat.add_mul]
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=y.length)]
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.length)]
    simp
    rw[Nat.mul_comm y.length x.length]
    rw[Nat.mul_right_comm x.toNat, Nat.mul_assoc x.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
    rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
    rw[←Nat.sub_add_comm (by{
      apply Nat.le_trans (Nat.pred_le _)
      exact hxy'
    })]
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.length * y.length)]
    rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=y.length * z.length)]
    simp
    rw[Nat.mul_comm (y.length * z.length) x.length, ←Nat.mul_assoc x.length y.length z.length]
    cases lt_or_ge (StrNat.toNat (h:=h) (List.replicate z.length y).flatten + StrNat.toNat (h:=h) (List.replicate y.length z).flatten) (n ^ (y.length * z.length)) with
    | inl hyz => {
      have hyz':List.take (List.length y * List.length z) (add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten ⟨0, by{simp}⟩) = add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten ⟨0, by{simp}⟩:=by{
        rw[Nat.mul_comm y.length, ←List.length_flatten_replicate]
        rw[←add'_le_length_iff_of_length_eq (by{simp[Nat.mul_comm]})]
        simp
        rw[Nat.mul_comm z.length]
        exact hyz
      }
      have hyz'':(add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten ⟨0, by{simp}⟩).length = y.length * z.length:=by{
        simp at hyz'
        simp
        apply le_antisymm hyz'
        apply (Nat.le_trans · le_add'_length)
        simp
      }
      have hyz0:y.toNat * ((n ^ (x.length * y.length * z.length) - 1) / (n ^ y.length - 1)) + z.toNat * ((n ^ (x.length * y.length * z.length) - 1) / (n ^ z.length - 1)) < n ^ (x.length * y.length * z.length):=by{
        simp[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hyz
        have hyz0:=Nat.mul_le_mul_right ((n ^ (x.length * (y.length * z.length)) - 1) / (n ^ (y.length * z.length) - 1)) (Nat.le_pred_of_lt hyz)
        simp at hyz0
        rw[Nat.mul_comm z.length y.length] at hyz0
        rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred] at hyz0
        rw[Nat.add_mul] at hyz0
        rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred] at hyz0
        rw[Nat.mul_right_comm z.toNat, Nat.mul_assoc z.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred] at hyz0
        rw[←Nat.mul_assoc x.length y.length z.length] at hyz0
        apply Nat.lt_of_le_pred (Nat.pow_pos (n_pos h)) hyz0
      }
      symm
      simp[hyz]
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.length)]
      rw[Digit.zero_digit2] at hyz' hyz''
      rw[hyz']
      simp[hyz'']
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=z.length)]
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=y.length)]
      simp
      rw[Nat.mul_comm z.length y.length, Nat.add_mul]
      rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[Nat.mul_right_comm z.toNat, Nat.mul_assoc z.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[←Nat.mul_assoc x.length y.length z.length]
      rw[←Nat.add_assoc (x.toNat * _) (y.toNat * _) (z.toNat * _)]
      simp[Nat.not_lt_of_ge (Nat.le_add_right_of_le hxy')]
      symm
      rw[ite_iff (Nat.sub_lt_iff_lt_add (by{
        apply Nat.le_trans (Nat.pred_le _)
        apply Nat.le_trans hxy'
        apply Nat.le_add_right
      }))]
      have hxyz:x.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length x - 1)) +
                    y.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length y - 1)) +
                  z.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length z - 1)) <
                n ^ (List.length x * List.length y * List.length z) +
                  (n ^ (List.length x * List.length y * List.length z) - 1):=by{
        rw[Nat.add_assoc, Nat.add_comm _ (_ - 1)]
        apply (Nat.add_lt_add_of_le_of_lt · hyz0)
        apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (toNat_lt_pow _)))
        simp
        rw[Nat.mul_assoc x.length y.length z.length]
        rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred']
      }
      simp[hxyz]
      rw[Nat.sub_sub_right _ (Nat.pow_pos (n_pos h))]
      rw[←Nat.mod_eq_sub_mod (by{
        apply Nat.le_add_right_of_le
        apply Nat.le_add_right_of_le
        exact hxy'
      })]
    }
    | inr hyz => {
      simp[not_lt_of_ge hyz]
      have hyz':(y.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length y - 1)) + z.toNat * ((n ^ (List.length x * List.length y * List.length z) - 1) / (n ^ List.length z - 1))) ≥ n ^ (x.length * y.length * z.length):=by{
        simp[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hyz
        rw[Nat.mul_comm z.length] at hyz
        have hyz':=Nat.mul_le_mul_right ((n ^ (x.length * (y.length * z.length)) - 1) / (n ^ (y.length * z.length) - 1)) hyz
        rw[Nat.add_mul] at hyz'
        rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred] at hyz'
        rw[Nat.mul_right_comm z.toNat, Nat.mul_assoc z.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred] at hyz'
        rw[←Nat.mul_assoc x.length] at hyz'
        apply (Nat.le_trans · hyz')
        rw[Nat.mul_assoc x.length]
        rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred]
        rw[Nat.le_div_iff_mul_le (by{
          apply Nat.lt_pred_of_succ_lt
          simp[Nat.pow_gt_one_iff, n_gt1 h]
          exact Nat.mul_pos (List.length_pos_of_ne_nil hy) (List.length_pos_of_ne_nil hz)
        })]
        rw[Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one, Nat.mul_comm (_ ^ _)]
        apply Nat.sub_le_sub_left
        apply Nat.pow_le_pow_right (n_pos h)
        exact Nat.le_mul_of_pos_left _ (List.length_pos_of_ne_nil hx)
      }
      have hyz'':(add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten (1:Fin (1 + 1))).length = y.length * z.length + 1:=by{
        rw[Nat.mul_comm y.length, ←List.length_flatten_replicate]
        rw[←add'_ge_length_iff_length_eq (by{simp[Nat.mul_comm]})]
        simp
        rw[Nat.mul_comm z.length]
        exact Nat.le_succ_of_le hyz
      }
      have hyz0:toNat (h:=h) ((add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten (1:Fin (1 + 1))).take (y.length * z.length)) = (add' (h:=h) (List.replicate (List.length z) y).flatten (List.replicate (List.length y) z).flatten (1:Fin (1 + 1))).toNat - n ^ (y.length * z.length):=by{
        simp
        apply Nat.eq_sub_of_add_eq
        apply (Eq.trans · (Nat.mod_add_div _ (n ^ (y.length * z.length))))
        simp
        symm
        rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (n_pos h)))]
        apply Nat.div_eq_one_of_le_and_lt_two (Nat.le_succ_of_le hyz)
        apply Nat.add_lt_add_of_lt_of_le (c:=Nat.succ _)
        · {
          apply Nat.lt_of_lt_of_le (toNat_lt_pow _)
          simp[Nat.mul_comm]
        }
        · {
          apply Nat.succ_le_of_lt
          apply Nat.lt_of_lt_of_le (toNat_lt_pow _)
          simp
        }
      }
      apply congrArg (· % _)
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.length)]
      rw[hyz0]
      simp[hyz'']
      symm
      rw[←Nat.sub_sub_right _ (Nat.pow_pos (n_pos h))]
      rw[Nat.sub_mul, Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred]
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=z.length)]
      rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=y.length)]
      rw[Nat.add_mul]
      simp
      rw[Nat.mul_comm z.length y.length]
      rw[Nat.mul_right_comm y.toNat, Nat.mul_assoc y.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[Nat.mul_right_comm z.toNat, Nat.mul_assoc z.toNat, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[←Nat.add_sub_assoc (by{
        apply Nat.le_trans (Nat.pred_le _)
        rw[←Nat.mul_assoc x.length y.length z.length]
        exact hyz'
      })]
      rw[←Nat.mul_assoc x.length y.length z.length]
      rw[←Nat.add_assoc (x.toNat * _) (y.toNat * _) (z.toNat * _)]
    }
  }
}

theorem add'_cycle3_lengtheq{x y z:StrNat n h}:(List.take (List.length x * List.length y * List.length z)
      (StrNat.add' (h:=h)
        (List.replicate (List.length z)
            (List.take (List.length x * List.length y)
              (StrNat.add' (h:=h) (List.replicate (List.length y) x).flatten
                (List.replicate (List.length x) y).flatten
                (if
                    StrNat.toNat (h:=h) (List.replicate (List.length y) x).flatten +
                        StrNat.toNat (h:=h) (List.replicate (List.length x) y).flatten <
                      n ^ (List.length x * List.length y) then
                  (0:Fin 2)
                else (1:Fin 2))))).flatten
        (List.replicate (List.length x * List.length y) z).flatten
        (if
            StrNat.toNat (h:=h)
                  (List.replicate (List.length z)
                      (List.take (List.length x * List.length y)
                        (StrNat.add' (h:=h) (List.replicate (List.length y) x).flatten
                          (List.replicate (List.length x) y).flatten
                          (if
                              StrNat.toNat (h:=h) (List.replicate (List.length y) x).flatten +
                                  StrNat.toNat (h:=h) (List.replicate (List.length x) y).flatten <
                                n ^ (List.length x * List.length y) then
                            (0:Fin 2)
                          else (1:Fin 2))))).flatten +
                StrNat.toNat (h:=h) (List.replicate (List.length x * List.length y) z).flatten <
              n ^ (List.length x * List.length y * List.length z) then
          (0:Fin 2)
        else (1:Fin 2)))).length =
  (List.take (List.length x * List.length y * List.length z)
      (StrNat.add' (h:=h) (List.replicate (List.length y * List.length z) x).flatten
        (List.replicate (List.length x)
            (List.take (List.length y * List.length z)
              (StrNat.add' (h:=h) (List.replicate (List.length z) y).flatten
                (List.replicate (List.length y) z).flatten
                (if
                    StrNat.toNat (h:=h) (List.replicate (List.length z) y).flatten +
                        StrNat.toNat (h:=h) (List.replicate (List.length y) z).flatten <
                      n ^ (List.length y * List.length z) then
                  (0:Fin 2)
                else (1:Fin 2))))).flatten
        (if
            StrNat.toNat (h:=h) (List.replicate (List.length y * List.length z) x).flatten +
                StrNat.toNat (h:=h)
                  (List.replicate (List.length x)
                      (List.take (List.length y * List.length z)
                        (StrNat.add' (h:=h) (List.replicate (List.length z) y).flatten
                          (List.replicate (List.length y) z).flatten
                          (if
                              StrNat.toNat (h:=h) (List.replicate (List.length z) y).flatten +
                                  StrNat.toNat (h:=h) (List.replicate (List.length y) z).flatten <
                                n ^ (List.length y * List.length z) then
                            (0:Fin 2)
                          else (1:Fin 2))))).flatten <
              n ^ (List.length x * List.length y * List.length z) then
          (0:Fin 2)
        else (1:Fin 2)))).length:=by{
  simp
  rw[min_eq_left, min_eq_left]
  · {
    apply (Nat.le_trans · le_add'_length)
    simp
    apply Or.inl
    rw[Nat.mul_comm (y.length * z.length) x.length, ←Nat.mul_assoc x.length y.length z.length]
  }
  · {
    apply (Nat.le_trans · le_add'_length)
    simp
  }
}

end StrNat

namespace CycDec
variable {n:ℕ}
variable {h:n ≥ 2}
@[simp] theorem rotateLeft_rep_length{x:CycDec n h}{k:ℕ}:(x.rotateLeft k).rep.length = x.rep.length:=by{
  match x, k with
  | _, 0 => simp
  | ⟨_, _, _, _⟩, _ + 1 => {
    unfold rotateLeft
    rw[rotateLeft_rep_length]
    simp
  }
}
@[simp] theorem rotateLeftTo_rep_length{x:CycDec n h}{t:ℤ}:(x.rotateLeftTo t).rep.length = x.rep.length:=by{
  unfold rotateLeftTo
  simp
}
theorem add_comm{x y:CycDec n h}:add x y = add y x:=by{
  unfold add
  simp
  apply And.intro
  · {
    rw[StrNat.add'_comm]
    simp[min_comm y.exp]
    apply congrArg (StrNat.add' _ _ ·)
    apply ite_iff
    rw[Nat.add_comm, Nat.mul_comm]
  }
  · {
    apply And.intro
    · {
      simp[Nat.mul_comm y.rep.length, min_comm y.exp]
      apply congrArg (List.take _ ·)
      rw[StrNat.add'_comm]
      apply congrArg (StrNat.add' _ _ ·)
      apply ite_iff
      rw[Nat.add_comm]
    }
    · rw[min_comm]
  }
}

theorem add_assoc_of_eq_exp{x y z:CycDec n h}(hxy:x.exp = y.exp)(hyz:y.exp = z.exp):(x.add y).add z = x.add (y.add z):=by{
  have hxz:=hxy.trans hyz
  unfold add
  simp[hxy, hyz]
  simp[←hxz, hxy]
  rw[min_eq_left (by{
    apply (Nat.le_trans · StrNat.le_add'_length)
    simp
  })]
  rw[min_eq_left (by{
    apply (Nat.le_trans · StrNat.le_add'_length)
    simp
  })]
  simp[←hxy, ←Nat.mul_assoc]
  apply And.intro
  · {
    rw[StrNat.add'_eq_add'_zero_addCarry (x:=x.pre), StrNat.add'_addCarry_comm, StrNat.add'_eq_add'_zero_addCarry (y:=z.pre), ←StrNat.add, ←StrNat.add]
    symm
    rw[StrNat.add'_eq_add'_zero_addCarry (x:=y.pre), StrNat.addCarry_add'_comm, StrNat.add'_eq_add'_zero_addCarry (x:=x.pre), ←StrNat.add, ←StrNat.add, ←StrNat.add_assoc]
    symm
    rw[StrNat.addCarry_addCarry_cancel_left_iff]
    rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=z.rep.length)]
    symm
    rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.rep.length)]
    symm
    simp
    rw[min_eq_left (by{
      apply (Nat.le_trans · StrNat.le_add'_length)
      simp
    })]
    rw[min_eq_left (by{
      apply (Nat.le_trans · StrNat.le_add'_length)
      simp
    })]
    have h_digit2{c d:Digit 2}:(1 + c.val = d.val) = (c.val = 0 ∧ d.val = 1):=by{
      match c with | ⟨0, _⟩ | ⟨1, _⟩ => match d with | ⟨0, _⟩| ⟨1, _⟩ => simp
    }
    cases lt_or_ge (StrNat.toNat (List.replicate (List.length y.rep) x.rep).flatten + StrNat.toNat (List.replicate (List.length x.rep) y.rep).flatten) (n ^ (List.length x.rep * List.length y.rep)) with
    | inl hxy0 => {
      simp[hxy0, Nat.mod_eq_of_lt hxy0]
      cases lt_or_ge (StrNat.toNat (List.replicate (List.length z.rep) y.rep).flatten + StrNat.toNat (List.replicate (List.length y.rep) z.rep).flatten) (n ^ (List.length y.rep * List.length z.rep)) with
      | inl hyz0 => {
        simp[hyz0, Nat.mod_eq_of_lt hyz0]
        simp[apply_ite Fin.val]
        apply ite_iff
        rw[←propext_iff]
        apply congrArg (· < _)
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
        simp
        repeat rw[Nat.mul_comm y.rep.length x.rep.length]
        repeat rw[Nat.mul_comm z.rep.length (x.rep.length * y.rep.length)]
        rw[Nat.add_mul, Nat.add_mul]
        rw[Nat.mul_right_comm _ _ (_ / (n ^ (x.rep.length * y.rep.length) - 1))]
        rw[Nat.mul_right_comm _ _ (_ / (n ^ (x.rep.length * y.rep.length) - 1))]
        rw[Nat.mul_assoc x.rep.toNat]
        rw[Nat.mul_assoc y.rep.toNat]
        rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
        rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
        rw[Nat.mul_comm _ x.rep.length, ←Nat.mul_assoc x.rep.length]
        rw[Nat.add_assoc]
        simp
        rw[Nat.mul_comm z.rep.length]
        rw[Nat.mul_right_comm _ _ (_ / (n ^ (y.rep.length * z.rep.length) - 1))]
        rw[Nat.mul_right_comm _ _ (_ / (n ^ (y.rep.length * z.rep.length) - 1))]
        rw[Nat.mul_assoc y.rep.toNat]
        rw[Nat.mul_assoc z.rep.toNat]
        rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel (Nat.mul_assoc _ _ _ ▸ Nat.pow_pred_dvd_pow_mul_pred)]
        rw[←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel (Nat.mul_assoc _ _ _ ▸ Nat.pow_pred_dvd_pow_mul_pred)]
      }
      | inr hyz0 => {
        have hyz0':(StrNat.toNat (List.replicate (List.length z.rep) y.rep).flatten + StrNat.toNat (List.replicate (List.length y.rep) z.rep).flatten + 1) % n ^ (List.length y.rep * List.length z.rep) = StrNat.toNat (List.replicate (List.length z.rep) y.rep).flatten + StrNat.toNat (List.replicate (List.length y.rep) z.rep).flatten + 1 - n ^ (List.length y.rep * List.length z.rep):=by{
          apply Nat.eq_sub_of_add_eq
          symm
          apply Eq.trans (Nat.mod_add_div' _ (n ^ (y.rep.length * z.rep.length))).symm
          simp
          rw[Nat.mul_eq_right (Nat.ne_zero_of_lt (Nat.pow_pos (StrNat.n_pos h)))]
          apply Nat.div_eq_one_of_le_and_lt_two
          · exact Nat.le_succ_of_le hyz0
          · {
            apply Nat.succ_lt_of_lt_pred
            rw[←Nat.mod_eq_of_lt (StrNat.toNat_lt_pow (h:=h) _)]
            rw[←Nat.mod_eq_of_lt (StrNat.toNat_lt_pow (h:=h) (List.replicate y.rep.length z.rep).flatten)]
            simp[Nat.mul_comm z.rep.length]
            apply Nat.mod_add_mod_lt_mul_two_pred (Nat.pow_pos (StrNat.n_pos h))
          }
          all_goals
          assumption
        }
        simp[Nat.not_lt_of_ge hyz0]
        symm
        rw[h_digit2]
        simp[apply_ite Fin.val]
        rw[hyz0']
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
        rw[Nat.add_mul, Nat.sub_mul, Nat.add_mul, Nat.one_mul]
        simp
        repeat rw[Nat.mul_comm (y.rep.length * z.rep.length) x.rep.length, ←Nat.mul_assoc x.rep.length y.rep.length z.rep.length]
        repeat rw[Nat.mul_comm z.rep.length (x.rep.length * y.rep.length)]
        repeat rw[Nat.mul_comm y.rep.length x.rep.length]
        repeat rw[Nat.mul_comm z.rep.length y.rep.length]
        apply And.intro
        · {
          rw[Nat.add_mul]
          repeat rw[Nat.mul_assoc x.rep.length y.rep.length]
          rw[Nat.mul_right_comm _ _ (_ / (n ^ (y.rep.length * z.rep.length) - 1))]
          rw[Nat.mul_assoc y.rep.toNat]
          rw[←Nat.mul_div_assoc _ (Nat.pow_pred_dvd_pow_mul_pred' (k:=z.rep.length)), Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
          rw[Nat.mul_right_comm _ _ (_ / (n ^ (y.rep.length * z.rep.length) - 1))]
          rw[Nat.mul_assoc z.rep.toNat]
          rw[←Nat.mul_div_assoc _ (Nat.pow_pred_dvd_pow_mul_pred), Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
          have hyz0'':n ^ (x.rep.length * y.rep.length * z.rep.length) ≤ StrNat.toNat (h:=h) (List.replicate x.rep.length (List.replicate z.rep.length y.rep).flatten).flatten + StrNat.toNat (h:=h) (List.replicate x.rep.length (List.replicate y.rep.length z.rep).flatten).flatten:=by{
            repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (h:=h) (k:=x.rep.length)]
            simp[Nat.mul_comm z.rep.length y.rep.length]
            rw[←Nat.add_mul]
            apply (Nat.le_trans · (Nat.mul_le_mul_right _ hyz0))
            rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred]
            rw[Nat.le_div_iff_mul_le (by{
              apply Nat.lt_pred_of_succ_lt
              simp[Nat.pow_gt_one_iff]
              apply And.intro (StrNat.n_gt1 h)
              exact Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil z.rep_not_nil)
            })]
            rw[←Nat.mul_assoc, Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
            apply Nat.sub_le_sub_left
            apply Nat.pow_le_pow_right (StrNat.n_pos h)
            rw[Nat.mul_assoc]
            apply Nat.le_mul_of_pos_left
            exact List.length_pos_of_ne_nil x.rep_not_nil
          }
          repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hyz0''
          simp at hyz0''
          repeat rw[Nat.mul_comm z.rep.length y.rep.length] at hyz0''
          repeat rw[←Nat.mul_assoc x.rep.length y.rep.length z.rep.length] at hyz0''
          rw[Nat.mul_right_comm _ _ (_ / (n ^ (y.rep.length * z.rep.length) - 1))] at hyz0''
          rw[Nat.mul_right_comm _ _ (_ / (n ^ (y.rep.length * z.rep.length) - 1))] at hyz0''
          rw[Nat.mul_assoc y.rep.toNat] at hyz0''
          rw[Nat.mul_assoc z.rep.toNat] at hyz0''
          rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel (Nat.mul_assoc _ _ _ ▸ Nat.pow_pred_dvd_pow_mul_pred)] at hyz0''
          rw[←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel (Nat.mul_assoc _ _ _ ▸ Nat.pow_pred_dvd_pow_mul_pred)] at hyz0''
          rw[←Nat.add_sub_assoc (by{
            apply Nat.le_add_of_sub_le
            rw[Nat.mul_comm (n ^ _) (_ / _), ←Nat.mul_pred]
            simp
            rw[Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
            repeat rw[←Nat.mul_assoc]
            exact Nat.le_trans (Nat.pred_le _) hyz0''
          })]
          apply Nat.sub_lt_right_of_lt_add (by{
            apply Nat.le_add_left_of_le
            apply Nat.le_add_of_sub_le
            rw[Nat.mul_comm (n ^ _) (_ / _), ←Nat.mul_pred]
            simp
            rw[Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
            repeat rw[←Nat.mul_assoc]
            exact Nat.le_trans (Nat.pred_le _) hyz0''
          })
          rw[←Nat.add_assoc]
          apply Nat.add_lt_of_lt_sub
          rw[Nat.add_sub_assoc (by{
            apply Nat.le_mul_of_pos_left
            exact Nat.pow_pos (StrNat.n_pos h)
          })]
          rw[←Nat.pred_mul]
          simp
          rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred]
          rw[←Nat.add_assoc]
          apply Nat.add_lt_add_of_lt_of_le
          · {
            have hxy0'':n ^ (x.rep.length * y.rep.length * z.rep.length) > StrNat.toNat (h:=h) (List.replicate z.rep.length (List.replicate y.rep.length x.rep).flatten).flatten + StrNat.toNat (h:=h) (List.replicate z.rep.length (List.replicate x.rep.length y.rep).flatten).flatten:=by{
              repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (h:=h) (k:=z.rep.length)]
              simp[Nat.mul_comm y.rep.length x.rep.length]
              rw[←Nat.add_mul, Nat.mul_comm z.rep.length]
              rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred']
              apply Nat.lt_of_le_pred (Nat.pow_pos (StrNat.n_pos h))
              rw[Nat.div_le_iff_le_mul (by{
                apply Nat.lt_pred_of_succ_lt
                simp[Nat.pow_gt_one_iff, StrNat.n_gt1 h]
                exact Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil)
              })]
              apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hxy0))
              rw[Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
              simp
              simp[Nat.mul_sub, Nat.sub_mul]
              rw[Nat.sub_sub, Nat.add_comm (n ^ (x.rep.length * y.rep.length)), ←Nat.sub_sub]
              rw[←Nat.add_sub_assoc (Nat.pow_pos (StrNat.n_pos h))]
              rw[←Nat.add_sub_assoc (Nat.pow_pos (StrNat.n_pos h))]
              rw[Nat.sub_add_cancel (by{
                rw[Nat.sub_sub_right _ (Nat.pow_pos (StrNat.n_pos h))]
                rw[Nat.sub_add_comm (Nat.le_mul_of_pos_right _ (Nat.pow_pos (StrNat.n_pos h)))]
                rw[←Nat.mul_pred]
                apply Nat.le_succ_of_le
                apply Nat.le_trans (m:=n ^ (List.length x.rep * List.length y.rep * List.length z.rep))
                · apply Nat.pow_le_pow_right (StrNat.n_pos h); apply Nat.le_mul_of_pos_right; exact List.length_pos_of_ne_nil z.rep_not_nil
                · {
                  apply Nat.le_mul_of_pos_right
                  apply Nat.lt_pred_of_succ_lt
                  simp[Nat.pow_gt_one_iff, StrNat.n_gt1 h]
                  exact Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil)
                }
              })]
              rw[Nat.sub_sub_right _ (Nat.pow_pos (StrNat.n_pos h))]
              rw[Nat.sub_add_comm (n:=_ * _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (StrNat.n_pos h)))]
              rw[Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm (n ^ (x.rep.length * y.rep.length * z.rep.length)) 1, ←Nat.sub_sub]
              rw[Nat.add_sub_assoc (Nat.pow_pos (StrNat.n_pos h)), Nat.add_right_comm]
              rw[Nat.sub_add_cancel (by{
                apply Nat.le_pred_of_lt
                apply Nat.lt_mul_right
                · apply Nat.pow_pos (StrNat.n_pos h)
                · {
                  simp[Nat.pow_gt_one_iff, StrNat.n_gt1 h]
                  exact Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil)
                }
              })]
              rw[←Nat.sub_add_comm (Nat.mul_pos (Nat.pow_pos (StrNat.n_pos h)) (Nat.pow_pos (StrNat.n_pos h)))]
              rw[Nat.add_sub_assoc (by{
                apply Nat.le_pred_of_lt
                simp[Nat.pow_gt_one_iff, StrNat.n_gt1 h]
                exact Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil)
              })]
              apply Nat.le_add_right
            }
            repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (h:=h)] at hxy0''
            simp at hxy0''
            repeat rw[Nat.mul_comm y.rep.length x.rep.length] at hxy0''
            repeat rw[Nat.mul_comm z.rep.length (x.rep.length * y.rep.length)] at hxy0''
            rw[Nat.mul_right_comm _ _ (_ / (n ^ (x.rep.length * y.rep.length) - 1))] at hxy0''
            rw[Nat.mul_right_comm _ _ (_ / (n ^ (x.rep.length * y.rep.length) - 1))] at hxy0''
            rw[Nat.mul_assoc x.rep.toNat] at hxy0''
            rw[Nat.mul_assoc y.rep.toNat] at hxy0''
            rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred'] at hxy0''
            rw[←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred'] at hxy0''
            repeat rw[←Nat.mul_assoc]
            exact hxy0''
          }
          · {
            apply Nat.le_pred_of_lt
            have h_lemma:=StrNat.toNat_lt_pow (h:=h) (List.replicate (x.rep.length * y.rep.length) z.rep).flatten
            rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at h_lemma
            simp at h_lemma
            simp[←Nat.mul_assoc]
            exact h_lemma
          }
        }
        · {
          rw[Nat.add_assoc]
          apply Nat.le_add_left_of_le
          rw[Nat.mul_right_comm _ _ (_ / (n ^ (x.rep.length * y.rep.length) - 1))]
          rw[Nat.mul_assoc y.rep.toNat]
          rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
          have hyz0'':n ^ (x.rep.length * y.rep.length * z.rep.length) ≤ StrNat.toNat (h:=h) (List.replicate x.rep.length (List.replicate z.rep.length y.rep).flatten).flatten + StrNat.toNat (h:=h) (List.replicate x.rep.length (List.replicate y.rep.length z.rep).flatten).flatten:=by{
            repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (h:=h) (k:=x.rep.length)]
            simp[Nat.mul_comm z.rep.length y.rep.length]
            rw[←Nat.add_mul]
            apply (Nat.le_trans · (Nat.mul_le_mul_right _ hyz0))
            rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred]
            rw[Nat.le_div_iff_mul_le (by{
              apply Nat.lt_pred_of_succ_lt
              simp[Nat.pow_gt_one_iff]
              apply And.intro (StrNat.n_gt1 h)
              exact Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil z.rep_not_nil)
            })]
            rw[←Nat.mul_assoc, Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
            apply Nat.sub_le_sub_left
            apply Nat.pow_le_pow_right (StrNat.n_pos h)
            rw[Nat.mul_assoc]
            apply Nat.le_mul_of_pos_left
            exact List.length_pos_of_ne_nil x.rep_not_nil
          }
          repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hyz0''
          simp at hyz0''
          repeat rw[Nat.mul_comm z.rep.length y.rep.length] at hyz0''
          repeat rw[←Nat.mul_assoc x.rep.length y.rep.length z.rep.length] at hyz0''
          rw[Nat.mul_right_comm _ _ (_ / (n ^ (y.rep.length * z.rep.length) - 1))] at hyz0''
          rw[Nat.mul_right_comm _ _ (_ / (n ^ (y.rep.length * z.rep.length) - 1))] at hyz0''
          rw[Nat.mul_assoc y.rep.toNat] at hyz0''
          rw[Nat.mul_assoc z.rep.toNat] at hyz0''
          rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel (Nat.mul_assoc _ _ _ ▸ Nat.pow_pred_dvd_pow_mul_pred)] at hyz0''
          rw[←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel (Nat.mul_assoc _ _ _ ▸ Nat.pow_pred_dvd_pow_mul_pred)] at hyz0''
          exact hyz0''
        }
      }
    }
    | inr hxy0 => {
      simp[Nat.not_lt_of_ge hxy0]
      cases lt_or_ge (StrNat.toNat (List.replicate (List.length z.rep) y.rep).flatten + StrNat.toNat (List.replicate (List.length y.rep) z.rep).flatten) (n ^ (List.length y.rep * List.length z.rep)) with
      | inl hyz0 => {
        simp[hyz0]
        rw[h_digit2]
        simp[apply_ite Fin.val]
        have hxy0':n ^ (x.rep.length * y.rep.length * z.rep.length) ≤ StrNat.toNat (h:=h) (List.replicate z.rep.length (List.replicate y.rep.length x.rep).flatten).flatten + StrNat.toNat (h:=h) (List.replicate z.rep.length (List.replicate x.rep.length y.rep).flatten).flatten:=by{
          repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=z.rep.length)]
          simp[Nat.mul_comm y.rep.length]
          rw[←Nat.add_mul, ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred]
          apply (Nat.le_div_iff_mul_le (by{
            apply Nat.lt_pred_of_succ_lt
            simp[Nat.pow_gt_one_iff, StrNat.n_gt1 h]
            exact Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil)
          })).mpr
          apply (Nat.le_trans · (Nat.mul_le_mul_right _ hxy0))
          rw[Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one]
          rw[Nat.mul_comm z.rep.length (x.rep.length * y.rep.length)]
          rw[Nat.mul_comm (n ^ _)]
          apply Nat.sub_le_sub_left
          apply Nat.pow_le_pow_right (StrNat.n_pos h)
          exact Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil z.rep_not_nil)
        }
        have hyz0':n ^ (x.rep.length * y.rep.length * z.rep.length) > StrNat.toNat (h:=h) (List.replicate x.rep.length (List.replicate z.rep.length y.rep).flatten).flatten + StrNat.toNat (h:=h) (List.replicate x.rep.length (List.replicate y.rep.length z.rep).flatten).flatten:=by{
          repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=x.rep.length)]
          simp[Nat.mul_comm z.rep.length]
          rw[←Nat.add_mul]
          apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hyz0))
          simp
          rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred]
          rw[←Nat.mul_assoc]
          apply Nat.pred_lt_self
          exact Nat.pow_pos (StrNat.n_pos h)
        }
        have hxy0'':(StrNat.toNat (h:=h) (List.replicate y.rep.length x.rep).flatten + StrNat.toNat (h:=h) (List.replicate x.rep.length y.rep).flatten + 1) % n ^ (List.length x.rep * List.length y.rep) = StrNat.toNat (h:=h) (List.replicate y.rep.length x.rep).flatten + StrNat.toNat (h:=h) (List.replicate x.rep.length y.rep).flatten + 1 - n ^ (List.length x.rep * List.length y.rep):=by{
          apply Nat.eq_sub_of_add_eq
          apply (Eq.trans · (Nat.mod_add_div _ (n ^ (x.rep.length * y.rep.length))))
          simp
          symm
          rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (StrNat.n_pos h)))]
          apply Nat.div_eq_one_of_le_and_lt_two (Nat.le_succ_of_le hxy0)
          apply Nat.succ_lt_of_lt_pred
          rw[←Nat.mod_eq_of_lt (StrNat.toNat_lt_pow (h:=h) (List.replicate y.rep.length x.rep).flatten), ←Nat.mod_eq_of_lt (StrNat.toNat_lt_pow (h:=h) (List.replicate x.rep.length y.rep).flatten)]
          simp[Nat.mul_comm y.rep.length]
          apply Nat.mod_add_mod_lt_mul_two_pred
          exact Nat.pow_pos (StrNat.n_pos h)
        }
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hxy0'
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hyz0'
        simp at hxy0' hyz0'
        repeat rw[Nat.mul_comm y.rep.length x.rep.length] at hxy0'
        repeat rw[Nat.mul_comm z.rep.length (x.rep.length * y.rep.length)] at hxy0'
        repeat rw[Nat.mul_comm z.rep.length y.rep.length] at hyz0'
        repeat rw[←Nat.mul_assoc x.rep.length y.rep.length z.rep.length] at hyz0'
        rw[Nat.mul_right_comm x.rep.toNat, Nat.mul_assoc x.rep.toNat, ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred'] at hxy0'
        rw[Nat.mul_right_comm y.rep.toNat, Nat.mul_assoc y.rep.toNat, ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred'] at hxy0'
        rw[Nat.mul_right_comm y.rep.toNat, Nat.mul_assoc y.rep.toNat, ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.mul_assoc x.rep.length, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred, ←Nat.mul_assoc x.rep.length] at hyz0'
        rw[Nat.mul_right_comm z.rep.toNat, Nat.mul_assoc z.rep.toNat, ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.mul_assoc x.rep.length, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred, ←Nat.mul_assoc x.rep.length] at hyz0'
        apply And.intro
        · {
          rw[hxy0'', ←Nat.sub_sub_right _ (Nat.pow_pos (StrNat.n_pos h))]
          rw[Nat.sub_mul (m:=_ - 1)]
          simp[Nat.add_mul]
          repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
          simp
          rw[Nat.mul_comm y.rep.length x.rep.length]
          rw[Nat.mul_comm z.rep.length (x.rep.length * y.rep.length)]
          rw[Nat.mul_right_comm x.rep.toNat, Nat.mul_assoc x.rep.toNat, ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
          rw[Nat.mul_right_comm y.rep.toNat, Nat.mul_assoc y.rep.toNat, ←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
          rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred']
          rw[←Nat.sub_add_comm]
          · {
            apply (Nat.sub_lt_iff_lt_add (by{
              apply Nat.le_add_right_of_le
              apply Nat.le_trans (Nat.pred_le _)
              exact hxy0'
            })).mpr
            rw[Nat.add_assoc, Nat.add_comm]
            apply Nat.add_lt_add_of_lt_of_le hyz0'
            apply Nat.le_pred_of_lt
            have h_lemma:=StrNat.toNat_lt_pow (h:=h) (List.replicate (y.rep.length * z.rep.length) x.rep).flatten
            rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at h_lemma
            simp at h_lemma
            rw[Nat.mul_comm (y.rep.length * z.rep.length) x.rep.length, ←Nat.mul_assoc x.rep.length] at h_lemma
            exact h_lemma
          }
          · exact Nat.le_trans (Nat.pred_le _) hxy0'
        }
        · {
          rw[Nat.mod_eq_of_lt hyz0]
          rw[Nat.add_mul, ←Nat.add_assoc]
          apply Nat.le_add_right_of_le
          repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
          simp
          rw[Nat.mul_comm (y.rep.length * z.rep.length) x.rep.length, ←Nat.mul_assoc x.rep.length y.rep.length z.rep.length, Nat.mul_comm z.rep.length y.rep.length]
          rw[Nat.mul_right_comm y.rep.toNat, Nat.mul_assoc y.rep.toNat, Nat.mul_assoc x.rep.length, ←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred, ←Nat.mul_assoc x.rep.length]
          exact hxy0'
        }
      }
      | inr hyz0 => {
        simp[Nat.not_lt_of_ge hyz0, apply_ite Fin.val]
        apply ite_iff
        rw[←propext_iff]
        apply congrArg (· < _)
        have hxy0':(StrNat.toNat (h:=h) (List.replicate (List.length y.rep) x.rep).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x.rep) y.rep).flatten + 1) % n ^ (List.length x.rep * List.length y.rep) = StrNat.toNat (h:=h) (List.replicate (List.length y.rep) x.rep).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x.rep) y.rep).flatten + 1 - n ^ (List.length x.rep * List.length y.rep):=by{
          apply Nat.eq_sub_of_add_eq
          apply (Eq.trans · (Nat.mod_add_div _ (n ^ (List.length x.rep * List.length y.rep))))
          simp
          symm
          rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (StrNat.n_pos h)))]
          apply Nat.div_eq_one_of_le_and_lt_two (Nat.le_succ_of_le hxy0)
          apply Nat.succ_lt_of_lt_pred
          rw[←Nat.mod_eq_of_lt (StrNat.toNat_lt_pow (h:=h) (List.replicate y.rep.length x.rep).flatten), ←Nat.mod_eq_of_lt (StrNat.toNat_lt_pow (h:=h) (List.replicate x.rep.length y.rep).flatten)]
          simp[Nat.mul_comm y.rep.length]
          apply Nat.mod_add_mod_lt_mul_two_pred
          apply Nat.pow_pos (StrNat.n_pos h)
        }
        have hyz0':(StrNat.toNat (h:=h) (List.replicate (List.length z.rep) y.rep).flatten + StrNat.toNat (h:=h) (List.replicate (List.length y.rep) z.rep).flatten + 1) % n ^ (List.length y.rep * List.length z.rep) = StrNat.toNat (h:=h) (List.replicate (List.length z.rep) y.rep).flatten + StrNat.toNat (h:=h) (List.replicate (List.length y.rep) z.rep).flatten + 1 - n ^ (List.length y.rep * List.length z.rep):=by{
          apply Nat.eq_sub_of_add_eq
          apply (Eq.trans · (Nat.mod_add_div _ (n ^ (List.length y.rep * List.length z.rep))))
          simp
          symm
          rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (StrNat.n_pos h)))]
          apply Nat.div_eq_one_of_le_and_lt_two (Nat.le_succ_of_le hyz0)
          apply Nat.succ_lt_of_lt_pred
          rw[←Nat.mod_eq_of_lt (StrNat.toNat_lt_pow (h:=h) (List.replicate z.rep.length y.rep).flatten), ←Nat.mod_eq_of_lt (StrNat.toNat_lt_pow (h:=h) (List.replicate y.rep.length z.rep).flatten)]
          simp[Nat.mul_comm y.rep.length]
          apply Nat.mod_add_mod_lt_mul_two_pred
          apply Nat.pow_pos (StrNat.n_pos h)
        }
        rw[hxy0', hyz0']
        simp[Nat.sub_mul, Nat.add_mul]
        rw[Nat.add_comm]
        rw[←Nat.add_sub_assoc (by{
          rw[←Nat.add_mul]
          apply Nat.le_add_right_of_le
          apply Nat.mul_le_mul_right
          exact hxy0
        })]
        rw[←Nat.add_sub_assoc (by{
          rw[←Nat.add_mul]
          apply Nat.le_add_right_of_le
          apply Nat.mul_le_mul_right
          exact hyz0
        })]
        repeat rw[←Nat.add_assoc]
        rw[←Nat.sub_sub_right _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (StrNat.n_pos h)))]
        rw[←Nat.pred_mul]
        simp
        rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred]
        rw[←Nat.sub_sub_right _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (StrNat.n_pos h)))]
        rw[←Nat.pred_mul]
        simp
        rw[Nat.mul_div_cancel' Nat.pow_pred_dvd_pow_mul_pred]
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
        repeat rw[List.length_flatten_replicate]
        repeat rw[Nat.mul_comm y.rep.length x.rep.length]
        repeat rw[Nat.mul_comm z.rep.length y.rep.length]
        repeat rw[Nat.mul_comm (y.rep.length * z.rep.length) x.rep.length]
        repeat rw[Nat.mul_comm z.rep.length (x.rep.length * y.rep.length)]
        repeat rw[←Nat.mul_assoc x.rep.length y.rep.length z.rep.length]
        apply congrArg (· - _)
        rw[Nat.add_comm (z.rep.toNat * _), Nat.add_right_comm]
        apply congrArg₂ (· + ·)
        · {
          apply congrArg₂ (· + ·)
          · {
            rw[Nat.mul_right_comm x.rep.toNat, Nat.mul_assoc x.rep.toNat]
            rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
          }
          · {
            rw[Nat.mul_right_comm y.rep.toNat, Nat.mul_assoc y.rep.toNat]
            rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred']
            rw[Nat.mul_right_comm y.rep.toNat, Nat.mul_assoc y.rep.toNat]
            rw[Nat.mul_assoc x.rep.length]
            rw[←Nat.mul_div_assoc (_ / _) Nat.pow_pred_dvd_pow_mul_pred', Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
          }
        }
        · {
          rw[Nat.mul_right_comm z.rep.toNat, Nat.mul_assoc z.rep.toNat]
          repeat rw[Nat.mul_assoc x.rep.length]
          symm
          rw[←Nat.mul_div_assoc _ Nat.pow_pred_dvd_pow_mul_pred, Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
        }
      }
    }
  }
  · {
    apply StrNat.eq_of_toNat_length_eq
    · {
      have ih:=StrNat.add'_cycle3_assoc x.rep_not_nil y.rep_not_nil z.rep_not_nil
      simp at ih
      simp
      exact ih
    }
    · exact StrNat.add'_cycle3_lengtheq
  }
}

theorem rotateLeftTo_def{x:CycDec n h}{t:ℤ}:x.rotateLeftTo t = x.rotateLeft (x.exp - t).toNat:=rfl
theorem add_rotateLeft_comm_of_exp_eq{x y:CycDec n h}{k:ℕ}(hxy:x.exp = y.exp):(x.rotateLeft k).add (y.rotateLeft k) = (x.add y).rotateLeft k:=by{
  induction k with
  | zero => simp
  | succ k' ih => {
    simp[Nat.add_comm _ 1]
    rw[rotateLeft_add, rotateLeft_add, rotateLeft_add]
    rw[add_rotateLeft_one_comm_of_exp_eq (by{simp; exact hxy})]
    rw[ih]
  }
}

theorem add_assoc{x y z:CycDec n h}:(x.add y).add z = x.add (y.add z):=by{
  have hxy:x.add y = (x.rotateLeftTo (min x.exp y.exp)).add (y.rotateLeftTo (min x.exp y.exp)):=add_eq_rotateLeftTo_min_add
  have hyz:y.add z = (y.rotateLeftTo (min y.exp z.exp)).add (z.rotateLeftTo (min y.exp z.exp)):=add_eq_rotateLeftTo_min_add
  have hxy':x.add y = (x.add y).rotateLeftTo (min x.exp y.exp):=by{
    have hxy':=add_exp (x:=x) (y:=y)
    rw[←hxy', rotateLeftTo_self]
  }
  have hyz':y.add z = (y.add z).rotateLeftTo (min y.exp z.exp):=by{
    have hyz':=add_exp (x:=y) (y:=z)
    rw[←hyz', rotateLeftTo_self]
  }
  have hxyz:(x.add y).add z = (((x.rotateLeftTo (min (min x.exp y.exp) z.exp)).add (y.rotateLeftTo (min (min x.exp y.exp) z.exp))).add (z.rotateLeftTo (min (min x.exp y.exp) z.exp))):=by{
    rw[add_eq_rotateLeftTo_min_add]
    rw[add_exp]
    apply congrArg (add · (z.rotateLeftTo _))
    repeat rw[←rotateLeftTo_rotateLeftTo (m:=z.exp)]
    repeat rw[rotateLeftTo_def (t:=z.exp)]
    simp
    rw[add_rotateLeft_comm_of_exp_eq (by{simp})]
    apply congrArg
    rw[←hxy', ←hxy]
  }
  have hxyz':x.add (y.add z) = (x.rotateLeftTo (min x.exp (min y.exp z.exp))).add ((y.rotateLeftTo (min x.exp (min y.exp z.exp))).add (z.rotateLeftTo (min x.exp (min y.exp z.exp)))):=by{
    rw[add_eq_rotateLeftTo_min_add]
    rw[add_exp]
    apply congrArg
    repeat rw[min_comm x.exp]
    repeat rw[←rotateLeftTo_rotateLeftTo (m:=x.exp)]
    repeat rw[rotateLeftTo_def (t:=x.exp)]
    simp
    rw[add_rotateLeft_comm_of_exp_eq (by{simp})]
    apply congrArg
    rw[←hyz', ←hyz]
  }
  rw[hxyz, hxyz']
  repeat rw[←min_assoc]
  apply add_assoc_of_eq_exp
  · simp
  · simp
}
end CycDec
