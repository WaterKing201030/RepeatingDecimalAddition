import Ct4mathlib.Infdec.CycRatEq
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Order.Ring.Rat

open Function

set_option linter.style.commandStart false
set_option linter.style.longLine false
set_option linter.style.show false

namespace StrNat

variable {n:Nat}
variable {h:n ≥ 2}

theorem le_addCarry_length{x:StrNat n h}{c:Digit 2}:x.length ≤ (addCarry x c).length:=by{
  match x with
  | [] => simp
  | _::_ => simp; apply le_addCarry_length
}

theorem le_add'_length{x y:StrNat n h}{c:Digit 2}:max x.length y.length ≤ (add' x y c).length:=by{
  match x, y with
  | [], _ => simp; apply le_addCarry_length
  | _::_, [] => simp; apply le_addCarry_length
  | a::x', b::y' => {
    simp
    have ih:=le_add'_length (x:=x') (y:=y') (c:=a.half_add_carry b c)
    simp at ih
    exact ih
  }
}

theorem le_add_length{x y:StrNat n h}:max x.length y.length ≤ (add x y).length:=by{
  unfold add
  apply le_add'_length
}

@[simp] theorem take_toNat{x:StrNat n h}{k:ℕ}:(toNat (h:=h) (x.take k)) = x.toNat % n ^ k:=by{
  match x, k with
  | [], _ | _, 0 => simp[Nat.mod_one]
  | a::x', k' + 1 => {
    simp
    rw[Nat.add_mod]
    have h1:a.val % n ^ (k' + 1) = a.val:=by{
      apply Nat.mod_eq_of_lt
      apply Nat.lt_of_lt_of_le a.is_lt
      simp[Nat.pow_succ]
      apply Nat.le_mul_of_pos_left
      apply Nat.pow_pos
      exact n_pos h
    }
    rw[h1]
    nth_rw 1 [Nat.pow_succ]
    rw[Nat.mul_comm (n ^ k')]
    rw[Nat.mul_mod_mul_left]
    rw[←take_toNat (x:=x') (k:=k')]
    symm
    apply Nat.mod_eq_of_lt
    have h2:toNat (h:=h) (x'.take k') ≤ n ^ k' - 1:=by{
      apply Nat.le_pred_of_lt
      simp
      have h2:=toNat_lt_pow (h:=h) (x:=x'.take k')
      simp at h2
      apply Nat.lt_of_lt_of_le h2
      apply Nat.pow_le_pow_right
      · exact n_pos h
      · simp
    }
    have h2':=Nat.mul_le_mul_left n h2
    have h2'':=Nat.add_le_add_right h2' a.val
    apply Nat.lt_of_le_of_lt h2''
    rw[Nat.mul_sub]
    simp
    rw[Nat.pow_succ]
    rw[←Nat.sub_add_comm]
    · {
      rw[Nat.sub_lt_iff_lt_add]
      · {
        rw[Nat.mul_comm]
        apply Nat.add_lt_add_left
        exact a.is_lt
      }
      · apply Nat.le_add_right_of_le; apply Nat.le_mul_of_pos_right; apply Nat.pow_pos; exact n_pos h
    }
    · apply Nat.le_mul_of_pos_right; apply Nat.pow_pos; exact n_pos h
  }
}

end StrNat

namespace CycDec

variable {n:Nat}
variable {h:n ≥ 2}

def add(x y:CycDec n h):CycDec n h:=
  let e':=min x.exp y.exp
  let x':=x.rotateLeftTo e'
  let y':=y.rotateLeftTo e'
  let x'':CycDec n h:=⟨x'.pre,(List.replicate y'.rep.length x'.rep).flatten,x'.exp,by{
    simp
    rw[List.replicate_flatten_eq_nil_iff]
    simp[x'.rep_not_nil]
    simp[y'.rep_not_nil]
  }⟩
  let y'':CycDec n h:=⟨y'.pre,(List.replicate x'.rep.length y'.rep).flatten,y'.exp,by{
    simp
    rw[List.replicate_flatten_eq_nil_iff]
    simp[x'.rep_not_nil]
    simp[y'.rep_not_nil]
  }⟩
  let result:=StrNat.add x''.rep y''.rep
  let carry:Digit 2:=if result.toNat < n ^ (x'.rep.length * y'.rep.length) then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩
  ⟨StrNat.add' x''.pre y''.pre carry, (StrNat.add' x''.rep y''.rep carry).take (x'.rep.length * y'.rep.length), x''.exp, by{
    apply List.ne_nil_of_length_pos
    simp
    apply And.intro
    · {
      apply Nat.mul_pos
      · apply List.length_pos_of_ne_nil; exact x'.rep_not_nil
      · apply List.length_pos_of_ne_nil; exact y'.rep_not_nil
    }
    · {
      apply (Nat.lt_of_lt_of_le · StrNat.le_add'_length)
      simp
      apply Or.inl
      apply List.length_pos_of_ne_nil; exact x''.rep_not_nil
    }
  }⟩

theorem add_toRat{x y:CycDec n h}:(add x y).toRat = x.toRat + y.toRat:=by{
  let e':=min x.exp y.exp
  let x':=x.rotateLeftTo e'
  let y':=y.rotateLeftTo e'
  let x'':CycDec n h:=⟨x'.pre,(List.replicate y'.rep.length x'.rep).flatten,x'.exp,by{
    simp
    rw[List.replicate_flatten_eq_nil_iff]
    simp[x'.rep_not_nil]
    simp[y'.rep_not_nil]
  }⟩
  let y'':CycDec n h:=⟨y'.pre,(List.replicate x'.rep.length y'.rep).flatten,y'.exp,by{
    simp
    rw[List.replicate_flatten_eq_nil_iff]
    simp[x'.rep_not_nil]
    simp[y'.rep_not_nil]
  }⟩
  have hxx:x.toRat = x'.toRat:=Eq.symm (rotateLeft_toRat _ _)
  have hyy:y.toRat = y'.toRat:=Eq.symm (rotateLeft_toRat _ _)
  have hxx':x'.toRat = x''.toRat:=by{
    unfold x''
    simp[toRat]
    apply Or.inl
    simp[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
    have hxy'_lemma{k:ℕ}(hk:k > 0):(n : ℚ) ^ k - 1 = (n ^ k - 1:ℕ):=by{
      rw[Nat.cast_sub]
      · simp
      · apply Nat.succ_le_of_lt; apply Nat.pow_pos; exact StrNat.n_pos h
    }
    rw[div_eq_div_iff]
    · {
      repeat rw[mul_assoc]
      apply congrArg
      rw[hxy'_lemma]
      · {
        rw[hxy'_lemma]
        · {
          rw[Rat.natCast_mul]
          rw[Rat.natCast_eq]
          rw[Nat.div_mul_cancel]
          apply Nat.pow_pred_dvd_pow_mul_pred
        }
        · exact List.length_pos_of_ne_nil x'.rep_not_nil
      }
      · apply Nat.mul_pos; exact List.length_pos_of_ne_nil y'.rep_not_nil; exact List.length_pos_of_ne_nil x'.rep_not_nil
    }
    · {
      rw[hxy'_lemma]
      · simp; apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; exact ⟨StrNat.n_gt1 h, List.length_pos_of_ne_nil x'.rep_not_nil⟩
      · exact List.length_pos_of_ne_nil x'.rep_not_nil
    }
    · {
      rw[hxy'_lemma]
      · simp; apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; apply And.intro (StrNat.n_gt1 h); apply Nat.mul_pos; exact List.length_pos_of_ne_nil y'.rep_not_nil; exact List.length_pos_of_ne_nil x'.rep_not_nil
      · apply Nat.mul_pos; exact List.length_pos_of_ne_nil y'.rep_not_nil; exact List.length_pos_of_ne_nil x'.rep_not_nil
    }
  }
  have hyy':y'.toRat = y''.toRat:=by{
    unfold y''
    simp[toRat]
    apply Or.inl
    simp[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
    have hxy'_lemma{k:ℕ}(hk:k > 0):(n : ℚ) ^ k - 1 = (n ^ k - 1:ℕ):=by{
      rw[Nat.cast_sub]
      · simp
      · apply Nat.succ_le_of_lt; apply Nat.pow_pos; exact StrNat.n_pos h
    }
    rw[div_eq_div_iff]
    · {
      repeat rw[mul_assoc]
      apply congrArg
      rw[hxy'_lemma]
      · {
        rw[hxy'_lemma]
        · {
          rw[Rat.natCast_mul]
          rw[Rat.natCast_eq]
          rw[Nat.div_mul_cancel]
          apply Nat.pow_pred_dvd_pow_mul_pred
        }
        · exact List.length_pos_of_ne_nil y'.rep_not_nil
      }
      · apply Nat.mul_pos; exact List.length_pos_of_ne_nil x'.rep_not_nil; exact List.length_pos_of_ne_nil y'.rep_not_nil
    }
    · {
      rw[hxy'_lemma]
      · simp; apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; exact ⟨StrNat.n_gt1 h, List.length_pos_of_ne_nil y'.rep_not_nil⟩
      · exact List.length_pos_of_ne_nil y'.rep_not_nil
    }
    · {
      rw[hxy'_lemma]
      · simp; apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; apply And.intro (StrNat.n_gt1 h); apply Nat.mul_pos; exact List.length_pos_of_ne_nil x'.rep_not_nil; exact List.length_pos_of_ne_nil y'.rep_not_nil
      · apply Nat.mul_pos; exact List.length_pos_of_ne_nil x'.rep_not_nil; exact List.length_pos_of_ne_nil y'.rep_not_nil
    }
  }
  have hxy:x.add y = x'.add y':=by{
    unfold add x' y' e'
    simp
  }
  rw[hxx, hyy, hxx', hyy', hxy]
  unfold add x'' y''
  have hxy':x'.exp = y'.exp:=by{
    unfold x' y' e'
    simp
  }
  simp[toRat, hxy']
  simp[←hxy']
  have hcl{c:Digit 2}:x'.rep.length * y'.rep.length ≤ (StrNat.add' (List.replicate (List.length y'.rep) x'.rep).flatten (List.replicate (List.length x'.rep) y'.rep).flatten c).length:=by{
    have h1:=StrNat.le_add'_length (h:=h) (x:=(List.replicate (List.length y'.rep) x'.rep).flatten) (y:=(List.replicate (List.length x'.rep) y'.rep).flatten) (c:=c)
    simp at h1
    exact h1.right
  }
  simp[hcl]
  have hxy'_lemma{k:ℕ}(hk:k > 0):(n : ℚ) ^ k - 1 = (n ^ k - 1:ℕ):=by{
    rw[Nat.cast_sub]
    · simp
    · apply Nat.succ_le_of_lt; apply Nat.pow_pos; exact StrNat.n_pos h
  }
  have hxy'_lemma'{k:ℕ}(hk:k > 0):(n : ℚ) ^ k - 1 ≠ 0:=by{
    rw[hxy'_lemma hk]
    simp
    apply Nat.ne_zero_iff_zero_lt.mpr
    apply Nat.lt_pred_of_succ_lt
    simp[Nat.pow_gt_one_iff]
    exact ⟨StrNat.n_gt1 h, hk⟩
  }
  cases lt_or_ge (StrNat.toNat (List.replicate (List.length y'.rep) x'.rep).flatten + StrNat.toNat (List.replicate (List.length x'.rep) y'.rep).flatten) (n ^ (x'.rep.length * y'.rep.length)) with
  | inl hxy'' => {
    simp[hxy'']
    repeat rw[add_mul]
    repeat rw[add_assoc]
    simp
    rw[add_left_comm _ (y'.pre.toNat * (n:ℚ) ^ x'.exp)]
    simp
    nth_rw 1 [←one_mul ((n:ℚ) ^ x'.exp)]
    repeat rw[←add_mul]
    simp
    apply Or.inl
    apply mul_right_cancel₀ (b:=((n:ℚ) ^ (List.length y'.rep * List.length x'.rep) - 1))
    · apply hxy'_lemma'; apply Nat.mul_pos; exact List.length_pos_of_ne_nil y'.rep_not_nil; exact List.length_pos_of_ne_nil x'.rep_not_nil
    · {
      simp[add_mul]
      repeat rw[mul_comm x'.rep.length y'.rep.length]
      simp[div_mul_cancel₀ _ (by{apply hxy'_lemma'; apply Nat.mul_pos; exact List.length_pos_of_ne_nil y'.rep_not_nil; exact List.length_pos_of_ne_nil x'.rep_not_nil}:((n:ℚ) ^ (List.length y'.rep * List.length x'.rep) - 1) ≠ 0)]
      repeat rw[Rat.natCast_pow_pred (StrNat.n_pos h)]
      repeat rw[Rat.natCast_add]
      rw[Rat.natCast_eq]
      apply (Eq.trans · (Nat.div_add_mod (StrNat.toNat (List.replicate (List.length y'.rep) x'.rep).flatten + StrNat.toNat (List.replicate (List.length x'.rep) y'.rep).flatten) (n ^ (List.length y'.rep * List.length x'.rep))))
      simp
      apply Or.inr
      rw[Nat.mul_comm y'.rep.length]
      exact hxy''
    }
  }
  | inr hxy'' => {
    simp[not_lt_of_ge hxy'']
    repeat rw[add_mul]
    repeat rw[add_assoc]
    simp
    rw[add_left_comm _ (y'.pre.toNat * (n:ℚ) ^ x'.exp)]
    simp
    nth_rw 1 [←one_mul ((n:ℚ) ^ x'.exp)]
    repeat rw[←add_mul]
    simp
    apply Or.inl
    apply mul_right_cancel₀ (b:=((n:ℚ) ^ (List.length y'.rep * List.length x'.rep) - 1))
    · apply hxy'_lemma'; apply Nat.mul_pos; exact List.length_pos_of_ne_nil y'.rep_not_nil; exact List.length_pos_of_ne_nil x'.rep_not_nil
    · {
      simp[add_mul]
      repeat rw[mul_comm x'.rep.length y'.rep.length]
      simp[div_mul_cancel₀ _ (by{apply hxy'_lemma'; apply Nat.mul_pos; exact List.length_pos_of_ne_nil y'.rep_not_nil; exact List.length_pos_of_ne_nil x'.rep_not_nil}:((n:ℚ) ^ (List.length y'.rep * List.length x'.rep) - 1) ≠ 0)]
      repeat rw[Rat.natCast_pow_pred (StrNat.n_pos h)]
      repeat rw[Rat.natCast_add]
      rw[Rat.natCast_eq]
      apply Nat.succ_injective
      apply (Eq.trans · (Nat.div_add_mod (StrNat.toNat (List.replicate (List.length y'.rep) x'.rep).flatten + StrNat.toNat (List.replicate (List.length x'.rep) y'.rep).flatten + 1) (n ^ (List.length y'.rep * List.length x'.rep))))
      simp
      rw[Nat.add_right_comm]
      apply congrArg (· + _)
      rw[Nat.sub_add_cancel (Nat.pow_pos (StrNat.n_pos h))]
      symm
      rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (StrNat.n_pos h)))]
      apply le_antisymm
      · {
        apply Nat.le_of_lt_succ
        apply Nat.div_lt_of_lt_mul
        rw[Nat.mul_two]
        have h1:StrNat.toNat (h:=h) (List.replicate (List.length y'.rep) x'.rep).flatten ≤ n ^ (List.length y'.rep * List.length x'.rep) - 1:=by{
          apply Nat.le_pred_of_lt
          have ih:=StrNat.toNat_lt_pow (h:=h) (x:=(List.replicate (List.length y'.rep) x'.rep).flatten)
          simp at ih
          simp[ih]
        }
        have h2:StrNat.toNat (h:=h) (List.replicate (List.length x'.rep) y'.rep).flatten ≤ n ^ (List.length y'.rep * List.length x'.rep) - 1:=by{
          apply Nat.le_pred_of_lt
          have ih:=StrNat.toNat_lt_pow (h:=h) (x:=(List.replicate (List.length x'.rep) y'.rep).flatten)
          simp at ih
          simp[Nat.mul_comm,ih]
        }
        have h3:=Nat.add_le_add h1 h2
        have h4:=Nat.add_le_add_right h3 1
        apply Nat.lt_of_le_of_lt h4
        rw[←Nat.sub_add_comm (Nat.pow_pos (StrNat.n_pos h))]
        rw[Nat.sub_add_cancel]
        · {
          apply Nat.add_lt_add_left
          apply Nat.pred_lt_self
          simp
          apply Nat.pow_pos (StrNat.n_pos h)
        }
        · apply Nat.le_add_left_of_le; apply Nat.succ_le_of_lt; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; apply And.intro (StrNat.n_gt1 h); apply Nat.mul_pos; exact List.length_pos_of_ne_nil y'.rep_not_nil; exact List.length_pos_of_ne_nil x'.rep_not_nil
      }
      · {
        rw[Nat.le_div_iff_mul_le]
        · {
          simp
          nth_rw 1 [Nat.mul_comm y'.rep.length x'.rep.length]
          apply Nat.le_trans hxy''
          simp
        }
        · apply Nat.pow_pos (StrNat.n_pos h)
      }
    }
  }
}

theorem add_realEq_congr{x₁ y₁ x₂ y₂:CycDec n h}(hx:x₁.realEq x₂)(hy:y₁.realEq y₂):(add x₁ y₁).realEq (add x₂ y₂):=by{
  simp[realEq_iff_toRatEq] at *
  simp[add_toRat]
  simp[hx, hy]
}

theorem add_cycEq_congr_of_exp_eq{x₁ y₁ x₂ y₂:CycDec n h}(hx:x₁.cycEq x₂)(hy:y₁.cycEq y₂)(h1e:x₁.exp = y₁.exp)(h2e:x₂.exp = y₂.exp)(hxe:x₁.exp = x₂.exp):(add x₁ y₁).cycEq (add x₂ y₂):=by{
  unfold cycEq at hx hy
  have hye:y₁.exp = y₂.exp:=by{rw[←h1e, ←h2e, hxe]}
  simp[hxe] at hx
  simp[←hxe] at hx
  simp[hye] at hy
  simp[←hye] at hy
  unfold add
  simp[h1e, h2e]
  simp[←h1e, ←h2e]
  unfold cycEq
  simp[h1e, h2e]
  simp[hye]
  have hx₁':=StrNat.isCycleOf_iff_replicate_div_flatten ▸ StrNat.isCycleOf_minimalPeriod (x:=x₁.rep)
  have hy₁':=StrNat.isCycleOf_iff_replicate_div_flatten ▸ StrNat.isCycleOf_minimalPeriod (x:=y₁.rep)
  have hx₂':=StrNat.isCycleOf_iff_replicate_div_flatten ▸ StrNat.isCycleOf_minimalPeriod (x:=x₂.rep)
  have hy₂':=StrNat.isCycleOf_iff_replicate_div_flatten ▸ StrNat.isCycleOf_minimalPeriod (x:=y₂.rep)
  let xm:=x₁.rep.minimalPeriod
  let ym:=y₁.rep.minimalPeriod
  have hxm₁:xm = x₁.rep.minimalPeriod:=rfl
  have hym₁:ym = y₁.rep.minimalPeriod:=rfl
  have hxm₂:xm = x₂.rep.minimalPeriod:=hx.right ▸ hxm₁
  have hym₂:ym = y₂.rep.minimalPeriod:=hy.right ▸ hym₁
  rw[←hxm₁] at hx₁'
  rw[←hym₁] at hy₁'
  rw[←hxm₂] at hx₂'
  rw[←hym₂] at hy₂'
  let xk₁:=x₁.rep.length / xm.length
  let xk₂:=x₂.rep.length / xm.length
  let yk₁:=y₁.rep.length / ym.length
  let yk₂:=y₂.rep.length / ym.length
  have hxk₁:xk₁ = x₁.rep.length / xm.length:=rfl
  have hxk₂:xk₂ = x₂.rep.length / xm.length:=rfl
  have hyk₁:yk₁ = y₁.rep.length / ym.length:=rfl
  have hyk₂:yk₂ = y₂.rep.length / ym.length:=rfl
  rw[←hxk₁] at hx₁'
  rw[←hxk₂] at hx₂'
  rw[←hyk₁] at hy₁'
  rw[←hyk₂] at hy₂'
  have hx₁'':=congrArg List.length hx₁'
  have hy₁'':=congrArg List.length hy₁'
  have hx₂'':=congrArg List.length hx₂'
  have hy₂'':=congrArg List.length hy₂'
  have hx₁kp:xk₁ > 0:=by{apply Nat.pos_of_ne_zero; intro hn; simp[hn] at hx₁'; exact x₁.rep_not_nil hx₁'}
  have hy₁kp:yk₁ > 0:=by{apply Nat.pos_of_ne_zero; intro hn; simp[hn] at hy₁'; exact y₁.rep_not_nil hy₁'}
  have hx₂kp:xk₂ > 0:=by{apply Nat.pos_of_ne_zero; intro hn; simp[hn] at hx₂'; exact x₂.rep_not_nil hx₂'}
  have hy₂kp:yk₂ > 0:=by{apply Nat.pos_of_ne_zero; intro hn; simp[hn] at hy₂'; exact y₂.rep_not_nil hy₂'}
  have hxmp:xm.length > 0:=by{apply List.length_pos_of_ne_nil; intro hn; simp[hn] at hxk₁; simp[hxk₁] at hx₁kp}
  have hymp:ym.length > 0:=by{apply List.length_pos_of_ne_nil; intro hn; simp[hn] at hyk₁; simp[hyk₁] at hy₁kp}
  simp at hx₁'' hy₁'' hx₂'' hy₂''
  simp[←hx₁', ←hy₁', ←hx₂', ←hy₂']

  have h_lemma:StrNat.toNat (h:=h) (List.replicate (yk₁ * List.length ym) (List.replicate xk₁ xm).flatten).flatten +
                StrNat.toNat (List.replicate (xk₁ * List.length xm) (List.replicate yk₁ ym).flatten).flatten <
              n ^ (xk₁ * List.length xm * (yk₁ * List.length ym)) ↔ StrNat.toNat (List.replicate (yk₂ * List.length ym) (List.replicate xk₂ xm).flatten).flatten +
                StrNat.toNat (List.replicate (xk₂ * List.length xm) (List.replicate yk₂ ym).flatten).flatten <
              n ^ (xk₂ * List.length xm * (yk₂ * List.length ym)):=by{
    repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
    simp
    repeat rw[Nat.mul_right_comm _ _ (_ / (n ^ (_ * List.length _) - 1))]
    repeat rw[←Nat.mul_div_assoc _ (by{apply Nat.pow_pred_dvd_pow_mul_pred})]
    repeat rw[Nat.div_mul_cancel (n:=n ^ (_ * List.length _) - 1) (by{apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})]

    repeat rw[Nat.mul_comm _ (_ * xm.length)]
    repeat rw[Nat.mul_assoc _ xm.length, Nat.mul_left_comm xm.length]
    repeat rw[←Nat.mul_assoc _ _ (xm.length * ym.length)]
    rw[←Nat.div_mul_cancel (Nat.pow_pred_dvd_pow_mul_pred (n:=n) (k:=xk₁ * yk₁))]
    rw[←Nat.div_mul_cancel (Nat.pow_pred_dvd_pow_mul_pred (n:=n) (k:=xk₂ * yk₂))]
    repeat rw[←Nat.mul_assoc (StrNat.toNat _)]
    repeat rw[Nat.mul_div_assoc (k:=n ^ List.length ym - 1) (n:=n ^ (xm.length * ym.length) - 1) _ (by{apply Nat.pow_pred_dvd_pow_mul_pred})]
    repeat rw[Nat.mul_div_assoc (k:=n ^ List.length xm - 1) (n:=n ^ (xm.length * ym.length) - 1) _ (by{rw[Nat.mul_comm]; apply Nat.pow_pred_dvd_pow_mul_pred})]
    repeat rw[Nat.mul_right_comm (StrNat.toNat _) _ (_ / (n ^ List.length _ - 1))]
    have h1:=StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=ym.length) (x:=xm)
    have h2:=StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred (k:=xm.length) (x:=ym)
    simp at h1 h2
    rw[Nat.mul_comm ym.length xm.length] at h1
    simp[←h1, ←h2]
    repeat rw[←Nat.add_mul]
    let m:=StrNat.toNat (h:=h) (List.replicate ym.length xm).flatten + StrNat.toNat (h:=h) (List.replicate xm.length ym).flatten
    have hm:m = StrNat.toNat (h:=h) (List.replicate ym.length xm).flatten + StrNat.toNat (h:=h) (List.replicate xm.length ym).flatten:=rfl
    have hm':m < n ^ (xm.length * ym.length) + n ^ (xm.length * ym.length) - 1:=by{
      unfold m
      have h1:=Nat.le_pred_of_lt (StrNat.toNat_lt_pow (h:=h) (x:=(List.replicate (List.length ym) xm).flatten))
      have h2:=Nat.le_pred_of_lt (StrNat.toNat_lt_pow (h:=h) (x:=(List.replicate (List.length xm) ym).flatten))
      simp at h1 h2
      have h3:=Nat.add_le_add h1 h2
      rw[←Nat.add_sub_assoc (Nat.pow_pos (StrNat.n_pos h))] at h3
      have h4:=Nat.lt_of_le_pred (Nat.add_pos_right _ (Nat.pow_pos (StrNat.n_pos h))) h3
      simp at h4
      rw[←Nat.sub_add_comm (Nat.pow_pos (StrNat.n_pos h))] at h4
      rw[Nat.mul_comm] at h4
      exact h4
    }
    have h_lemma{m k l:ℕ}(hk:k > 0)(hl:l > 0)(hm:m < n ^ l + n ^ l - 1):m * (n ^ (k * l) - 1) < n ^ (k * l) * (n ^ l - 1) ↔ m < n ^ l:=by{
      cases lt_or_ge m (n ^ l) with
      | inl hm' => {
        have hm'':=Nat.le_pred_of_lt hm'
        simp at hm''
        simp[hm']
        rw[Nat.mul_comm]
        apply Nat.mul_lt_mul_of_lt_of_le
        · apply Nat.pred_lt_self; exact Nat.pow_pos (StrNat.n_pos h)
        · exact hm''
        · apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; exact ⟨StrNat.n_gt1 h, hl⟩
      }
      | inr hm' => {
        simp[Nat.not_lt_of_ge hm']
        rw[←Nat.sub_add_cancel hm']
        simp[Nat.add_mul, Nat.mul_sub]
        rw[Nat.sub_add_cancel hm']
        rw[←Nat.sub_add_comm (by{
          rw[←Nat.add_mul, Nat.sub_add_cancel hm']
          apply Nat.le_mul_of_pos_right
          exact Nat.pow_pos (StrNat.n_pos h)
        })]
        apply Nat.le_sub_of_add_le
        rw[Nat.add_comm _ (n ^ l * n ^ (k * l)), Nat.mul_comm (n ^ (k * l)), Nat.add_assoc]
        apply Nat.add_le_add_left
        nth_rw 1 [←Nat.sub_add_cancel hm']
        apply Nat.add_le_add
        · apply Nat.le_mul_of_pos_right; exact Nat.pow_pos (StrNat.n_pos h)
        · apply Nat.pow_le_pow_right (StrNat.n_pos h); apply Nat.le_mul_of_pos_left _ hk
      }
    }
    simp[←hm]
    rw[←Nat.mul_div_assoc m (by{apply Nat.pow_pred_dvd_pow_mul_pred (x:=xm.length * ym.length)})]
    rw[←Nat.mul_div_assoc m (by{apply Nat.pow_pred_dvd_pow_mul_pred (x:=xm.length * ym.length)})]
    repeat rw[Nat.div_lt_iff_lt_mul (by{
      apply Nat.lt_pred_of_succ_lt
      simp[Nat.pow_gt_one_iff]
      apply And.intro (StrNat.n_gt1 h)
      apply Nat.mul_pos;
      · unfold xm; apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact CycDec.rep_not_nil _
      · unfold ym; apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact CycDec.rep_not_nil _
    })]
    rw[h_lemma (Nat.mul_pos hx₁kp hy₁kp) (Nat.mul_pos hxmp hymp) hm']
    rw[h_lemma (Nat.mul_pos hx₂kp hy₂kp) (Nat.mul_pos hxmp hymp) hm']
  }
  apply And.intro
  · {
    unfold StrNat.natEq
    simp
    unfold StrNat.natEq at hx hy
    simp[hx, hy]
    apply congrArg
    simp[h_lemma]
  }
  · {
    apply StrNat.cycleEq_of_not_nil_ratEq
    · {
      simp
      rw[List.take_eq_nil_iff]
      intro hn
      have hn':=hn.resolve_left (by{
        apply Nat.ne_zero_iff_zero_lt.mpr
        apply Nat.mul_pos
        · apply Nat.mul_pos hx₁kp hxmp
        · apply Nat.mul_pos hy₁kp hymp
      })
      have hn'':=congrArg List.length hn'
      have hn''':=StrNat.le_add'_length (h:=h) (x:=(List.replicate (List.length y₁.rep) x₁.rep).flatten) (y:=(List.replicate (List.length x₁.rep) y₁.rep).flatten) (c:=(if StrNat.toNat (h:=h) (List.replicate (List.length y₁.rep) x₁.rep).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x₁.rep) y₁.rep).flatten < n ^ (List.length x₁.rep * List.length y₁.rep) then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩))
      rw[←hx₁', ←hy₁'] at hn'''
      simp at hn'''
      rw[hn''] at hn'''
      simp at hn'''
      simp[List.ne_nil_of_length_pos hxmp, List.ne_nil_of_length_pos hymp, Nat.ne_zero_of_lt hx₁kp, Nat.ne_zero_of_lt hy₁kp] at hn'''
    }
    · {
      simp
      rw[List.take_eq_nil_iff]
      intro hn
      have hn':=hn.resolve_left (by{
        apply Nat.ne_zero_iff_zero_lt.mpr
        apply Nat.mul_pos
        · apply Nat.mul_pos hx₂kp hxmp
        · apply Nat.mul_pos hy₂kp hymp
      })
      have hn'':=congrArg List.length hn'
      have hn''':=StrNat.le_add'_length (h:=h) (x:=(List.replicate (List.length y₂.rep) x₂.rep).flatten) (y:=(List.replicate (List.length x₂.rep) y₂.rep).flatten) (c:=(if StrNat.toNat (h:=h) (List.replicate (List.length y₂.rep) x₂.rep).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x₂.rep) y₂.rep).flatten < n ^ (List.length x₂.rep * List.length y₂.rep) then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩))
      rw[←hx₂', ←hy₂'] at hn'''
      simp at hn'''
      rw[hn''] at hn'''
      simp at hn'''
      simp[List.ne_nil_of_length_pos hxmp, List.ne_nil_of_length_pos hymp, Nat.ne_zero_of_lt hx₂kp, Nat.ne_zero_of_lt hy₂kp] at hn'''
    }
    · {
      simp
      have h_lemma'{x y:StrNat n h}(hx:x ≠ [])(hy:y ≠ []):x.length * y.length ≤ List.length (StrNat.add' (h:=h) (List.replicate y.length x).flatten (List.replicate x.length y).flatten ((if StrNat.toNat (h:=h) (List.replicate (List.length y) x).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x) y).flatten < n ^ (List.length x * List.length y) then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩))):=by{
        have h_lemma':=StrNat.le_add'_length (h:=h) (x:=(List.replicate y.length x).flatten) (y:=(List.replicate x.length y).flatten) (c:=(if StrNat.toNat (h:=h) (List.replicate (List.length y) x).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x) y).flatten < n ^ (List.length x * List.length y) then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩))
        simp at h_lemma'
        simp
        exact h_lemma'.right
      }
      have h_lemma'_1:=h_lemma' x₁.rep_not_nil y₁.rep_not_nil
      have h_lemma'_2:=h_lemma' x₂.rep_not_nil y₂.rep_not_nil
      rw[←hx₁', ←hy₁'] at h_lemma'_1
      rw[←hx₂', ←hy₂'] at h_lemma'_2
      simp at h_lemma'_1 h_lemma'_2
      simp[h_lemma'_1, h_lemma'_2]
      let m₁:=StrNat.toNat (h:=h) (List.replicate (yk₁ * List.length ym) (List.replicate xk₁ xm).flatten).flatten + StrNat.toNat (h:=h) (List.replicate (xk₁ * List.length xm) (List.replicate yk₁ ym).flatten).flatten
      let m₂:=StrNat.toNat (h:=h) (List.replicate (yk₂ * List.length ym) (List.replicate xk₂ xm).flatten).flatten + StrNat.toNat (h:=h) (List.replicate (xk₂ * List.length xm) (List.replicate yk₂ ym).flatten).flatten
      have hm₁:m₁ = StrNat.toNat (h:=h) (List.replicate (yk₁ * List.length ym) (List.replicate xk₁ xm).flatten).flatten + StrNat.toNat (h:=h) (List.replicate (xk₁ * List.length xm) (List.replicate yk₁ ym).flatten).flatten:=rfl
      have hm₂:m₂ = StrNat.toNat (h:=h) (List.replicate (yk₂ * List.length ym) (List.replicate xk₂ xm).flatten).flatten + StrNat.toNat (h:=h) (List.replicate (xk₂ * List.length xm) (List.replicate yk₂ ym).flatten).flatten:=rfl
      simp[←hm₁, ←hm₂]
      cases lt_or_ge m₁ (n ^ (xk₁ * xm.length * (yk₁ * ym.length))) with
      | inl hmt₁ => {
        have hmt₂:m₂ < n ^ (xk₂ * xm.length * (yk₂ * ym.length)):=by{unfold m₂; rw[←h_lemma]; exact hmt₁}
        simp[hmt₁, hmt₂]
        unfold m₁ m₂
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
        simp
        repeat rw[Nat.mul_right_comm _ (_ / (n ^ List.length _ - 1))]
        repeat rw[←Nat.mul_div_assoc _ (by{apply Nat.pow_pred_dvd_pow_mul_pred})]
        repeat rw[Nat.div_mul_cancel (n:=n ^ (_ * List.length _) - 1) (by{apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})]
        repeat rw[Nat.mul_comm _ (_ * xm.length)]
        repeat rw[Nat.mul_assoc _ xm.length, Nat.mul_left_comm xm.length]
        repeat rw[←Nat.mul_assoc _ _ (xm.length * ym.length)]
        unfold m₁ at hmt₁
        unfold m₂ at hmt₂
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hmt₁ hmt₂
        simp at hmt₁ hmt₂
        repeat rw[Nat.mul_right_comm _ (_ / (n ^ List.length _ - 1))] at hmt₁ hmt₂
        repeat rw[←Nat.mul_div_assoc _ (by{apply Nat.pow_pred_dvd_pow_mul_pred})] at hmt₁ hmt₂
        repeat rw[Nat.div_mul_cancel (n:=n ^ (_ * List.length _) - 1) (by{apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})] at hmt₁ hmt₂
        repeat rw[Nat.mul_comm _ (_ * xm.length)] at hmt₁ hmt₂
        repeat rw[Nat.mul_assoc _ xm.length, Nat.mul_left_comm xm.length] at hmt₁ hmt₂
        repeat rw[←Nat.mul_assoc _ _ (xm.length * ym.length)] at hmt₁ hmt₂
        rw[Nat.mod_eq_of_lt hmt₁, Nat.mod_eq_of_lt hmt₂]
        repeat rw[Nat.add_mul]
        repeat rw[Nat.mul_comm ((StrNat.toNat _) * _ / _)]
        rw[←Nat.mul_div_assoc (n ^ _ - 1) (by{apply Nat.dvd_mul_left_of_dvd; rw[←Nat.mul_assoc, Nat.mul_right_comm _ xm.length _]; apply Nat.pow_pred_dvd_pow_mul_pred})]
        rw[←Nat.mul_div_assoc (n ^ _ - 1) (by{apply Nat.dvd_mul_left_of_dvd; rw[←Nat.mul_assoc]; apply Nat.pow_pred_dvd_pow_mul_pred})]
        rw[←Nat.mul_div_assoc (n ^ _ - 1) (by{apply Nat.dvd_mul_left_of_dvd; rw[←Nat.mul_assoc, Nat.mul_right_comm _ xm.length _]; apply Nat.pow_pred_dvd_pow_mul_pred})]
        rw[←Nat.mul_div_assoc (n ^ _ - 1) (by{apply Nat.dvd_mul_left_of_dvd; rw[←Nat.mul_assoc]; apply Nat.pow_pred_dvd_pow_mul_pred})]
        repeat rw[Nat.mul_left_comm _ (StrNat.toNat _) _]
        rw[Nat.mul_comm (n ^ (xk₂ * yk₂ * _) - 1)]
      }
      | inr hmt₁ => {
        have hmt₂:n ^ (xk₂ * xm.length * (yk₂ * ym.length)) ≤ m₂:=by{unfold m₂; apply Nat.le_of_not_lt; rw[←h_lemma]; apply Nat.not_lt_of_ge; exact hmt₁}
        simp[Nat.not_lt_of_ge hmt₁, Nat.not_lt_of_ge hmt₂]
        unfold m₁ m₂
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
        simp
        repeat rw[Nat.mul_right_comm _ (_ / (n ^ List.length _ - 1))]
        repeat rw[←Nat.mul_div_assoc _ (by{apply Nat.pow_pred_dvd_pow_mul_pred})]
        repeat rw[Nat.div_mul_cancel (n:=n ^ (_ * List.length _) - 1) (by{apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})]
        repeat rw[Nat.mul_comm _ (_ * xm.length)]
        repeat rw[Nat.mul_assoc _ xm.length, Nat.mul_left_comm xm.length]
        repeat rw[←Nat.mul_assoc _ _ (xm.length * ym.length)]
        unfold m₁ at hmt₁
        unfold m₂ at hmt₂
        repeat rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hmt₁ hmt₂
        simp at hmt₁ hmt₂
        repeat rw[Nat.mul_right_comm _ (_ / (n ^ List.length _ - 1))] at hmt₁ hmt₂
        repeat rw[←Nat.mul_div_assoc _ (by{apply Nat.pow_pred_dvd_pow_mul_pred})] at hmt₁ hmt₂
        repeat rw[Nat.div_mul_cancel (n:=n ^ (_ * List.length _) - 1) (by{apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})] at hmt₁ hmt₂
        repeat rw[Nat.mul_comm _ (_ * xm.length)] at hmt₁ hmt₂
        repeat rw[Nat.mul_assoc _ xm.length, Nat.mul_left_comm xm.length] at hmt₁ hmt₂
        repeat rw[←Nat.mul_assoc _ _ (xm.length * ym.length)] at hmt₁ hmt₂
        have hm1':(xm.toNat * (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) - 1) / (n ^ List.length xm - 1) + ym.toNat * (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) - 1) / (n ^ List.length ym - 1) + 1) % n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) = (xm.toNat * (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) - 1) / (n ^ List.length xm - 1) + ym.toNat * (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) - 1) / (n ^ List.length ym - 1) + 1) - n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)):=by{
          apply Nat.eq_sub_of_add_eq
          nth_rw 2 [←Nat.div_add_mod (xm.toNat * (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) - 1) / (n ^ List.length xm - 1) + ym.toNat * (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) - 1) / (n ^ List.length ym - 1) + 1) (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)))]
          rw[Nat.add_comm (_ % _)]
          rw[Nat.add_right_cancel_iff]
          symm
          rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (StrNat.n_pos h)))]
          apply Nat.le_antisymm
          · {
            apply Nat.le_of_lt_succ
            apply Nat.div_lt_of_lt_mul
            rw[Nat.mul_two]
            have hxm:xm.toNat * (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) - 1) / (n ^ List.length xm - 1) = StrNat.toNat (h:=h) (List.replicate (xk₁ * yk₁ * ym.length) xm).flatten:=by{
              rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
              rw[Nat.mul_div_assoc _ (by{rw[Nat.mul_comm xm.length, ←Nat.mul_assoc]; apply Nat.pow_pred_dvd_pow_mul_pred})]
              simp
              repeat rw[Nat.mul_assoc]
              rw[Nat.mul_comm xm.length]
              exact Or.inl rfl
            }
            have hym:ym.toNat * (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)) - 1) / (n ^ List.length ym - 1) = StrNat.toNat (h:=h) (List.replicate (xk₁ * yk₁ * xm.length) ym).flatten:=by{
              rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
              rw[Nat.mul_div_assoc _ (by{rw[←Nat.mul_assoc]; apply Nat.pow_pred_dvd_pow_mul_pred})]
              simp
              repeat rw[Nat.mul_assoc]
              exact Or.inl rfl
            }
            have hxm':=Nat.le_pred_of_lt (hxm ▸ StrNat.toNat_lt_pow _)
            have hym':=Nat.le_pred_of_lt (hym ▸ StrNat.toNat_lt_pow _)
            simp at hxm' hym'
            have hxym':=Nat.succ_le_succ (Nat.add_le_add hxm' hym')
            apply Nat.lt_of_le_of_lt hxym'
            simp
            rw[Nat.add_assoc, Nat.sub_add_cancel (Nat.pow_pos (StrNat.n_pos h))]
            rw[Nat.mul_assoc _ xm.length, Nat.mul_assoc _ ym.length, Nat.mul_comm ym.length]
            apply Nat.add_lt_add_right
            apply Nat.pred_lt_self
            simp
            exact Nat.pow_pos (StrNat.n_pos h)
          }
          · {
            apply Nat.div_pos
            · exact Nat.le_succ_of_le hmt₁
            · exact Nat.pow_pos (StrNat.n_pos h)
          }
        }
        have hm2':(xm.toNat * (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) - 1) / (n ^ List.length xm - 1) + ym.toNat * (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) - 1) / (n ^ List.length ym - 1) + 1) % n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) = (xm.toNat * (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) - 1) / (n ^ List.length xm - 1) + ym.toNat * (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) - 1) / (n ^ List.length ym - 1) + 1) - n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)):=by{
          apply Nat.eq_sub_of_add_eq
          nth_rw 2 [←Nat.div_add_mod (xm.toNat * (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) - 1) / (n ^ List.length xm - 1) + ym.toNat * (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) - 1) / (n ^ List.length ym - 1) + 1) (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)))]
          rw[Nat.add_comm (_ % _)]
          rw[Nat.add_right_cancel_iff]
          symm
          rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (StrNat.n_pos h)))]
          apply Nat.le_antisymm
          · {
            apply Nat.le_of_lt_succ
            apply Nat.div_lt_of_lt_mul
            rw[Nat.mul_two]
            have hxm:xm.toNat * (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) - 1) / (n ^ List.length xm - 1) = StrNat.toNat (h:=h) (List.replicate (xk₂ * yk₂ * ym.length) xm).flatten:=by{
              rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
              rw[Nat.mul_div_assoc _ (by{rw[Nat.mul_comm xm.length, ←Nat.mul_assoc]; apply Nat.pow_pred_dvd_pow_mul_pred})]
              simp
              repeat rw[Nat.mul_assoc]
              rw[Nat.mul_comm xm.length]
              exact Or.inl rfl
            }
            have hym:ym.toNat * (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)) - 1) / (n ^ List.length ym - 1) = StrNat.toNat (h:=h) (List.replicate (xk₂ * yk₂ * xm.length) ym).flatten:=by{
              rw[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
              rw[Nat.mul_div_assoc _ (by{rw[←Nat.mul_assoc]; apply Nat.pow_pred_dvd_pow_mul_pred})]
              simp
              repeat rw[Nat.mul_assoc]
              exact Or.inl rfl
            }
            have hxm':=Nat.le_pred_of_lt (hxm ▸ StrNat.toNat_lt_pow _)
            have hym':=Nat.le_pred_of_lt (hym ▸ StrNat.toNat_lt_pow _)
            simp at hxm' hym'
            have hxym':=Nat.succ_le_succ (Nat.add_le_add hxm' hym')
            apply Nat.lt_of_le_of_lt hxym'
            simp
            rw[Nat.add_assoc, Nat.sub_add_cancel (Nat.pow_pos (StrNat.n_pos h))]
            rw[Nat.mul_assoc _ xm.length, Nat.mul_assoc _ ym.length, Nat.mul_comm ym.length]
            apply Nat.add_lt_add_right
            apply Nat.pred_lt_self
            simp
            exact Nat.pow_pos (StrNat.n_pos h)
          }
          · {
            apply Nat.div_pos
            · exact Nat.le_succ_of_le hmt₂
            · exact Nat.pow_pos (StrNat.n_pos h)
          }
        }
        rw[hm1', hm2']
        rw[Nat.sub_mul, Nat.succ_mul]
        rw[Nat.sub_mul, Nat.succ_mul]
        rw[Nat.mul_sub (_ ^ _)]
        rw[Nat.mul_sub (_ ^ _)]
        simp
        rw[Nat.sub_sub_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (StrNat.n_pos h)))]
        rw[Nat.sub_sub_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (StrNat.n_pos h)))]
        rw[Nat.mul_comm (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym))) (n ^ (xk₁ * yk₁ * (List.length xm * List.length ym)))]
        rw[Nat.add_right_comm _ (_ - 1), Nat.add_right_comm _ (_ - 1)]
        rw[←Nat.add_sub_assoc (Nat.pow_pos (StrNat.n_pos h)), ←Nat.add_sub_assoc (Nat.pow_pos (StrNat.n_pos h))]
        rw[Nat.add_right_comm _ (n ^ (xk₂ * yk₂ * (List.length xm * List.length ym)))]
        apply congrArg (· + _ + _ - _ - _)
        rw[Nat.mul_comm (_ + _) (_ - _), Nat.mul_comm (_ + _) (_ - _)]
        rw[Nat.mul_add, Nat.mul_add]
        rw[←Nat.mul_div_assoc (n ^ _ - 1) (by{rw[Nat.mul_comm xm.length, ←Nat.mul_assoc]; apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})]
        rw[←Nat.mul_div_assoc (n ^ _ - 1) (by{rw[←Nat.mul_assoc]; apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})]
        rw[←Nat.mul_div_assoc (n ^ _ - 1) (by{rw[Nat.mul_comm xm.length, ←Nat.mul_assoc]; apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})]
        rw[←Nat.mul_div_assoc (n ^ _ - 1) (by{rw[←Nat.mul_assoc]; apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred})]
        rw[Nat.mul_left_comm _ xm.toNat, Nat.mul_left_comm _ xm.toNat]
        rw[Nat.mul_left_comm _ ym.toNat, Nat.mul_left_comm _ ym.toNat]
        rw[Nat.mul_comm (n ^ ((xk₁ * yk₁) * _) - 1)]
      }
    }
  }
}

@[simp] theorem add_exp{x y:CycDec n h}:(x.add y).exp = min x.exp y.exp:=by{
  unfold add
  simp
}
theorem add_eq_rotateLeftTo_min_add{x y:CycDec n h}:x.add y = ((x.rotateLeftTo (min x.exp y.exp)).add (y.rotateLeftTo (min x.exp y.exp))):=by{
  unfold add
  simp
}
end CycDec

theorem ite_iff{α:Sort _}{P Q:Prop}[Decidable P][Decidable Q]{a b:α}(hpq:P ↔ Q):(if P then a else b) = if Q then a else b:=by{simp[hpq]}

namespace Nat
theorem pow_pred{n k:ℕ}(hn:n > 0)(hk:k > 0):n ^ (k - 1) = n ^ k / n:=by{
  match k with
  | _ + 1 => {
    simp
    rw[Nat.pow_succ]
    rw[Nat.mul_div_cancel _ hn]
  }
}
theorem mod_pow_succ_div_pow_eq_div_pow_mod{x n k:ℕ}:x % (n ^ (k + 1)) / (n ^ k) = x / (n ^ k) % n:=by{
  cases eq_zero_or_pos n with
  | inl hn => {
    simp[hn]
  }
  | inr hn => {
    nth_rw 1 [←Nat.div_add_mod x (n ^ k)]
    nth_rw 1 [←Nat.div_add_mod (x / n ^ k) (n)]
    rw[Nat.mul_add, ←Nat.mul_assoc, ←Nat.pow_succ, Nat.add_assoc]
    simp
    rw[Nat.mod_eq_of_lt (by{
      apply Nat.lt_of_le_pred (Nat.pow_pos hn)
      simp
      have hr:x % n ^ k ≤ n ^ k - 1:=by{
        apply Nat.le_pred_of_lt
        apply Nat.mod_lt
        exact Nat.pow_pos hn
      }
      rw[Nat.pow_succ]
      have hlr:x / n ^ k % n ≤ n - 1:=by{
        apply Nat.le_pred_of_lt
        apply Nat.mod_lt
        exact hn
      }
      have h:=Nat.mul_le_mul_left (n ^ k) hlr
      have h':=Nat.add_le_add h hr
      rw[Nat.mul_sub] at h'
      simp at h'
      rw[←Nat.add_sub_assoc (Nat.pow_pos hn)] at h'
      rw[Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hn)] at h'
      exact h'
    })]
    rw[Nat.mul_add_div (Nat.pow_pos hn)]
    rw[Nat.add_eq_left]
    rw[Nat.div_eq_zero_iff]
    apply Or.inr
    apply Nat.mod_lt
    exact Nat.pow_pos hn
  }
}
theorem mod_pow_div_pow_pred_eq_div_pos_pred_mod{x n k:ℕ}(hk:k > 0):x % n ^ k / (n ^ (k - 1)) = x / n ^ (k - 1) % n:=by{
  have hk':k - 1 + 1 = k:=Nat.sub_add_cancel hk
  rw[←hk']
  rw[Nat.add_sub_cancel]
  exact mod_pow_succ_div_pow_eq_div_pow_mod
}
theorem dvd_pow_of_pos{n k:ℕ}(hk:k > 0):n ∣ n ^ k:=by{
  match k with | _ + 1 => {
    rw[Nat.pow_succ]
    apply Nat.dvd_mul_left
  }
}
theorem sub_div_of_dvd{a b c:ℕ}(h:c ∣ b):(a - b) / c = a / c - b / c:=by{
  nth_rw 1 [←Nat.div_mul_cancel h]
  rw[Nat.mul_comm]
  rw[Nat.sub_mul_div]
}
theorem mul_mod_pow_succ_eq_mod_pow_mul{x n k:ℕ}:x * n % n ^ (k + 1) = x % n ^ k * n:=by{
  rw[Nat.pow_succ, Nat.mul_mod_mul_right]
}
theorem mul_mod_pow_eq_mod_pow_pred_mul{x n k:ℕ}:x * n % n ^ k = x % n ^ (k - 1) * n:=by{
  match k with
  | 0 => simp[Nat.mod_one]
  | _ + 1 => rw[Nat.add_sub_cancel]; apply mul_mod_pow_succ_eq_mod_pow_mul
}
theorem mod_pow_ge_div_pow_eq_div_pow_mod{x n k m:ℕ}(hkm:k ≥ m):x % n ^ k / n ^ m = x / n ^ m % n ^ (k - m):=by{
  cases eq_zero_or_pos n with
  | inl hn => {
    simp[hn]
    match m, k with
    | 0, 0 | 0, _ + 1 | _ + 1, _ + 1 => simp
  }
  | inr hn => {
    have hkm':=Nat.sub_add_cancel hkm
    nth_rw 1 [←hkm']
    nth_rw 1 [←Nat.div_add_mod x (n ^ m)]
    nth_rw 1 [←Nat.div_add_mod (x / n ^ m) (n ^ (k - m))]
    rw[Nat.mul_add, ←Nat.mul_assoc, ←Nat.pow_add, Nat.add_assoc, Nat.add_comm m]
    simp
    rw[Nat.mod_eq_of_lt (by{
      apply Nat.lt_of_le_pred (Nat.pow_pos hn)
      simp
      have hr:x / n ^ m % n ^ (k - m) ≤ n ^ (k - m) - 1:=by{
        apply Nat.le_pred_of_lt
        apply Nat.mod_lt
        exact Nat.pow_pos hn
      }
      have hr':x % n ^ m ≤ n ^ m - 1:=by{
        apply Nat.le_pred_of_lt
        apply Nat.mod_lt
        exact Nat.pow_pos hn
      }
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hr) hr')
      rw[Nat.mul_sub, Nat.mul_one, ←Nat.add_sub_assoc (Nat.pow_pos hn)]
      rw[Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))]
      rw[Nat.pow_add']
    })]
    rw[Nat.mul_add_div (Nat.pow_pos hn)]
    rw[Nat.add_eq_left]
    rw[Nat.div_eq_zero_iff]
    apply Or.inr
    apply Nat.mod_lt
    exact Nat.pow_pos hn
  }
}
theorem mod_pow_succ_div_eq_div_pow_mod{x n k:ℕ}:x % n ^ (k + 1) / n = x / n % n ^ k:=by{
  have h:=mod_pow_ge_div_pow_eq_div_pow_mod (Nat.le_add_left 1 k) (x:=x) (n:=n)
  simp at h
  exact h
}
theorem mod_pow_div_eq_div_pow_mod_pred{x n k:ℕ}:x % n ^ k / n = x / n % n ^ (k - 1):=by{
  match k with
  | 0 => simp[Nat.mod_one]
  | _ + 1 => simp; apply mod_pow_succ_div_eq_div_pow_mod
}
theorem eq_one_of_mul_le_and_lt_two{n k:ℕ}(hkl:n ≤ n * k)(hkr:n * k < n + n):k = 1:=by{
  have hn:n > 0:=by{apply Nat.pos_of_ne_zero; intro hn; simp[hn] at hkr}
  match k with
  | 1 => rfl
  | 0 => simp at hkl; simp[hkl] at hn
  | _ + 2 => {
    rw[Nat.mul_add, Nat.mul_two] at hkr
    rw[lt_iff_not_ge] at hkr
    simp at hkr
  }
}
theorem div_eq_one_of_le_and_lt_two{n k:ℕ}(hkl:n ≤ k)(hkr:k < n + n):k / n = 1:=by{
  have hn:n > 0:=by{apply Nat.pos_of_ne_zero; intro hn; simp[hn] at hkr}
  apply le_antisymm
  · {
    rw[←Nat.two_mul] at hkr
    apply Nat.le_of_lt_succ
    rw[Nat.div_lt_iff_lt_mul hn]
    exact hkr
  }
  · {
    rw[Nat.le_div_iff_mul_le hn]
    simp
    exact hkl
  }
}
theorem succ_mod_eq_succ_iff{x n:ℕ}(hn:n > 0):((x + 1) % n = x % n + 1) = (x % n < n - 1):=by{
  simp
  cases lt_or_eq_of_le (Nat.le_pred_of_lt (Nat.mod_lt x hn)) with
  | inl hxn => {
    have hn':n > 1:=by{
      apply (Nat.lt_or_eq_of_le hn).resolve_right
      intro hn'
      simp[←hn'] at hxn
    }
    simp at hxn
    simp[hxn]
    rw[Nat.lt_sub_iff_add_lt] at hxn
    rw[Nat.add_mod]
    rw[Nat.mod_eq_of_lt hn']
    rw[Nat.mod_eq_of_lt hxn]
  }
  | inr hxn => {
    simp at hxn
    match n with | _ + 1 => {
      simp at hxn
      rw[←Nat.succ_mod_succ_eq_zero_iff] at hxn
      simp[hxn]
      rw[Nat.succ_mod_succ_eq_zero_iff] at hxn
      simp[hxn]
    }
  }
}

theorem mod_add_mod_lt_mul_two_pred{x y n:ℕ}(hn:n > 0):x % n + y % n < n + n - 1:=by{
  have h:=Nat.add_le_add (Nat.le_pred_of_lt (Nat.mod_lt x hn)) (Nat.le_pred_of_lt (Nat.mod_lt y hn))
  apply Nat.lt_of_le_of_lt h
  simp
  rw[←Nat.add_sub_assoc hn]
  rw[Nat.add_comm, ←Nat.add_sub_assoc hn]
  apply Nat.pred_lt_self
  simp
  rw[Nat.add_sub_assoc hn]
  apply Nat.add_pos_left
  exact hn
}
theorem ite_lt_of_max_lt{x y z:ℕ}{P:Prop}[Decidable P](h:max x y < z):(if P then x else y) < z:=by{
  simp at h
  cases em P with
  | inl p | inr p => simp[p, h]
}
theorem ite_le_of_max_le{x y z:ℕ}{P:Prop}[Decidable P](h:max x y ≤ z):(if P then x else y) ≤ z:=by{
  simp at h
  cases em P with
  | inl p | inr p => simp[p, h]
}
theorem ite_le_max{x y:ℕ}{P:Prop}[Decidable P]:(if P then x else y) ≤ max x y:=by{
  cases em P with
  | inl p | inr p => simp[p]
}
theorem lt_add_lt_mod_lt_pred_of_ge{x y n:ℕ}(hx:x < n)(hy:y < n)(hxy:n ≤ x + y):(x + y) % n < n.pred:=by{
  have hxy':=Nat.add_le_add (Nat.le_pred_of_lt hx) (Nat.le_pred_of_lt hy)
  have hxy'':(x + y) / n = 1:=by{
    apply div_eq_one_of_le_and_lt_two hxy
    apply Nat.lt_of_le_of_lt hxy'
    apply fun h => Nat.add_lt_add h h
    exact Nat.pred_lt_self (Nat.zero_lt_of_lt hx)
  }
  rw[←Nat.div_add_mod (x + y) n] at hxy'
  rw[hxy''] at hxy'
  simp at hxy'
  apply Nat.lt_of_not_le
  intro h
  apply Nat.not_lt_of_le hxy'
  apply Nat.add_lt_add_of_lt_of_le (Nat.pred_lt_of_lt hx) h
}
theorem mul_div_pow_succ_eq_div_pow{x n k:ℕ}(hn:n > 0):x * n / n ^ (k + 1) = x / n ^ k:=by{
  rw[Nat.pow_succ, Nat.mul_div_mul_right _ _ hn]
}
theorem mul_div_pow_eq_div_pow_pred{x n k:ℕ}(hn:n > 0)(hk:k > 0):x * n / n ^ k = x / n ^ (k - 1):=by{
  match k with
  | _ + 1 => {
    simp
    apply mul_div_pow_succ_eq_div_pow hn
  }
}
theorem pow_div_pow{n k m:ℕ}(hn:n > 0)(hkm:k ≥ m):n ^ k / n ^ m = n ^ (k - m):=by{
  apply Nat.mul_right_cancel (Nat.pow_pos hn (n:=m))
  rw[←Nat.pow_add, Nat.sub_add_cancel hkm]
  rw[Nat.div_mul_cancel]
  apply Nat.pow_dvd_pow
  exact hkm
}
theorem sub_pred{k:ℕ}(hn:k > 0):k - (k - 1) = 1:=by{
  match k with
  | _ + 1 => simp
}
theorem pow_div_pred{n k:ℕ}(hn:n > 0)(hk:k > 0):n ^ k / n ^ (k - 1) = n:=by{
  have h:=pow_div_pow hn (Nat.pred_le k)
  simp at h
  rw[h]
  rw[sub_pred hk]
  simp
}
theorem sub_one_mod{x:ℕ}:(x - 1) % x = x - 1:=by{
  match x with
  | 0 => simp
  | _ + 1 => simp
}
end Nat

namespace Digit
variable {n:Nat}
theorem toNat_eq{x y:Digit n}:(x.toNat = y.toNat) = (x = y):=by{
  simp
  apply Fin.val_eq_val
}
@[simp] theorem half_add_carry_toNat{x y:Digit n}{c:Digit 2}:(half_add_carry x y c).toNat = (x.toNat + y.toNat + c.toNat) / n:=by{
  unfold half_add_carry half_add_carry'
  simp
}
@[simp] theorem half_add_out_toNat{x y:Digit n}{c:Digit 2}:(half_add_out x y c).toNat = (x.toNat + y.toNat + c.toNat) % n:=by{
  unfold half_add_out half_add_out'
  simp
}

theorem half_add_carry_eq_ite{x y:Digit n}{c:Digit 2}:half_add_carry x y c = if x.toNat + y.toNat + c.val < n then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩:=by{
  cases lt_or_ge (x.toNat + y.toNat + c.val) n with
  | inl h => {
    simp at h
    simp[h]
    unfold half_add_carry half_add_carry'
    apply Fin.eq_of_val_eq
    simp[h]
  }
  | inr h => {
    simp at h
    simp[Nat.not_lt_of_ge h]
    unfold half_add_carry half_add_carry'
    apply Fin.eq_of_val_eq
    simp
    apply Nat.div_eq_one_of_le_and_lt_two h
    have h':=Nat.add_le_add (Nat.le_pred_of_lt x.is_lt) (Nat.le_pred_of_lt y.is_lt)
    have h'':=Nat.add_le_add h' c.is_le
    apply Nat.lt_of_le_of_lt h''
    simp
    have hn:n > 0:=by{apply (Nat.eq_zero_or_pos _).resolve_left; intro hn; simp[hn] at x; exact x.elim0}
    rw[Nat.add_assoc, Nat.sub_add_cancel hn]
    apply Nat.add_lt_add_right
    exact Nat.pred_lt_self hn
  }
}
end Digit

namespace StrNat
variable {n:Nat}
variable {h:n ≥ 2}

@[simp] theorem getLast_toNat{x:StrNat n h}{hx:x ≠ []}:(x.getLast hx).toNat = x.toNat / n ^ (x.length - 1):=by{
  induction x using List.reverseRecOn with
  | nil => contradiction
  | append_singleton x' a ih => {
    simp
    have h_lemma:=concat_toNat (h:=h) x' a
    simp at h_lemma
    simp[h_lemma]
    rw[Nat.add_comm]
    rw[Nat.mul_comm]
    rw[Nat.mul_add_div (Nat.pow_pos (n_pos h))]
    symm
    rw[Nat.add_eq_left]
    rw[Nat.div_eq_zero_iff]
    apply Or.inr
    exact toNat_lt_pow _
  }
}

theorem getLast_toNat_mul_pow_pred_le{x:StrNat n h}{hx:x ≠ []}:(x.getLast hx).toNat * n ^ (x.length - 1) ≤ x.toNat:=by{
  rw[getLast_toNat]
  exact Nat.div_mul_le_self _ _
}
theorem getLast_eq_mul_div_pow{x:StrNat n h}{hx:x ≠ []}:(x.getLast hx).toNat = x.toNat * n / n ^ x.length:=by{
  rw[getLast_toNat]
  nth_rw 2 [←Nat.sub_add_cancel (List.length_pos_of_ne_nil hx)]
  rw[Nat.pow_succ]
  rw[Nat.mul_div_mul_right]
  exact n_pos h
}
theorem toNat_eq_getLast_mul_add_mod{x:StrNat n h}{hx:x ≠ []}:x.toNat = (x.getLast hx).val * (n ^ (x.length - 1)) + x.toNat % (n ^ (x.length - 1)):=by{
  induction x using List.reverseRecOn with
  | nil => contradiction
  | append_singleton x' a ih => {
    simp
    have h':=concat_toNat (h:=h) x' a
    simp at h'
    rw[h']
    simp
    rw[Nat.add_comm, Nat.add_left_cancel_iff]
    symm
    apply Nat.mod_eq_of_lt
    apply toNat_lt_pow
  }
}
theorem addCarry_carry_iff{x:StrNat n h}{c:Digit 2}{hx:x ≠ []}:(x.toNat + c.val < n ^ x.length) = ((x.getLast hx).val + (if x.toNat % n ^ (x.length - 1) + c.val < n ^ (x.length - 1) then 0 else 1) < n):=by{
  induction x using List.reverseRecOn with
  | nil => contradiction
  | append_singleton x' a ih => {
    simp
    cases decEq x' [] with
    | isTrue hx' => {
      simp[hx', Nat.mod_one]
      rw[←propext_iff]
      apply congrArg (· < _)
      simp
      match c with | ⟨0, _⟩ | ⟨1, _⟩ => simp
    }
    | isFalse hx' => {
      have ih':=ih (hx:=hx')
      have hx'':=concat_toNat (h:=h) x' a
      simp at hx''
      rw[hx'']
      rw[Nat.add_right_comm]
      simp
      rw[Nat.mod_eq_of_lt (toNat_lt_pow _)]
      cases lt_or_ge (toNat (h:=h) x' + c.val) (n ^ x'.length) with
      | inl hlt => {
        simp[hlt]
        simp[hlt] at ih'
        rw[Nat.pow_succ]
        nth_rw 7 [←Nat.sub_add_cancel (n_pos h)]
        rw[Nat.mul_add]
        simp
        rw[Nat.add_comm _ (_ ^ _)]
        apply Nat.add_lt_add_of_lt_of_le hlt
        rw[Nat.mul_comm]
        apply Nat.mul_le_mul_left
        apply Nat.le_pred_of_lt
        exact a.is_lt
      }
      | inr hlt => {
        simp[Nat.not_lt_of_ge hlt]
        simp[Nat.not_lt_of_ge hlt] at ih'
        have hlt':toNat (h:=h) x' + c.val ≤ n ^ x'.length:=by{
          apply Nat.le_trans (Nat.add_le_add_left c.is_le _)
          apply Nat.succ_le_of_lt
          exact toNat_lt_pow _
        }
        have hlt'':=Nat.le_antisymm hlt hlt'
        rw[←hlt'']
        rw[Nat.add_lt_iff_lt_sub_right]
        rw[Nat.pow_succ, Nat.mul_comm, ←Nat.sub_mul]
        rw[Nat.lt_mul_iff_one_lt_left (Nat.pow_pos (n_pos h))]
        rw[Nat.lt_sub_iff_add_lt']
      }
    }
  }
}
@[simp] theorem singleton_toNat{a:Digit n}:toNat (h:=h) [a] = a.toNat:=by{simp}
theorem add'_carry_iff_of_length_eq{x y:StrNat n h}{c:Digit 2}{hx:x ≠ []}(hxyl:x.length = y.length):(x.toNat + y.toNat + c.val < n ^ x.length) = ((x.getLast hx).val + (y.getLast (List.ne_nil_of_length_pos (hxyl ▸ List.length_pos_of_ne_nil hx))).val + (if x.toNat % n ^ (x.length - 1) + y.toNat % n ^ (y.length - 1) + c.val < n ^ (x.length - 1) then 0 else 1) < n):=by{
  simp
  rw[←Fin.toNat_eq_val, ←Fin.toNat_eq_val, ←Fin.toNat_eq_val]
  rw[getLast_toNat, getLast_toNat]
  simp
  nth_rw 1 [←Nat.div_add_mod x.toNat (n ^ (x.length - 1))]
  nth_rw 1 [←Nat.div_add_mod y.toNat (n ^ (y.length - 1))]
  rw[Nat.add_right_comm _ _ (_ + _), ←Nat.add_assoc, Nat.add_assoc _ (_ % _) (_ % _), Nat.add_comm (_ % _) (_ % _)]
  rw[←hxyl, ←Nat.mul_add]
  rw[Nat.add_assoc]
  cases lt_or_ge (x.toNat % n ^ (x.length - 1) + y.toNat % n ^ (x.length - 1) + c.val) (n ^ (x.length - 1)) with
  | inl hlt => {
    simp[hlt]
    nth_rw 6 [←Nat.sub_add_cancel (List.length_pos_of_ne_nil hx)]
    simp
    rw[Nat.pow_succ]
    rw[Nat.add_comm, Nat.add_lt_iff_lt_sub_right, ←Nat.mul_sub]
    cases lt_or_ge (x.toNat / n ^ (List.length x - 1) + y.toNat / n ^ (List.length x - 1)) n with
    | inl hlt' => {
      simp[hlt']
      apply Nat.lt_of_lt_of_le hlt
      apply Nat.le_mul_of_pos_right
      apply Nat.sub_pos_of_lt
      exact hlt'
    }
    | inr hlt' => {
      simp[Nat.not_lt_of_ge hlt']
      simp[Nat.sub_eq_zero_of_le hlt']
    }
  }
  | inr hlt => {
    simp[Nat.not_lt_of_ge hlt]
    rw[←Nat.lt_pred_iff_succ_lt]
    simp
    cases lt_or_ge (x.toNat / n ^ (List.length x - 1) + y.toNat / n ^ (List.length x - 1)) (n - 1) with
    | inl hlt' => {
      simp[hlt']
      have hlt'':x.toNat % n ^ (x.length - 1) + y.toNat % n ^ (x.length - 1) + c.val < n ^ (x.length - 1) + n ^ (x.length - 1):=by{
        have hlt'':=Nat.add_le_add (Nat.add_le_add (Nat.le_pred_of_lt (Nat.mod_lt x.toNat (Nat.pow_pos (n_pos h) (n:=x.length - 1)))) (Nat.le_pred_of_lt (Nat.mod_lt y.toNat (Nat.pow_pos (n_pos h) (n:=x.length - 1))))) c.is_le
        apply Nat.lt_of_le_of_lt hlt''
        simp
        rw[Nat.add_assoc, Nat.sub_add_cancel (Nat.pow_pos (n_pos h))]
        simp
        apply Nat.pred_lt_self
        exact Nat.pow_pos (n_pos h)
      }
      have hlt''':=Nat.add_le_add (Nat.mul_le_mul_left (n ^ (x.length - 1)) (Nat.le_pred_of_lt hlt')) (Nat.le_pred_of_lt hlt'')
      apply Nat.lt_of_le_of_lt hlt'''
      simp
      rw[←Nat.add_sub_assoc (by{apply Nat.add_pos_left; exact Nat.pow_pos (n_pos h)})]
      rw[←Nat.add_assoc, ←Nat.mul_succ, ←Nat.mul_succ]
      simp
      rw[Nat.sub_add_cancel (by{apply Nat.succ_le_of_lt; rw[Nat.lt_sub_iff_add_lt]; exact n_gt1 h}), Nat.sub_add_cancel (n_pos h)]
      rw[←Nat.pow_succ]
      simp
      rw[Nat.sub_add_cancel (List.length_pos_of_ne_nil hx)]
      apply Nat.pred_lt_self
      exact Nat.pow_pos (n_pos h)
    }
    | inr hlt' => {
      simp[Nat.not_lt_of_ge hlt']
      nth_rw 1 [←Nat.sub_add_cancel (List.length_pos_of_ne_nil hx)]
      simp
      rw[Nat.pow_succ]
      nth_rw 3 [←Nat.sub_add_cancel (n_pos h)]
      simp
      rw[Nat.mul_succ]
      apply (Nat.add_le_add · hlt)
      apply Nat.mul_le_mul_left
      exact hlt'
    }
  }
}
theorem add_carry_iff_of_length_eq{x y:StrNat n h}{hx:x ≠ []}(hxyl:x.length = y.length):(x.toNat + y.toNat < n ^ x.length) = ((x.getLast hx).val + (y.getLast (List.ne_nil_of_length_pos (hxyl ▸ List.length_pos_of_ne_nil hx))).val + (if x.toNat % n ^ (x.length - 1) + y.toNat % n ^ (y.length - 1) < n ^ (x.length - 1) then 0 else 1) < n):=by{
  have ih:=add'_carry_iff_of_length_eq (x:=x) (hx:=hx) (c:=⟨0, by{simp}⟩) hxyl
  simp at ih
  rw[ih]
}

theorem add'_rotate_one_take_comm_of_length_eq{x y:StrNat n h}(hxyl:x.length = y.length):(add' (h:=h) (x.rotate 1) (y.rotate 1) (if toNat (h:=h) (x.rotate 1) + toNat (h:=h) (y.rotate 1) < n ^ x.length then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩)).take (x.length) = ((add' x y (if toNat (h:=h) x + toNat (h:=h) y < n ^ x.length then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩)).take (x.length)).rotate 1:=by{
  have hrr_lemma:x.length ≤ (add' x y (if toNat (h:=h) x + toNat (h:=h) y < n ^ x.length then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩)).length:=Nat.le_trans (le_max_left _ _) le_add'_length
  have hrr_lemma':x.length ≤ (add' (h:=h) (x.rotate 1) (y.rotate 1) (if toNat (h:=h) (x.rotate 1) + toNat (h:=h) (y.rotate 1) < n ^ x.length then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩)).length:=by{
    have hrr_lemma':=le_add'_length (h:=h) (x:=x.rotate 1) (y:=y.rotate 1) (c:=if toNat (h:=h) (x.rotate 1) + toNat (h:=h) (y.rotate 1) < n ^ x.length then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩)
    rw[List.length_rotate] at hrr_lemma'
    have hrr_lemma':=le_trans (le_max_left _ _) hrr_lemma'
    exact hrr_lemma'
  }
  apply eq_of_toNat_length_eq
  · {
    rw[take_toNat]
    symm
    rw[rotate_one_toNat]
    symm
    rw[take_toNat]
    rw[List.length_take]
    rw[min_eq_left hrr_lemma]
    cases Nat.eq_zero_or_pos x.length with
    | inl hxl => {
      simp at hxl
      simp[hxl] at hxyl
      symm at hxyl
      simp at hxyl
      simp[hxl, hxyl]
    }
    | inr hxl => {
      have hyl:y.length > 0:=hxyl ▸ hxl
      rw[Nat.mod_mod_of_dvd _ (Nat.dvd_pow_of_pos hxl)]
      have hxn:x.toNat < n ^ x.length:=toNat_lt_pow x
      have hyn:y.toNat < n ^ y.length:=toNat_lt_pow y
      have hx'n:toNat (h:=h) (x.rotate 1) < n ^ (x.rotate 1).length:=toNat_lt_pow (h:=h) _
      have hy'n:toNat (h:=h) (y.rotate 1) < n ^ (y.rotate 1).length:=toNat_lt_pow (h:=h) _
      rw[List.length_rotate] at hx'n hy'n
      rw[←hxyl] at hyn hy'n
      have han_lemma:x.toNat + y.toNat < n ^ x.length + n ^ x.length - 1:=by{
        have han_lemma:=Nat.add_le_add (Nat.le_pred_of_lt hxn) (Nat.le_pred_of_lt hyn)
        apply Nat.lt_of_le_of_lt han_lemma
        simp
        rw[Nat.add_sub_assoc (Nat.pow_pos (n_pos h))]
        apply Nat.add_lt_add_right
        apply Nat.pred_lt_self
        exact Nat.pow_pos (n_pos h)
      }
      have ha'n_lemma:toNat (h:=h) (x.rotate 1) + toNat (h:=h) (y.rotate 1) < n ^ x.length + n ^ x.length - 1:=by{
        have han_lemma:=Nat.add_le_add (Nat.le_pred_of_lt hx'n) (Nat.le_pred_of_lt hy'n)
        apply Nat.lt_of_le_of_lt han_lemma
        simp
        rw[Nat.add_sub_assoc (Nat.pow_pos (n_pos h))]
        apply Nat.add_lt_add_right
        apply Nat.pred_lt_self
        exact Nat.pow_pos (n_pos h)
      }
      have ha''n_lemma:toNat (h:=h) (x.rotate 1) + toNat (h:=h) (y.rotate 1) + 1 < n ^ x.length + n ^ x.length:=by{
        have han_lemma:=Nat.add_le_add_right (Nat.add_le_add (Nat.le_pred_of_lt hx'n) (Nat.le_pred_of_lt hy'n)) 1
        apply Nat.lt_of_le_of_lt han_lemma
        simp
        rw[Nat.add_assoc]
        rw[Nat.sub_add_cancel (Nat.pow_pos (n_pos h))]
        simp
        apply Nat.pred_lt_self
        exact Nat.pow_pos (n_pos h)
      }
      cases lt_or_ge (x.toNat + y.toNat) (n ^ x.length) with
      | inl han => {
        simp[han]
        have hand_lemma:x.toNat / n + y.toNat / n + (x.toNat % n + y.toNat % n) / n < n ^ x.length / n:=by{
          rw[Nat.lt_div_iff_mul_lt' (Nat.dvd_pow_of_pos hxl)]
          rw[Nat.mul_comm, Nat.add_mul]
          apply (Nat.lt_of_le_of_lt · han)
          apply Nat.le_trans (Nat.add_le_add_left (Nat.div_mul_le_self _ _) ((x.toNat / n + y.toNat / n) * n))
          rw[Nat.add_mul, Nat.add_right_comm, ←Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod, Nat.add_right_comm, Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod]
        }
        have hand:x.toNat / n + x.toNat % n * n ^ List.length x / n + (y.toNat / n + y.toNat % n * n ^ List.length y / n) < n ^ List.length x ↔ x.toNat % n + y.toNat % n < n:=by{
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc, Nat.add_comm (_ * _ / _)]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hyl)]
          rw[←hxyl, ←Nat.add_mul]
          apply Iff.intro
          · {
            intro hn
            have hn':=Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hn
            have hn'':n ^ x.length / n * n = n ^ x.length:=Nat.div_mul_cancel (Nat.dvd_pow_of_pos hxl)
            nth_rw 2 [←hn''] at hn'
            rw[Nat.mul_comm] at hn'
            exact Nat.lt_of_mul_lt_mul_left hn'
          }
          · {
            intro hn
            have h1:=Nat.le_pred_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hand_lemma)
            apply Nat.lt_of_le_of_lt (Nat.add_le_add h1 (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hn)))
            simp
            rw[Nat.add_comm]
            rw[←Nat.add_sub_assoc (by{
              apply Nat.div_pos
              · apply Nat.le_self_pow; exact Nat.ne_zero_of_lt hxl
              · exact n_pos h
            })]
            rw[←Nat.succ_mul]
            simp
            rw[Nat.sub_add_cancel (n_pos h)]
            rw[Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_pow_of_pos hxl)]
            apply Nat.pred_lt_self
            exact Nat.pow_pos (n_pos h)
          }
        }
        simp[hand]
        cases lt_or_ge ((toNat (h:=h) (x.rotate 1)) + (toNat (h:=h) (y.rotate 1))) (n ^ x.length) with
        | inl ha'n => {
          simp at ha'n
          have ha'n':=hand.mp ha'n
          simp[ha'n']
          rw[Nat.mod_eq_of_lt ha'n]
          simp[←hxyl]
          simp[←hxyl] at ha'n
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc, Nat.add_comm (_ * _ / _)]
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc, Nat.add_comm (_ * _ / _)] at ha'n
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl), Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl), Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)] at ha'n
          rw[←Nat.add_mul]
          rw[Nat.mod_add_mod_eq]
          simp[ha'n']
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl), Nat.add_right_cancel_iff]
          rw[Nat.mod_eq_of_lt han, Nat.add_div (n_pos h)]
          simp[Nat.not_le_of_gt ha'n']
        }
        | inr ha'n => {
          simp at ha'n
          have ha'n':=Nat.le_of_not_gt (propext hand ▸ Nat.not_lt_of_ge ha'n)
          simp[Nat.not_lt_of_ge ha'n']
          simp[←hxyl]
          simp[←hxyl] at ha'n
          rw[Nat.add_right_comm (_ / _), ←Nat.add_assoc, Nat.add_assoc (_ / _ + _ / _), Nat.add_comm (_ * _ / _)]
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc, Nat.add_comm (_ * _ / _)] at ha'n
          have ha'n'm:(x.toNat + y.toNat) % n = x.toNat % n + y.toNat % n - n:=by{
            rw[Nat.mod_add_mod_eq]
            simp[Nat.not_lt_of_ge ha'n']
          }
          rw[ha'n'm, Nat.mod_eq_of_lt han]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl), Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl), Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)] at ha'n
          rw[←Nat.add_mul]
          rw[←Nat.add_mul] at ha'n
          have ha'nm:(x.toNat / n + y.toNat / n + (x.toNat % n  + y.toNat % n) * (n ^ List.length x / n) + 1) % n ^ x.length = x.toNat / n + y.toNat / n + (x.toNat % n + y.toNat % n) * (n ^ List.length x / n) + 1 - n ^ x.length:=by{
            nth_rw 2 [←Nat.div_add_mod (x.toNat / n + y.toNat / n + (x.toNat % n  + y.toNat % n) * (n ^ List.length x / n) + 1) (n ^ x.length)]
            symm
            rw[Nat.add_comm (n ^ _ * _)]
            rw[Nat.add_sub_assoc (by{
              apply Nat.le_mul_of_pos_right
              apply Nat.div_pos
              · exact Nat.le_succ_of_le ha'n
              · exact Nat.pow_pos (n_pos h)
            })]
            rw[Nat.add_eq_left]
            apply Nat.sub_eq_zero_of_le
            apply Nat.le_of_eq
            rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (n_pos h)))]
            apply Nat.div_eq_one_of_le_and_lt_two
            · exact Nat.le_succ_of_le ha'n
            · {
              simp at ha'n_lemma
              rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc, Nat.add_comm (_ * _ / _)] at ha'n_lemma
              rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl), Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hyl)] at ha'n_lemma
              rw[←hxyl, ←Nat.add_mul] at ha'n_lemma
              exact Nat.succ_lt_of_lt_pred ha'n_lemma
            }
          }
          rw[ha'nm]
          rw[Nat.sub_mul]
          rw[Nat.sub_mul_div]
          rw[←Nat.add_sub_assoc (by{
            nth_rw 1 [←Nat.div_mul_cancel (Nat.dvd_pow_of_pos hxl)]
            rw[Nat.mul_comm, Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
            apply Nat.mul_le_mul_right
            exact ha'n'
          })]
          apply congrArg (· - _)
          rw[Nat.add_right_comm, Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          apply congrArg (· + _)
          rw[Nat.add_div (n_pos h)]
          simp
          exact ha'n'
        }
      }
      | inr han => {
        have han_3:(x.toNat + y.toNat) % n ^ x.length = x.toNat + y.toNat - n ^ x.length:=by{
          apply Nat.eq_sub_of_add_eq
          nth_rw 2 [←Nat.mod_add_div (x.toNat + y.toNat) (n ^ x.length)]
          simp
          symm
          rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (n_pos h)))]
          apply Nat.div_eq_one_of_le_and_lt_two han
          exact Nat.lt_of_lt_of_le han_lemma (Nat.pred_le _)
        }
        have han_4:(x.toNat + y.toNat + 1) % n ^ x.length = (x.toNat + y.toNat) % n ^ x.length + 1:=by{
          rw[Nat.succ_mod_eq_succ_iff (Nat.pow_pos (n_pos h))]
          rw[han_3]
          rw[Nat.sub_lt_iff_lt_add han]
          rw[Nat.add_comm (_ - _)]
          rw[←Nat.add_sub_assoc (Nat.pow_pos (n_pos h))]
          exact han_lemma
        }
        cases lt_or_ge (toNat (h:=h) (x.rotate 1) + toNat (h:=h) (y.rotate 1)) (n ^ x.length) with
        | inl han' => {
          simp
          simp at han'
          simp[Nat.not_lt_of_le han, han']
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _ * _ / _), Nat.add_comm (_ % _ * _ / _)]
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _ * _ / _), Nat.add_comm (_ % _ * _ / _)] at han'
          rw[←hxyl] at han'
          rw[←hxyl]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          rw[←Nat.add_mul]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)] at han'
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)] at han'
          rw[←Nat.add_mul] at han'
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          rw[Nat.mod_add_mod_eq]
          have han_1:x.toNat % n + y.toNat % n < n:=by{
            rw[←Nat.not_le]
            intro han_1
            apply Nat.not_le_of_lt han'
            apply Nat.le_add_left_of_le
            nth_rw 1 [←Nat.div_mul_cancel (Nat.dvd_pow_of_pos hxl)]
            rw[Nat.mul_comm]
            apply Nat.mul_le_mul_right
            exact han_1
          }
          simp[han_1]
          rw[Nat.mod_add_mod_eq] at han'
          simp[han_1] at han'
          rw[Nat.mod_eq_of_lt han']
          have han_2:x.toNat / n + y.toNat / n ≥ n ^ (x.length - 1):=by{
            rw[←Nat.div_add_mod x.toNat n] at han
            rw[←Nat.div_add_mod y.toNat n] at han
            rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _), Nat.add_comm (_ % _), ←Nat.mul_add] at han
            apply Nat.le_of_not_lt
            intro han_2
            apply Nat.not_lt_of_le han
            apply Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left n (Nat.le_pred_of_lt han_2)) (Nat.le_pred_of_lt han_1))
            simp
            rw[Nat.mul_sub, Nat.mul_one, Nat.mul_comm, ←Nat.pow_succ]
            rw[←Nat.add_sub_assoc (n_pos h)]
            simp
            rw[Nat.sub_add_cancel hxl]
            rw[Nat.sub_add_cancel (Nat.le_pow hxl)]
            apply Nat.pred_lt_self
            exact Nat.pow_pos (n_pos h)
          }

          rw[han_4]
          rw[Nat.add_div (n_pos h)]
          rw[Nat.div_eq_zero_iff.mpr (Or.inr (n_gt1 h))]
          rw[Nat.mod_eq_of_lt (n_gt1 h)]
          simp
          rw[Nat.mod_mod_of_dvd _ (Nat.dvd_pow_of_pos hxl)]
          have hxyn:(x.toNat + y.toNat) % n + 1 < n:=by{
            apply Nat.add_lt_of_lt_sub
            apply (Nat.lt_or_eq_of_le (Nat.le_pred_of_lt (Nat.mod_lt _ (n_pos h)))).resolve_right
            intro hxyn
            apply Nat.not_le_of_lt han'
            rw[hxyn]
            simp
            rw[Nat.sub_mul, Nat.one_mul]
            rw[Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_pow_of_pos hxl)]
            rw[←Nat.add_sub_assoc]
            · {
              apply Nat.le_sub_of_add_le'
              apply Nat.add_le_add_right
              rw[←Nat.sub_add_cancel hxl]
              simp
              rw[Nat.pow_succ, Nat.mul_div_cancel _ (n_pos h)]
              exact han_2
            }
            · {
              nth_rw 1 [←Nat.sub_add_cancel hxl]
              simp
              rw[Nat.pow_succ, Nat.mul_div_cancel _ (n_pos h)]
              apply Nat.pow_le_pow_right (n_pos h)
              apply Nat.pred_le
            }
          }
          simp[Nat.not_le_of_lt hxyn]
          have hxyn':(x.toNat + y.toNat + 1) % n = (x.toNat + y.toNat) % n + 1:=by{
            rw[Nat.succ_mod_eq_succ_iff (n_pos h)]
            rw[Nat.lt_sub_iff_add_lt]
            exact hxyn
          }
          rw[hxyn']
          rw[Nat.succ_mul]
          rw[←Nat.add_assoc, Nat.add_right_comm _ (_ % _ * _)]
          simp
          rw[han_3]
          rw[←Nat.sub_add_cancel hxl]
          simp
          rw[Nat.pow_succ]
          nth_rw 1 [Nat.mul_comm _ n]
          rw[Nat.sub_mul_div]
          rw[Nat.mul_div_cancel _ (n_pos h)]
          rw[Nat.sub_add_cancel (by{
            rw[Nat.le_div_iff_mul_le (n_pos h)]
            rw[←Nat.pow_succ]
            simp
            rw[Nat.sub_add_cancel hxl]
            exact han
          })]
          rw[Nat.add_div (n_pos h)]
          simp
          exact han_1
        }
        | inr han' => {
          simp
          simp at han'
          simp[Nat.not_lt_of_le han, Nat.not_lt_of_le han']
          rw[Nat.add_right_comm _ (_ % _ * _ / _), ←Nat.add_assoc, Nat.add_assoc _ (_ % _ * _ / _) (_ % _ * _ / _), Nat.add_comm (_ % _ * _ / _)]
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _ * _ / _), Nat.add_comm (_ % _ * _ / _)] at han'
          rw[←hxyl] at han'
          rw[←hxyl]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
          rw[←Nat.add_mul]
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)] at han'
          rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)] at han'
          rw[←Nat.add_mul] at han'
          rw[han_4]
          rw[Nat.add_div (n_pos h)]
          rw[Nat.div_eq_zero_iff.mpr (Or.inr (n_gt1 h))]
          rw[Nat.mod_eq_of_lt (n_gt1 h)]
          rw[Nat.mod_mod_of_dvd _ (Nat.dvd_pow_of_pos hxl)]
          simp
          cases (lt_or_eq_of_le (Nat.le_pred_of_lt (Nat.mod_lt (x.toNat + y.toNat) (n_pos h)))) with
          | inl han'' => {
            have han''_1:(x.toNat + y.toNat + 1) % n = (x.toNat + y.toNat) % n + 1:=by{
              rw[Nat.succ_mod_eq_succ_iff (n_pos h)]
              exact han''
            }
            simp[←han''_1]
            simp[Nat.not_le_of_lt (Nat.mod_lt _ (n_pos h))]
            simp[han''_1]
            rw[Nat.succ_mul]
            rw[Nat.add_div (n_pos h)]
            rw[Nat.mod_eq_zero_of_dvd (Nat.dvd_pow_of_pos hxl)]
            rw[Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_pow_of_pos hxl) _)]
            simp[Nat.not_le_of_gt (n_pos h)]
            have hx':=toNat_lt_pow x
            have hy':=toNat_lt_pow y
            have hx'':x.toNat / n < n ^ (x.length - 1):=by{
              rw[Nat.pow_pred (n_pos h) hxl]
              apply Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_pow_of_pos hxl)
              exact hx'
            }
            have hy'':y.toNat / n < n ^ (y.length - 1):=by{
              rw[Nat.pow_pred (n_pos h) hyl]
              apply Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_pow_of_pos hyl)
              exact hy'
            }
            have han''_2:x.toNat % n + y.toNat % n ≥ n:=by{
              apply Nat.le_of_not_lt
              intro h_intro
              apply Nat.not_lt_of_le han'
              have h0:=Nat.add_le_add (Nat.le_pred_of_lt hx'') (Nat.le_pred_of_lt hy'')
              rw[Nat.add_mod, Nat.mod_eq_of_lt h_intro] at han''
              have h1:=Nat.add_le_add h0 (Nat.mul_le_mul_right (n ^ x.length / n) (Nat.le_pred_of_lt han''))
              apply Nat.lt_of_le_of_lt h1
              rw[←hxyl, ←Nat.pow_pred (n_pos h) hxl]
              simp
              rw[←Nat.two_mul, Nat.add_comm]
              rw[Nat.mul_sub]
              rw[←Nat.add_sub_assoc (by{
                apply Nat.mul_le_mul_left
                exact Nat.pow_pos (n_pos h)
              })]
              simp[←Nat.add_mul, Nat.sub_sub]
              rw[Nat.sub_add_cancel (n_gt1 h)]
              rw[←Nat.pow_succ']
              simp
              rw[Nat.sub_add_cancel hxl]
              apply Nat.sub_lt
              · exact Nat.pow_pos (n_pos h)
              · simp
            }
            have han''_3:x.toNat % n + y.toNat % n = (x.toNat + y.toNat) % n + n:=by{
              rw[Nat.mod_add_mod_eq]
              simp
              simp[Nat.not_lt_of_ge han''_2]
            }
            rw[han''_3]
            repeat rw[←Nat.pow_pred (n_pos h) hxl]
            rw[Nat.add_mul, ←Nat.pow_succ']
            simp
            rw[Nat.sub_add_cancel hxl]
            rw[Nat.add_right_comm _ _ 1]
            rw[←Nat.add_assoc]
            simp
            rw[Nat.mod_pow_div_eq_div_pow_mod_pred]
            rw[Nat.add_div (n_pos h)]
            simp[han''_2]
            have han''_4':(x.toNat / n + y.toNat / n + 1 + (x.toNat + y.toNat) % n * n ^ (List.length x - 1)) < n ^ x.length:=by{
              have h0:=(Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.le_pred_of_lt hx'') (Nat.le_pred_of_lt hy'')) 1) (Nat.mul_le_mul_right (n ^ (x.length - 1)) (Nat.le_pred_of_lt han'')))
              apply Nat.lt_of_le_of_lt h0
              simp
              rw[←hxyl, Nat.add_assoc _ _ 1, Nat.sub_add_cancel (Nat.pow_pos (n_pos h)), Nat.add_right_comm, Nat.add_assoc, ←Nat.succ_mul]
              simp
              rw[Nat.sub_add_cancel (by{apply Nat.le_sub_of_add_le; exact n_gt1 h})]
              rw[Nat.add_comm, ←Nat.add_sub_assoc (Nat.pow_pos (n_pos h)), ←Nat.succ_mul]
              simp
              rw[Nat.sub_add_cancel (n_pos h), Nat.mul_comm, ←Nat.pow_succ]
              simp
              rw[Nat.sub_add_cancel hxl]
              apply Nat.pred_lt_self
              exact Nat.pow_pos (n_pos h)
            }
            have han''_4:(x.toNat / n + y.toNat / n + 1 + (x.toNat + y.toNat) % n * n ^ (List.length x - 1)) % n ^ x.length = x.toNat / n + y.toNat / n + 1 + (x.toNat + y.toNat) % n * n ^ (List.length x - 1):=by{
              rw[Nat.mod_eq_of_lt han''_4']
            }
            have han''_5':x.toNat / n + y.toNat / n + 1 ≥ n ^ (x.length - 1):=by{
              apply Nat.le_of_not_lt
              intro h_intro
              apply Nat.not_lt_of_ge han
              rw[←Nat.div_add_mod x.toNat n, ←Nat.div_add_mod y.toNat n]
              rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _), Nat.add_comm (_ % _), ←Nat.mul_add, han''_3, ←Nat.add_left_comm, ←Nat.mul_succ]
              simp
              apply Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_pred_of_lt han'') (Nat.mul_le_mul_left n (Nat.le_pred_of_lt h_intro)))
              simp
              rw[Nat.add_comm, Nat.sub_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_comm, ←Nat.pow_succ, ←Nat.add_sub_assoc (n_gt1 h)]
              simp
              rw[Nat.sub_add_cancel hxl, Nat.sub_add_cancel (Nat.le_pow hxl)]
              apply Nat.sub_lt
              · exact Nat.pow_pos (n_pos h)
              · simp
            }
            have han''_5:(x.toNat / n + y.toNat / n + 1) % n ^ (x.length - 1) = x.toNat / n + y.toNat / n + 1 - n ^ (x.length - 1):=by{
              apply Nat.eq_sub_of_add_eq
              nth_rw 2 [←Nat.mod_add_div (x.toNat / n + y.toNat / n + 1) (n ^ (x.length - 1))]
              simp
              symm
              rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (n_pos h)))]
              apply Nat.div_eq_one_of_le_and_lt_two han''_5'
              apply Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add (Nat.le_pred_of_lt hx'') (Nat.le_pred_of_lt hy'')) 1)
              simp
              rw[Nat.add_assoc, Nat.sub_add_cancel (Nat.pow_pos (n_pos h)), ←hxyl]
              simp
              apply Nat.pred_lt_self
              exact Nat.pow_pos (n_pos h)
            }
            rw[han''_4, han''_5]
            rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)]
            rw[←Nat.pow_pred (n_pos h) hxl]
            rw[←Nat.sub_add_comm han''_5']
            rw[←Nat.add_assoc, Nat.add_sub_cancel]
          }
          | inr han'' => {
            have han''_1:(x.toNat + y.toNat + 1) % n = 0:=by{
              match n with
              | _ + 1 => {
                rw[Nat.succ_mod_succ_eq_zero_iff]
                simp at han''
                exact han''
              }
            }
            rw[han'', han''_1]
            simp
            simp[Nat.sub_add_cancel (n_pos h)]
            have han''_2:x.toNat % n + y.toNat % n < n:=by{
              apply Nat.lt_of_not_le
              intro han''_2
              apply Nat.not_le_of_lt (Nat.mod_add_mod_lt_mul_two_pred (x:=x.toNat) (y:=y.toNat) (n_pos h))
              have han''_3:=Nat.div_add_mod (x.toNat % n + y.toNat % n) n
              rw[←han''_3]
              rw[←Nat.add_mod, han'']
              rw[Nat.add_sub_assoc (n_pos h)]
              simp
              apply Nat.le_mul_of_pos_right
              apply Nat.div_pos han''_2 (n_pos h)
            }
            have han''_3:(x.toNat % n + y.toNat % n) = (x.toNat + y.toNat) % n:=by{
              rw[Nat.mod_add_mod_eq]
              simp[han''_2]
            }
            rw[han''_3]
            simp at ha'n_lemma
            rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _ * _ / _), Nat.add_comm (_ % _ * _ / _)] at ha'n_lemma
            rw[←hxyl] at ha'n_lemma
            rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)] at ha'n_lemma
            rw[Nat.mul_div_assoc _ (Nat.dvd_pow_of_pos hxl)] at ha'n_lemma
            rw[←Nat.add_mul] at ha'n_lemma
            rw[han''_3] at ha'n_lemma
            have ha'n_lemma':(x.toNat / n + y.toNat / n + (x.toNat + y.toNat) % n * (n ^ List.length x / n) + 1) % n ^ List.length x = x.toNat / n + y.toNat / n + (x.toNat + y.toNat) % n * (n ^ List.length x / n) + 1 - n ^ x.length:=by{
              apply Nat.eq_sub_of_add_eq
              apply (Eq.trans · (Nat.mod_add_div _ (n ^ x.length)))
              rw[Nat.add_left_cancel_iff]
              symm
              rw[Nat.mul_eq_left (by{
                apply Nat.ne_zero_iff_zero_lt.mpr
                exact Nat.pow_pos (n_pos h)
              })]
              apply Nat.div_eq_one_of_le_and_lt_two
              · apply Nat.le_succ_of_le; rw[han''_3] at han'; exact han'
              · apply Nat.add_lt_of_lt_sub; exact ha'n_lemma
            }
            rw[ha'n_lemma']
            apply Nat.sub_eq_of_eq_add
            rw[Nat.add_right_comm _ _ (_ ^ _)]
            simp
            rw[Nat.mod_pow_div_eq_div_pow_mod_pred]
            rw[←Nat.pow_pred (n_pos h) hxl]
            rw[Nat.add_comm]
            rw[han'']
            rw[Nat.add_div (n_pos h)]
            simp[Nat.not_le_of_gt han''_2]
            rw[Nat.sub_mul, Nat.one_mul, Nat.add_comm]
            rw[←Nat.add_sub_assoc (by{
              apply Nat.le_mul_of_pos_left
              exact n_pos h
            })]
            apply Nat.sub_eq_of_eq_add
            rw[Nat.add_right_comm (_ % _)]
            rw[←Nat.pow_succ']
            simp
            rw[Nat.sub_add_cancel hxl]
            simp
            nth_rw 1 [←Nat.mod_add_div (x.toNat / n + y.toNat / n) (n ^ (x.length - 1))]
            simp
            rw[Nat.mul_eq_left (Nat.ne_zero_of_lt (Nat.pow_pos (n_pos h)))]
            apply Nat.div_eq_one_of_le_and_lt_two
            · {
              rw[←Nat.mod_add_div (x.toNat + y.toNat) n] at han
              rw[han''] at han
              apply Nat.le_of_not_lt
              intro h_intro
              apply Nat.not_lt_of_le han
              rw[Nat.add_div (n_pos h)]
              simp[Nat.not_le_of_lt han''_2]
              rw[Nat.add_comm]
              have h_intro':=Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.le_pred_of_lt h_intro)) (n - 1)
              apply Nat.lt_of_le_of_lt h_intro'
              simp
              rw[Nat.mul_sub, Nat.mul_one, ←Nat.add_sub_assoc (n_pos h)]
              rw[Nat.sub_add_cancel (by{
                apply Nat.le_mul_of_pos_right
                exact Nat.pow_pos (n_pos h)
              })]
              rw[←Nat.pow_succ']
              simp
              rw[Nat.sub_add_cancel hxl]
              apply Nat.pred_lt_self
              exact Nat.pow_pos (n_pos h)
            }
            · {
              have hx':=toNat_lt_pow x
              have hy':=toNat_lt_pow y
              have hx'':x.toNat / n < n ^ (x.length - 1):=by{
                rw[Nat.pow_pred (n_pos h) hxl]
                apply Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_pow_of_pos hxl)
                exact hx'
              }
              have hy'':y.toNat / n < n ^ (y.length - 1):=by{
                rw[Nat.pow_pred (n_pos h) hyl]
                apply Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_pow_of_pos hyl)
                exact hy'
              }
              rw[←hxyl] at hy''
              exact Nat.add_lt_add hx'' hy''
            }
          }
        }
      }
    }
  }
  · {
    rw[List.length_take]
    rw[List.length_rotate]
    rw[List.length_take]
    rw[min_eq_left hrr_lemma]
    rw[min_eq_left_iff]
    exact hrr_lemma'
  }
}

theorem add'_rotate_take_comm_of_length_eq{x y:StrNat n h}{k:ℕ}(hxyl:x.length = y.length):(add' (h:=h) (x.rotate k) (y.rotate k) (if toNat (h:=h) (x.rotate k) + toNat (h:=h) (y.rotate k) < n ^ x.length then (⟨0, by{simp}⟩:Digit 2) else ⟨1, by{simp}⟩)).take x.length = (((add' x y (if x.toNat + y.toNat < n ^ x.length then (⟨0, by{simp}⟩:Digit 2) else ⟨1, by{simp}⟩))).take x.length).rotate k:=by{
  induction k with
  | zero => simp
  | succ k' ih => {
    rw[←List.rotate_rotate, ←List.rotate_rotate]
    rw[←List.length_rotate x k']
    rw[add'_rotate_one_take_comm_of_length_eq (by{simp; exact hxyl})]
    rw[List.length_rotate]
    rw[ih]
    rw[List.rotate_rotate]
  }
}

theorem add'_rotate_neg_one_take_comm_of_length_eq{x y:StrNat n h}(hxyl:x.length = y.length):(add' (h:=h) (x.rotate (x.length - 1)) (y.rotate (y.length - 1)) (if toNat (h:=h) (x.rotate (x.length - 1)) + toNat (h:=h) (y.rotate (y.length - 1)) < n ^ x.length then (⟨0, by{simp}⟩:Digit 2) else ⟨1, by{simp}⟩)).take x.length = (((add' x y (if x.toNat + y.toNat < n ^ x.length then (⟨0, by{simp}⟩:Digit 2) else ⟨1, by{simp}⟩))).take x.length).rotate (x.length - 1):=by{
  repeat rw[←hxyl]
  apply add'_rotate_take_comm_of_length_eq
  exact hxyl
}

end StrNat

namespace CycDec

variable {n:Nat}
variable {h:n ≥ 2}

theorem add_rotateLeft_one_comm_of_exp_eq{x y:CycDec n h}(hxye:x.exp = y.exp):(x.rotateLeft 1).add (y.rotateLeft 1) = (x.add y).rotateLeft 1:=by{
  unfold add
  simp[rotateLeftTo]
  simp[hxye]
  simp[←hxye]
  unfold rotateLeft
  have hrr_lemma:x.rep.length * y.rep.length ≤ (StrNat.add' (h:=h) (List.replicate (List.length y.rep) x.rep).flatten (List.replicate (List.length x.rep) y.rep).flatten (if StrNat.toNat (List.replicate (List.length y.rep) x.rep).flatten + StrNat.toNat (List.replicate (List.length x.rep) y.rep).flatten < n ^ (List.length x.rep * List.length y.rep) then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩)).length:=by{
    apply (Nat.le_trans · (StrNat.le_add'_length (h:=h)))
    · simp
    · exact h
    · exact h
  }
  have hrr_lemma':x.rep.length * y.rep.length ≤ (StrNat.add' (h:=h) (List.replicate (List.length y.rep) (x.rep.rotate (x.rep.length - 1))).flatten (List.replicate (List.length x.rep) (y.rep.rotate (y.rep.length - 1))).flatten (if StrNat.toNat (List.replicate (List.length y.rep) (x.rep.rotate (x.rep.length - 1))).flatten + StrNat.toNat (List.replicate (List.length x.rep) (y.rep.rotate (y.rep.length - 1))).flatten < n ^ (List.length x.rep * List.length y.rep) then ⟨0, by{simp}⟩ else ⟨1, by{simp}⟩)).length:=by{
    apply (Nat.le_trans · (StrNat.le_add'_length (h:=h)))
    · simp
    · exact h
    · exact h
  }
  simp at hrr_lemma hrr_lemma'
  simp[hrr_lemma]
  apply And.intro
  · {
    rw[List.cons_eq_cons]
    apply And.intro
    · {
      rw[List.replicate_rotate_neg_one_flatten_comm]
      rw[List.replicate_rotate_neg_one_flatten_comm]
      have hxll:=List.replicate_flatten_getLast_eq x.rep_not_nil (Nat.ne_zero_of_lt (List.length_pos_of_ne_nil y.rep_not_nil))
      have hyll:=List.replicate_flatten_getLast_eq y.rep_not_nil (Nat.ne_zero_of_lt (List.length_pos_of_ne_nil x.rep_not_nil))
      rw[←hxll, ←hyll]
      rw[←Digit.toNat_eq, Digit.half_add_out_toNat]
      rw[StrNat.getLast_toNat (h:=h), StrNat.getLast_toNat (h:=h), StrNat.getLast_toNat (h:=h)]
      rw[apply_ite Fin.toNat]
      simp
      simp[apply_ite Fin.val]
      simp[hrr_lemma]
      have hyxlen:(List.replicate y.rep.length x.rep).flatten.length = y.rep.length * x.rep.length:=by{simp}
      have hyxlen':(List.replicate y.rep.length x.rep).flatten.length = x.rep.length * y.rep.length:=Nat.mul_comm _ _ ▸ hyxlen
      have hxylen:(List.replicate x.rep.length y.rep).flatten.length = x.rep.length * y.rep.length:=by{simp}
      have hxylen':(List.replicate x.rep.length y.rep).flatten.length = y.rep.length * x.rep.length:=Nat.mul_comm _ _ ▸ hxylen
      have hra:=StrNat.add_carry_iff_of_length_eq (h:=h) (x:=(List.replicate y.rep.length x.rep).flatten) (y:=(List.replicate x.rep.length y.rep).flatten) (hx:=by{
        simp
        rw[List.replicate_flatten_eq_nil_iff]
        simp[x.rep_not_nil, y.rep_not_nil]
      }) (by{simp; rw[Nat.mul_comm]})
      nth_rw 1 [hyxlen'] at hra
      simp[hra]
      rw[Nat.mod_pow_div_pow_pred_eq_div_pos_pred_mod (Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil))]
      apply congrArg (· % _)
      cases lt_or_ge (StrNat.toNat (h:=h) (List.replicate (List.length y.rep) x.rep).flatten % n ^ (List.length y.rep * List.length x.rep - 1) + StrNat.toNat (h:=h) (List.replicate (List.length x.rep) y.rep).flatten % n ^ (List.length x.rep * List.length y.rep - 1)) (n ^ (List.length y.rep * List.length x.rep - 1)) with
      | inl han => {
        simp[han]
        cases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt han) with
        | inl han => {
          have hxylen_lemma:x.rep.length * y.rep.length > 1:=by{
            have hxylen_lemma:x.rep.length * y.rep.length > 0:=Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil)
            match hxylen_lemma':x.rep.length * y.rep.length with
            | _ + 2 => simp
            | 1 => {
              repeat rw[Nat.mul_comm y.rep.length] at han
              simp[hxylen_lemma', Nat.mod_one] at han
            }
            | 0 => simp[hxylen_lemma'] at hxylen_lemma
          }
          have hyxlen_lemma:y.rep.length * x.rep.length > 1:=Nat.mul_comm _ _ ▸ hxylen_lemma
          have hx':=StrNat.toNat_lt_pow (h:=h) (x:=(List.replicate y.rep.length x.rep).flatten)
          have hy':=StrNat.toNat_lt_pow (h:=h) (x:=(List.replicate x.rep.length y.rep).flatten)
          simp at hx' hy'
          have hx'':=Nat.div_lt_div_of_lt_of_dvd (Nat.pow_dvd_pow n (Nat.pred_le (y.rep.length * x.rep.length))) hx'
          have hy'':=Nat.div_lt_div_of_lt_of_dvd (Nat.pow_dvd_pow n (Nat.pred_le (x.rep.length * y.rep.length))) hy'
          simp at hx'' hy''
          have han':StrNat.toNat (h:=h) ((List.replicate (List.length y.rep) x.rep).flatten.rotate (List.length y.rep * List.length x.rep - 1)) + StrNat.toNat (h:=h) ((List.replicate (List.length x.rep) y.rep).flatten.rotate (List.length x.rep * List.length y.rep - 1)) < n ^ (List.length x.rep * List.length y.rep):=by{
            rw[←hyxlen, ←hxylen]
            rw[StrNat.rotate_neg_one_toNat (h:=h), StrNat.rotate_neg_one_toNat (h:=h)]
            rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _), Nat.add_comm (_ % _)]
            rw[Nat.mul_mod_pow_eq_mod_pow_pred_mul, Nat.mul_mod_pow_eq_mod_pow_pred_mul, ←Nat.add_mul]
            rw[Nat.mul_div_pow_eq_div_pow_pred (StrNat.n_pos h) (by{
              simp
              exact Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil)
            })]
            rw[Nat.mul_div_pow_eq_div_pow_pred (StrNat.n_pos h) (by{
              simp
              exact Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil)
            })]
            simp
            apply Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (Nat.le_pred_of_lt hx'') (Nat.le_pred_of_lt hy'')) (Nat.mul_le_mul_right n (Nat.le_pred_of_lt han)))
            rw[Nat.pow_div_pred (StrNat.n_pos h) (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))]
            rw[Nat.pow_div_pred (StrNat.n_pos h) (Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil))]
            simp
            repeat rw[Nat.sub_mul, Nat.one_mul]
            rw[←Nat.pow_succ]
            simp
            rw[Nat.sub_add_cancel (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))]
            rw[Nat.add_comm (_ + _) (_ - _)]
            rw[←Nat.add_assoc, ←Nat.add_sub_assoc (StrNat.n_pos h)]
            rw[←Nat.add_sub_assoc (StrNat.n_pos h)]
            have h_lemma:n ≤ n ^ (y.rep.length * x.rep.length) - n:=by{
              nth_rw 7 [←Nat.one_mul n]
              rw[←Nat.sub_add_cancel (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))]
              rw[Nat.pow_add]
              rw[Nat.pow_one]
              rw[←Nat.sub_mul]
              apply Nat.le_mul_of_pos_left
              apply Nat.lt_pred_of_succ_lt
              simp[Nat.pow_gt_one_iff]
              apply And.intro (StrNat.n_gt1 h)
              apply Nat.lt_pred_of_succ_lt
              exact hyxlen_lemma
            }
            rw[Nat.sub_add_cancel h_lemma]
            rw[Nat.sub_sub, Nat.add_comm _ 1, ←Nat.sub_sub]
            rw[Nat.sub_add_cancel (Nat.le_trans h_lemma (by{
              apply Nat.sub_le_sub_left
              exact StrNat.n_pos h
            }))]
            rw[Nat.sub_sub, Nat.mul_comm]
            apply Nat.sub_lt
            · exact Nat.pow_pos (StrNat.n_pos h)
            · simp
          }
          simp[han']
          rw[Nat.add_div (Nat.pow_pos (StrNat.n_pos h))]
          rw[apply_ite (· % _)]
          simp
          rw[Nat.mod_eq_of_lt (a:=1) (by{
            simp[Nat.pow_gt_one_iff]
            apply And.intro (StrNat.n_gt1 h)
            apply Nat.lt_pred_of_succ_lt
            exact hxylen_lemma
          })]
          have han_lemma{P:Prop}[Decidable P]:((StrNat.toNat (h:=h) (List.replicate (List.length y.rep) x.rep).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x.rep) y.rep).flatten) % n ^ (List.length x.rep * List.length y.rep - 1) + if P then 0 else 1) < n ^ (List.length x.rep * List.length y.rep - 1):=by{
            apply Nat.lt_of_le_of_lt (Nat.add_le_add_left Nat.ite_le_max _)
            simp
            apply Nat.succ_lt_of_lt_pred
            repeat rw[Nat.mul_comm y.rep.length] at han
            apply (Nat.lt_of_le_of_lt · han)
            apply Nat.le_of_eq
            rw[Nat.add_mod]
            apply Nat.mod_eq_of_lt
            exact Nat.lt_of_lt_of_le han (Nat.pred_le _)
          }
          simp[Nat.not_le_of_gt han_lemma]
          rw[Nat.add_div (Nat.pow_pos (StrNat.n_pos h))]
          repeat rw[Nat.mul_comm y.rep.length] at han
          simp[Nat.not_le_of_lt (Nat.lt_of_lt_of_le han (Nat.pred_le _))]
          simp[Nat.mul_comm y.rep.length]
          simp[Nat.ne_zero_of_lt (StrNat.n_pos h)]
          apply Nat.ite_lt_of_max_lt
          simp[Nat.pow_gt_one_iff]
          apply And.intro (StrNat.n_gt1 h)
          apply Nat.lt_pred_of_succ_lt
          exact hxylen_lemma
        }
        | inr han => {
          have han_lemma:StrNat.toNat (h:=h) ((List.replicate (List.length y.rep) x.rep).flatten.rotate (List.length y.rep * List.length x.rep - 1)) + StrNat.toNat (h:=h) ((List.replicate (List.length x.rep) y.rep).flatten.rotate (List.length x.rep * List.length y.rep - 1)) < n ^ (List.length x.rep * List.length y.rep) ↔ ((List.replicate (List.length y.rep) x.rep).flatten.getLast (by{simp; simp[x.rep_not_nil, y.rep_not_nil]})).val + ((List.replicate (List.length x.rep) y.rep).flatten.getLast (by{simp; simp[x.rep_not_nil, y.rep_not_nil]})).val < n:=by{
            rw[←Fin.toNat_eq_val, StrNat.getLast_toNat (h:=h)]
            rw[←Fin.toNat_eq_val, StrNat.getLast_toNat (h:=h)]
            rw[←hyxlen, ←hxylen, StrNat.rotate_neg_one_toNat (h:=h), StrNat.rotate_neg_one_toNat (h:=h)]
            repeat rw[Nat.mul_comm y.rep.length]
            rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _ ), Nat.add_comm (_ % _)]
            rw[Nat.mul_mod_pow_eq_mod_pow_pred_mul, Nat.mul_mod_pow_eq_mod_pow_pred_mul, ←Nat.add_mul]
            simp[han]
            rw[Nat.mul_div_pow_eq_div_pow_pred (StrNat.n_pos h) (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))]
            rw[Nat.mul_div_pow_eq_div_pow_pred (StrNat.n_pos h) (Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil))]
            apply Iff.intro
            · {
              intro h_intro
              apply Nat.lt_of_not_le
              intro h_intro'
              apply Nat.not_le_of_lt h_intro
              apply (Nat.le_trans · (Nat.add_le_add_right h_intro' _))
              rw[Nat.add_comm n]
              rw[←Nat.succ_mul]
              simp
              rw[Nat.sub_add_cancel (Nat.pow_pos (StrNat.n_pos h))]
              rw[←Nat.pow_succ]
              simp
              rw[Nat.sub_add_cancel (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))]
              rw[Nat.mul_comm]
            }
            · {
              intro h_intro
              rw[Nat.sub_mul, Nat.one_mul, Nat.add_comm _ (_ - _)]
              apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left h_intro _)
              rw[←Nat.pow_succ]
              simp
              rw[Nat.sub_add_cancel (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))]
              rw[Nat.sub_add_cancel, Nat.mul_comm]
              apply Nat.le_pow
              exact Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil)
            }
          }
          simp[han_lemma]
          cases lt_or_ge (((List.replicate (List.length y.rep) x.rep).flatten.getLast (by{simp; simp[x.rep_not_nil, y.rep_not_nil]})).val + ((List.replicate (List.length x.rep) y.rep).flatten.getLast (by{simp; simp[x.rep_not_nil, y.rep_not_nil]})).val) n with
          | inl han' => {
            simp[han']
            rw[Nat.add_div (Nat.pow_pos (StrNat.n_pos h))]
            simp[Nat.mul_comm y.rep.length]
            simp[Nat.mul_comm y.rep.length] at han
            rw[han]
            apply Nat.pred_lt_of_lt (Nat.pow_pos (StrNat.n_pos h))
          }
          | inr han' => {
            simp[Nat.not_lt_of_ge han']
            rw[Nat.add_div (Nat.pow_pos (StrNat.n_pos h)), Nat.add_div (Nat.pow_pos (StrNat.n_pos h))]
            repeat rw[Nat.add_assoc]
            simp[Nat.mul_comm y.rep.length]
            simp[Nat.mul_comm y.rep.length] at han
            simp[han]
            have han'_lemma:=(Nat.pred_lt_of_lt (Nat.pow_pos (StrNat.n_pos h) (n:=x.rep.length * y.rep.length - 1)))
            simp at han'_lemma
            simp[Nat.not_le_of_lt han'_lemma]
            cases lt_or_eq_of_le (Nat.succ_le_of_lt (Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil))) with
            | inl han'' => {
              have han''_lemma : 1 < n ^ (x.rep.length * y.rep.length - 1):=by{
                simp[Nat.pow_gt_one_iff]
                apply And.intro (StrNat.n_gt1 h)
                apply Nat.lt_pred_of_succ_lt
                exact han''
              }
              rw[Nat.div_eq_zero_iff.mpr (Or.inr han''_lemma)]
              simp
              rw[Nat.add_mod, han, Nat.sub_one_mod]
              rw[Nat.mod_eq_of_lt han''_lemma]
              rw[Nat.sub_add_cancel (Nat.pow_pos (StrNat.n_pos h))]
            }
            | inr han'' => {
              simp[han''.symm, Nat.mod_one]
            }
          }
        }
      }
      | inr han => {
        have hxylen_lemma:x.rep.length * y.rep.length > 1:=by{
          have hxylen_lemma:x.rep.length * y.rep.length > 0:=Nat.mul_pos (List.length_pos_of_ne_nil x.rep_not_nil) (List.length_pos_of_ne_nil y.rep_not_nil)
          match hxylen_lemma':x.rep.length * y.rep.length with
          | _ + 2 => simp
          | 1 => {
            repeat rw[Nat.mul_comm y.rep.length] at han
            simp[hxylen_lemma', Nat.mod_one] at han
          }
          | 0 => simp[hxylen_lemma'] at hxylen_lemma
        }
        have hyxlen_lemma:y.rep.length * x.rep.length > 1:=Nat.mul_comm _ _ ▸ hxylen_lemma
        simp[Nat.not_lt_of_ge han]
        have han':StrNat.toNat (h:=h) ((List.replicate (List.length y.rep) x.rep).flatten.rotate (List.length y.rep * List.length x.rep - 1)) + StrNat.toNat (h:=h) ((List.replicate (List.length x.rep) y.rep).flatten.rotate (List.length x.rep * List.length y.rep - 1)) ≥ n ^ (List.length x.rep * List.length y.rep):=by{
          rw[←hyxlen, ←hxylen]
          rw[StrNat.rotate_neg_one_toNat, StrNat.rotate_neg_one_toNat]
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ * _ % _), Nat.add_comm (_ * _ % _)]
          rw[Nat.mul_mod_pow_eq_mod_pow_pred_mul, Nat.mul_mod_pow_eq_mod_pow_pred_mul]
          rw[←Nat.add_mul]
          apply Nat.le_add_left_of_le
          have han':=Nat.mul_le_mul_right n han
          rw[←Nat.pow_succ] at han'
          simp at han'
          rw[Nat.sub_add_cancel (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))] at han'
          nth_rw 1 [Nat.mul_comm y.rep.length] at han'
          simp
          exact han'
        }
        simp[Nat.not_lt_of_ge han']
        symm
        have han_0:((StrNat.toNat (h:=h) (List.replicate (List.length y.rep) x.rep).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x.rep) y.rep).flatten) % n ^ (List.length x.rep * List.length y.rep - 1) + (if ((List.replicate (List.length y.rep) x.rep).flatten.getLast (by{simp; simp[x.rep_not_nil, y.rep_not_nil]})).val + ((List.replicate (List.length x.rep) y.rep).flatten.getLast (by{simp; simp[x.rep_not_nil, y.rep_not_nil]})).val + 1 < n then 0 else 1) % n ^ (List.length x.rep * List.length y.rep - 1)) < n ^ (List.length x.rep * List.length y.rep - 1):=by{
          rw[apply_ite (· % _)]
          simp
          rw[Nat.mod_eq_of_lt (a:=1) (by{
            simp[Nat.pow_gt_one_iff]
            apply And.intro (StrNat.n_gt1 h)
            apply Nat.lt_pred_of_succ_lt
            exact hxylen_lemma
          })]
          apply Nat.lt_of_le_of_lt (Nat.add_le_add_left Nat.ite_le_max _)
          simp
          apply Nat.succ_lt_of_lt_pred
          rw[Nat.add_mod]
          apply Nat.lt_add_lt_mod_lt_pred_of_ge
          · exact Nat.mod_lt _ (Nat.pow_pos (StrNat.n_pos h))
          · exact Nat.mod_lt _ (Nat.pow_pos (StrNat.n_pos h))
          · {
            rw[Nat.mul_comm y.rep.length] at han
            exact han
          }
        }
        rw[Nat.add_div (Nat.pow_pos (StrNat.n_pos h))]
        simp[Nat.not_le_of_lt han_0]
        rw[Nat.add_div (Nat.pow_pos (StrNat.n_pos h))]
        nth_rw 1 [Nat.mul_comm y.rep.length] at han
        nth_rw 1 [Nat.mul_comm y.rep.length] at han
        simp[han]
        simp[Nat.mul_comm y.rep.length]
        simp[Nat.ne_zero_of_lt (StrNat.n_pos h)]
        apply Nat.ite_lt_of_max_lt
        simp[Nat.pow_gt_one_iff]
        apply And.intro (StrNat.n_gt1 h)
        apply Nat.lt_pred_of_succ_lt
        exact hxylen_lemma
      }
    }
    · {
      apply congrArg (StrNat.add' _ _ ·)
      rw[Digit.half_add_carry_eq_ite]
      simp
      apply ite_iff
      have hxll:=List.replicate_flatten_getLast_eq x.rep_not_nil (Nat.ne_zero_of_lt (List.length_pos_of_ne_nil y.rep_not_nil))
      have hyll:=List.replicate_flatten_getLast_eq y.rep_not_nil (Nat.ne_zero_of_lt (List.length_pos_of_ne_nil x.rep_not_nil))
      rw[←hxll, ←hyll]
      have ih_1:=StrNat.add_carry_iff_of_length_eq (h:=h) (x:=(List.replicate y.rep.length x.rep).flatten) (y:=(List.replicate x.rep.length y.rep).flatten) (hx:=by{
        simp
        rw[List.replicate_flatten_eq_nil_iff]
        simp[x.rep_not_nil, y.rep_not_nil]
      }) (by{simp; rw[Nat.mul_comm]})
      simp at ih_1
      apply Iff.symm
      nth_rw 1 [Nat.mul_comm x.rep.length]
      apply ih_1.trans
      cases lt_or_ge (StrNat.toNat (h:=h) (List.replicate (List.length y.rep) x.rep).flatten % n ^ (List.length y.rep * List.length x.rep - 1) + StrNat.toNat (h:=h) (List.replicate (List.length x.rep) y.rep).flatten % n ^ (List.length x.rep * List.length y.rep - 1)) (n ^ (List.length y.rep * List.length x.rep - 1)) with
      | inl hlt => {
        cases lt_or_ge (StrNat.toNat (List.replicate (List.length y.rep) (List.rotate x.rep (List.length x.rep - 1))).flatten + StrNat.toNat (List.replicate (List.length x.rep) (List.rotate y.rep (List.length y.rep - 1))).flatten) (n ^ (List.length x.rep * List.length y.rep)) with
        | inl hlt' => {
          simp[hlt, hlt']
        }
        | inr hlt' => {
          have hlt'':((List.replicate y.rep.length x.rep).flatten.getLast (by{simp[x.rep_not_nil, y.rep_not_nil]})).val + ((List.replicate x.rep.length y.rep).flatten.getLast (by{simp[x.rep_not_nil, y.rep_not_nil]})).val ≥ n:=by{
            rw[List.replicate_rotate_neg_one_flatten_comm] at hlt'
            rw[List.replicate_rotate_neg_one_flatten_comm] at hlt'
            have hxl:(List.replicate (List.length y.rep) x.rep).flatten.length = y.rep.length * x.rep.length:=by{simp}
            have hyl:(List.replicate (List.length x.rep) y.rep).flatten.length = x.rep.length * y.rep.length:=by{simp}
            rw[←hxl] at hlt'
            nth_rw 2 [←hyl] at hlt'
            rw[StrNat.rotate_neg_one_toNat (h:=h), StrNat.rotate_neg_one_toNat (h:=h)] at hlt'
            rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _)] at hlt'
            rw[Nat.mul_mod_pow_eq_mod_pow_pred_mul] at hlt'
            rw[Nat.mul_mod_pow_eq_mod_pow_pred_mul] at hlt'
            rw[←Nat.add_mul] at hlt'
            have hlt'':=Nat.mul_le_mul_right n (Nat.le_pred_of_lt hlt)
            apply Nat.le_of_not_lt
            intro hlt'''
            apply Nat.not_lt_of_le hlt'
            have hlt'''':=Nat.add_lt_add_of_lt_of_le hlt''' hlt''
            rw[←Fin.toNat_eq_val, StrNat.getLast_eq_mul_div_pow (h:=h) (hx:=by{simp; rw[List.replicate_flatten_eq_nil_iff];simp[x.rep_not_nil, y.rep_not_nil]})] at hlt''''
            rw[←Fin.toNat_eq_val, StrNat.getLast_eq_mul_div_pow (h:=h) (hx:=by{simp; rw[List.replicate_flatten_eq_nil_iff];simp[x.rep_not_nil, y.rep_not_nil]})] at hlt''''
            rw[Nat.add_comm (_ % _)]
            simp at hlt''''
            simp
            repeat rw[Nat.mul_comm x.rep.length] at hlt''''
            repeat rw[Nat.mul_comm x.rep.length]
            apply Nat.lt_of_lt_of_le hlt''''
            simp[Nat.sub_mul, ←Nat.pow_succ, Nat.add_comm n]
            rw[Nat.sub_add_cancel (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))]
            rw[Nat.sub_add_cancel (by{
              apply Nat.le_pow
              exact Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil)
            })]
          }
          simp[apply_ite Fin.val]
          rw[←Nat.not_le]
          rw[not_iff_comm]
          simp
          simp[Nat.le_add_right_of_le hlt'']
        }
      }
      | inr hlt => {
        have hlt':n ^ (List.length x.rep * List.length y.rep) ≤ StrNat.toNat (h:=h) (List.replicate (List.length y.rep) (List.rotate x.rep (List.length x.rep - 1))).flatten + StrNat.toNat (h:=h) (List.replicate (List.length x.rep) (List.rotate y.rep (List.length y.rep - 1))).flatten:=by{
          rw[List.replicate_rotate_neg_one_flatten_comm]
          rw[List.replicate_rotate_neg_one_flatten_comm]
          have hxl:(List.replicate (List.length y.rep) x.rep).flatten.length = y.rep.length * x.rep.length:=by{simp}
          have hyl:(List.replicate (List.length x.rep) y.rep).flatten.length = x.rep.length * y.rep.length:=by{simp}
          rw[←hxl]
          nth_rw 2 [←hyl]
          rw[StrNat.rotate_neg_one_toNat, StrNat.rotate_neg_one_toNat]
          rw[Nat.add_right_comm, ←Nat.add_assoc, Nat.add_assoc _ (_ % _)]
          rw[Nat.mul_mod_pow_eq_mod_pow_pred_mul, Nat.mul_mod_pow_eq_mod_pow_pred_mul]
          rw[←Nat.add_mul]
          apply (Nat.le_trans · (Nat.le_add_left _ _))
          rw[Nat.mul_comm, ←Nat.sub_add_cancel (Nat.mul_pos (List.length_pos_of_ne_nil y.rep_not_nil) (List.length_pos_of_ne_nil x.rep_not_nil))]
          simp
          rw[Nat.pow_succ]
          apply Nat.mul_le_mul_right
          rw[Nat.add_comm]
          exact hlt
        }
        simp[Nat.not_lt_of_ge hlt, Nat.not_lt_of_ge hlt']
      }
    }
  }
  · {
    repeat rw[List.replicate_rotate_neg_one_flatten_comm]
    repeat rw[Nat.mul_comm y.rep.length]

    have hxl_lemma:(List.replicate y.rep.length x.rep).flatten.length = x.rep.length * y.rep.length:=by{
      simp
      rw[Nat.mul_comm]
    }
    repeat rw[←hxl_lemma]
    have hxyl:(List.replicate (List.length y.rep) x.rep).flatten.length = (List.replicate (List.length x.rep) y.rep).flatten.length:=by{simp; apply Nat.mul_comm}
    have ha_lemma:=StrNat.add'_rotate_neg_one_take_comm_of_length_eq (h:=h) hxyl
    simp at ha_lemma
    simp
    rw[←ha_lemma]
    apply congrArg (List.take _)
    repeat rw[Nat.mul_comm y.rep.length]
  }
}
theorem add_rotateLeft_one_cycEq_comm_of_exp_eq{x y:CycDec n h}(hxye:x.exp = y.exp):((x.rotateLeft 1).add (y.rotateLeft 1)).cycEq ((x.add y).rotateLeft 1):=by{
  rw[add_rotateLeft_one_comm_of_exp_eq hxye]
  apply cycEq_refl
}
theorem add_exp_eq_cycEq_rotateLeft_one_add{x y:CycDec n h}(hxye:x.exp = y.exp):(x.add y).cycEq ((x.rotateLeft 1).add (y.rotateLeft 1)):=by{
  apply cycEq_symm
  apply cycEq_trans (add_rotateLeft_one_cycEq_comm_of_exp_eq hxye)
  apply rotateLeft_cycEq _ _
}
theorem add_exp_eq_cycEq_rotateLeft_add{x y:CycDec n h}{k:ℕ}(hxye:x.exp = y.exp):(x.add y).cycEq ((x.rotateLeft k).add (y.rotateLeft k)):=by{
  induction k with
  | zero => simp; apply cycEq_refl
  | succ k' ih => {
    apply cycEq_trans ih
    rw[rotateLeft_rotateLeft, rotateLeft_rotateLeft]
    apply add_exp_eq_cycEq_rotateLeft_one_add
    simp[hxye]
  }
}
theorem add_exp_eq_cycEq_rotateLeftTo_add{x y:CycDec n h}{t:ℤ}(hxye:x.exp = y.exp):(x.add y).cycEq ((x.rotateLeftTo t).add (y.rotateLeftTo t)):=by{
  unfold rotateLeftTo
  rw[←hxye]
  apply add_exp_eq_cycEq_rotateLeft_add
  exact hxye
}
theorem add_cycEq_congr{x₁ y₁ x₂ y₂:CycDec n h}(hx:x₁.cycEq x₂)(hy:y₁.cycEq y₂):(x₁.add y₁).cycEq (x₂.add y₂):=by{
  rw[add_eq_rotateLeftTo_min_add (x:=x₁)]
  rw[add_eq_rotateLeftTo_min_add (x:=x₂)]
  apply cycEq_trans (add_exp_eq_cycEq_rotateLeftTo_add (by{simp}) (t:=min (min x₁.exp y₁.exp) (min x₂.exp y₂.exp)))
  apply cycEq_symm
  apply cycEq_trans (add_exp_eq_cycEq_rotateLeftTo_add (by{simp}) (t:=min (min x₁.exp y₁.exp) (min x₂.exp y₂.exp)))
  apply cycEq_symm
  apply add_cycEq_congr_of_exp_eq
  · {
    apply cycEq_trans (rotateLeft_cycEq _ _)
    apply cycEq_trans (rotateLeft_cycEq _ _)
    apply cycEq_symm
    apply cycEq_trans (rotateLeft_cycEq _ _)
    apply cycEq_trans (rotateLeft_cycEq _ _)
    exact cycEq_symm hx
  }
  · {
    apply cycEq_trans (rotateLeft_cycEq _ _)
    apply cycEq_trans (rotateLeft_cycEq _ _)
    apply cycEq_symm
    apply cycEq_trans (rotateLeft_cycEq _ _)
    apply cycEq_trans (rotateLeft_cycEq _ _)
    exact cycEq_symm hy
  }
  · simp
  · simp
  · simp
}

end CycDec
