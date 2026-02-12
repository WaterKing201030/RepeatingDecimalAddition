import Ct4mathlib.Infdec.Cyc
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

theorem Int.natCast_eq{x y:ℕ}:(x = y) = ((x:ℤ) = (y:ℤ)):=by{simp}

theorem Rat.isInt_of_add{x y:ℚ}(hx:x.isInt)(hy:y.isInt):(x + y).isInt:=by{
  match x, y with
  | ⟨x0, x1, hx0, hx1⟩, ⟨y0, y1, hy0, hy1⟩ => {
    simp[Rat.add_def]
    simp[Rat.isInt] at *
    simp[normalize]
    simp[hx, hy]
  }
}
theorem Rat.isInt_of_neg{x:ℚ}(hx:x.isInt):(-x).isInt:=by{
  match x with
  | ⟨x0, x1, hx0, hx1⟩ => {
    simp[Rat.neg_def]
    simp[Rat.isInt] at *
    simp[hx]
  }
}
theorem Rat.isInt_of_sub{x y:ℚ}(hx:x.isInt)(hy:y.isInt):(x - y).isInt:=by{
  rw[sub_eq_add_neg]
  apply isInt_of_add hx
  exact isInt_of_neg hy
}
theorem Rat.intCast_natCast{x:ℕ}:(x:ℚ) = (x:ℤ):=by{simp}
theorem Rat.natCast_mul{x y:ℕ}:((x:ℚ) * (y:ℚ)) = (x * y:ℕ):=by{
  have h1:=Int.natCast_mul x y
  have h2:=Rat.intCast_mul x y
  rw[←h1] at h2
  repeat rw[←Rat.intCast_natCast] at h2
  exact h2.symm
}

theorem Int.gt_neg_one_lt_one{x:ℤ}(hn:x > -1)(hp:x < 1):x = 0:=by{
  match x with
  | Int.ofNat 0 => simp
  | Int.ofNat (n + 1) => simp at hp; have h:=not_lt_of_ge (Int.natCast_nonneg n); contradiction
  | Int.negSucc n => simp at hn; have h:=not_lt_of_ge (Int.natCast_nonneg n); contradiction
}

theorem Rat.intCast_lt{x y:ℤ}:(x < y) = ((x:ℚ) < (y:ℚ)):=by{
  simp
  rw[Rat.lt_def]
  simp[Rat.intCast_den]
}
theorem Rat.natCast_eq{x y:ℕ}:((x:ℚ) = (y:ℚ)) = (x = y):=by{simp}

theorem Rat.intCast_gt_neg_one_lt_one{x:ℤ}(hn:(x:ℚ) > -1)(hp:(x:ℚ) < 1):x = 0:=by{
  have hn':(-1:ℤ) < (x:ℚ):=by{simp; exact hn}
  have hn'':x >-1:=by{rw[←intCast_lt] at hn'; exact hn'}
  have hp':(x:ℚ) < (1:ℤ):=by{simp; exact hp}
  have hp'':x < 1:=by{rw[←intCast_lt] at hp'; exact hp'}
  exact Int.gt_neg_one_lt_one hn'' hp''
}

theorem Rat.int_add_dec_eq{m n:ℤ}{x y:ℚ}(hx0:x ≥ 0)(hx1:x < 1)(hy0:y ≥ 0)(hy1:y < 1)(hxy:m + x = n + y):m = n ∧ x = y:=by{
  have hxy':↑m - ↑n = y - x:=by{
    rw[sub_eq_iff_eq_add]
    rw[add_comm, ←add_sub_assoc, eq_sub_iff_add_eq]
    exact hxy
  }
  have hx1':-x > -1:=by{simp; exact hx1}
  have hy1':-y > -1:=by{simp; exact hy1}
  have hxy'0:(m:ℚ) - ↑n > -1:=by{
    rw[hxy']
    simp
    apply lt_of_lt_of_le hx1
    simp
    exact hy0
  }
  have hxy'1:(m:ℚ) - ↑n < 1:=by{
    rw[hxy']
    rw[sub_lt_iff_lt_add]
    apply lt_of_lt_of_le hy1
    simp
    exact hx0
  }
  have hm:(m:ℚ).isInt:=by{simp[Rat.isInt]}
  have hn:(n:ℚ).isInt:=by{simp[Rat.isInt]}
  rw[←intCast_sub] at hxy'0 hxy'1
  have hxy'2:=intCast_gt_neg_one_lt_one hxy'0 hxy'1
  rw[sub_eq_zero] at hxy'2
  simp[hxy'2] at hxy'
  symm at hxy'
  rw[sub_eq_zero] at hxy'
  simp[hxy'2, hxy']
}
theorem Rat.nat_add_dec_eq{m n:ℕ}{x y:ℚ}(hx0:x ≥ 0)(hx1:x < 1)(hy0:y ≥ 0)(hy1:y < 1)(hxy:m + x = n + y):m = n ∧ x = y:=by{
  have h:(m:ℤ) + x = (n:ℤ) + y:=by{
    simp
    exact hxy
  }
  have h':=int_add_dec_eq hx0 hx1 hy0 hy1 h
  simp at h'
  exact h'
}
theorem Rat.int_add_dec_eq_int{m n:ℤ}{x:ℚ}(hx0:x ≥ 0)(hx1:x < 1)(hmn:m + x = n):m = n ∧ x = 0:=by{
  have ih:=Rat.int_add_dec_eq hx0 hx1 (y:=0) (m:=m) (n:=n) (by{simp}) (by{simp}) (by{simp; exact hmn})
  exact ih
}
theorem Rat.nat_add_dec_eq_nat{m n:ℕ}{x:ℚ}(hx0:x ≥ 0)(hx1:x < 1)(hmn:m + x = n):m = n ∧ x = 0:=by{
  have ih:=Rat.int_add_dec_eq_int hx0 hx1 hmn
  simp at ih
  exact ih
}
theorem Rat.natCast_add_one{m:ℕ}:(m:ℚ) + (1:ℚ) = (m + 1:ℕ):=by{simp}
@[simp] theorem Rat.natCast_ne_zero{m:ℕ}:((m:ℚ) ≠ (0:ℚ)) = (m ≠ 0):=by{simp}
theorem Rat.natCast_add{m n:ℕ}:(m:ℚ) + (n:ℚ) = (m + n:ℕ):=by{simp}
theorem Rat.natCast_pow{m n:ℕ}:(m:ℚ) ^ n = (m ^ n:ℕ):=by{simp}
theorem Rat.natCast_sub{m n:ℕ}(hmn:m ≥ n):(m:ℚ) - (n:ℚ) = (m - n:ℕ):=by{simp[hmn]}
theorem Rat.natCast_sub_one{m:ℕ}(hm:m > 0):(m:ℚ) - (1:ℚ) = (m - 1:ℕ):=by{simp[hm]}
theorem Rat.natCast_pow_pred{n k:ℕ}(hn:n > 0):(n:ℚ) ^ k - 1 = (n ^ k - 1:ℕ):=by{
  rw[natCast_pow]
  rw[natCast_sub_one]
  exact Nat.pow_pos hn
}

namespace CycDec

variable {n:Nat}
variable {h:n ≥ 2}

inductive realEq:CycDec n h → CycDec n h → Prop
| of_cycEq{x y:CycDec n h}(hxy:x.cycEq y):x.realEq y
| sub_one(p:StrNat n h)(e:ℤ):realEq ⟨p,[⟨n - 1, by{apply Nat.pred_lt_self; simp; exact StrNat.n_pos h}⟩],e,by{simp}⟩ ⟨p.add [⟨1, StrNat.n_gt1 h⟩], [⟨0, StrNat.n_pos h⟩], e, by{simp}⟩
| symm{x y:CycDec n h}(hxy:x.realEq y):y.realEq x
| trans{x y z:CycDec n h}(hxy:x.realEq y)(hyz:y.realEq z):x.realEq z

theorem toRatEq_of_realEq{x y:CycDec n h}(hxy:x.realEq y):x.toRat = y.toRat:=by{
  induction hxy with
  | of_cycEq hxy => exact toRatEq_of_cycEq hxy
  | symm hxy ih => exact ih.symm
  | trans hxy hyz ihxy ihyz => exact ihxy.trans ihyz
  | sub_one p e => {
    simp[toRat]
    apply Or.inl
    rw[div_eq_iff_mul_eq]
    · {
      simp
      simp[Nat.cast_sub (by{apply Nat.succ_le_of_lt; exact StrNat.n_pos h}:1 ≤ n)]
    }
    · {
      rw[sub_ne_zero]
      simp
      apply Nat.ne_of_gt
      exact StrNat.n_gt1 h
    }
  }
}

theorem realEq_of_toRatEq{x y:CycDec n h}(hxy:x.toRat = y.toRat):x.realEq y:=by{
  let x':=x.rotateLeftTo (min x.exp y.exp)
  let y':=y.rotateLeftTo (min x.exp y.exp)
  have hxx:x.cycEq x':=by{apply cycEq_symm; apply rotateLeft_cycEq}
  have hyy:y.cycEq y':=by{apply cycEq_symm; apply rotateLeft_cycEq}
  let x'':CycDec n h:=⟨x'.pre, x'.rep.minimalPeriod, x'.exp, by{simp; exact x'.rep_not_nil}⟩
  let y'':CycDec n h:=⟨y'.pre, y'.rep.minimalPeriod, y'.exp, by{simp; exact y'.rep_not_nil}⟩
  have hxx':x'.cycEq x'':=by{unfold x''; simp[cycEq]; unfold StrNat.natEq StrNat.cycleEq; simp}
  have hyy':y'.cycEq y'':=by{unfold y''; simp[cycEq]; unfold StrNat.natEq StrNat.cycleEq; simp}
  apply realEq.trans (realEq.of_cycEq hxx)
  apply realEq.trans (realEq.of_cycEq hxx')
  apply (realEq.trans · (realEq.symm (realEq.of_cycEq hyy)))
  apply (realEq.trans · (realEq.symm (realEq.of_cycEq hyy')))
  simp[toRatEq_of_cycEq hxx, toRatEq_of_cycEq hxx', toRatEq_of_cycEq hyy, toRatEq_of_cycEq hyy'] at hxy
  unfold x'' y'' at hxy
  simp[toRat] at hxy
  have hxye:x'.exp = y'.exp:=by{unfold x' y';simp}
  simp[hxye] at hxy
  have hxy_lemma:(n:ℚ) ^ y'.exp ≠ 0:=by{
    apply zpow_ne_zero
    simp
    apply Nat.ne_zero_iff_zero_lt.mpr
    exact StrNat.n_pos h
  }
  simp[hxy_lemma] at hxy
  have hxy'_lemma{k:ℕ}(hk:k > 0):(n : ℚ) ^ k - 1 = (n ^ k - 1:ℕ):=by{
    rw[Nat.cast_sub]
    · simp
    · apply Nat.succ_le_of_lt; apply Nat.pow_pos; exact StrNat.n_pos h
  }
  have hx:x'.rep.minimalPeriod.length > 0:=by{apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact x'.rep_not_nil}
  have hy:y'.rep.minimalPeriod.length > 0:=by{apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact y'.rep_not_nil}
  simp[hxy'_lemma hx, hxy'_lemma hy] at hxy
  have hx':x'.rep.minimalPeriod.toNat ≤ n ^ x'.rep.minimalPeriod.length - 1:=by{apply Nat.le_pred_of_lt; apply StrNat.toNat_lt_pow}
  have hy':y'.rep.minimalPeriod.toNat ≤ n ^ y'.rep.minimalPeriod.length - 1:=by{apply Nat.le_pred_of_lt; apply StrNat.toNat_lt_pow}
  cases lt_or_eq_of_le hx' with
  | inl hx' => {
    cases lt_or_eq_of_le hy' with
    | inl hy' => {
      have hx'':(x'.rep.minimalPeriod.toNat:ℚ) / (n ^ List.length x'.rep.minimalPeriod - 1:ℕ) < 1:=by{
        rw[div_lt_iff₀]
        · simp; exact hx'
        · simp; apply Nat.sub_pos_of_lt; simp[Nat.pow_gt_one_iff]; exact ⟨StrNat.n_gt1 h, hx⟩
      }
      have hx''':(x'.rep.minimalPeriod.toNat:ℚ) / (n ^ List.length x'.rep.minimalPeriod - 1:ℕ) ≥ 0:=by{
        apply div_nonneg
        · simp
        · simp
      }
      have hy'':(y'.rep.minimalPeriod.toNat:ℚ) / (n ^ List.length y'.rep.minimalPeriod - 1:ℕ) < 1:=by{
        rw[div_lt_iff₀]
        · simp; exact hy'
        · simp; apply Nat.sub_pos_of_lt; simp[Nat.pow_gt_one_iff]; exact ⟨StrNat.n_gt1 h, hy⟩
      }
      have hy''':(y'.rep.minimalPeriod.toNat:ℚ) / (n ^ List.length y'.rep.minimalPeriod - 1:ℕ) ≥ 0:=by{
        apply div_nonneg
        · simp
        · simp
      }
      have ih:=Rat.int_add_dec_eq hx''' hx'' hy''' hy'' hxy
      apply realEq.of_cycEq
      unfold cycEq
      unfold x'' y''
      simp[hxye]
      unfold StrNat.natEq
      apply And.intro (Int.natCast_eq ▸ ih.left)
      apply StrNat.cycleEq_of_not_nil_ratEq
      · simp; exact x'.rep_not_nil
      · simp; exact y'.rep_not_nil
      · {
        have ih':=ih.right
        rw[div_eq_iff_mul_eq] at ih'
        · {
          rw[mul_comm, ←mul_div_assoc] at ih'
          rw[div_eq_iff_mul_eq] at ih'
          · {
            repeat rw[Rat.natCast_mul] at ih'
            rw[Rat.natCast_eq] at ih'
            rw[ih', Nat.mul_comm]
          }
          · simp; apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; exact ⟨StrNat.n_gt1 h, List.length_pos_of_ne_nil (by{simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact y'.rep_not_nil})⟩
        }
        · simp; apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; exact ⟨StrNat.n_gt1 h, List.length_pos_of_ne_nil (by{simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact x'.rep_not_nil})⟩
      }
    }
    | inr hy' =>  {
      rw[←hy'] at hxy
      rw[div_self] at hxy
      · {
        rw[Rat.natCast_add_one] at hxy
        have hxy':=Rat.nat_add_dec_eq_nat (by{
          simp
          rw[le_div_iff₀ (G₀:=ℚ) (a:=0) (b:=x'.rep.minimalPeriod.toNat)]
          · simp
          · simp; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; apply And.intro (StrNat.n_gt1 h); apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact x'.rep_not_nil
        }) (by{
          refine lt_of_mul_lt_mul_right (α:=ℚ) (a:=n ^ x'.rep.minimalPeriod.length - 1) (by{
            simp
            have h':=div_mul_cancel₀ (G₀:=ℚ) (a:=x'.rep.minimalPeriod.toNat) (b:=(n ^ x'.rep.minimalPeriod.length - 1:ℕ)) (by{
              simp
              apply Nat.ne_zero_iff_zero_lt.mpr
              apply Nat.lt_pred_of_succ_lt
              simp[Nat.pow_gt_one_iff]
              apply And.intro (StrNat.n_gt1 h)
              apply List.length_pos_of_ne_nil
              simp
              rw[StrNat.minimalPeriod_eq_nil_iff]
              exact x'.rep_not_nil
            })
            have hx'':(x'.rep.minimalPeriod.toNat:ℚ) < (n ^ x'.rep.minimalPeriod.length - 1:ℕ):=by{simp; exact hx'}
            rw[←h'] at hx''
            rw[hxy'_lemma]
            · exact hx''
            · apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact x'.rep_not_nil
          }) (by{
            rw[hxy'_lemma]
            · simp
            · apply List.length_pos_of_ne_nil;simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact x'.rep_not_nil
          })
        }) hxy
        simp at hxy'
        have h1:=realEq.sub_one y'.pre y'.exp
        have h2:=realEq.trans (x:=y') (by{
          apply realEq.of_cycEq
          unfold cycEq
          simp
          simp[StrNat.natEq_refl]
          unfold StrNat.cycleEq
          simp
          apply Or.resolve_left (a:=y'.rep = [])
          · {
            rw[←StrNat.minimalPeriod_idemp]
            rw[←StrNat.minimalPeriod_eq_nil_iff]
            apply StrNat.toNat_eq_pow_pred_iff_eq_nil_or_minimalPeriod_eq_last.mp
            exact hy'
          }
          · exact y'.rep_not_nil
        }) h1
        have h3:=realEq.trans (z:=x') h2 (by{
          apply realEq.of_cycEq
          unfold cycEq
          simp[hxye]
          simp[←hxye]
          unfold StrNat.natEq
          simp[hxy']
          apply StrNat.cycleEq_symm
          unfold StrNat.cycleEq
          apply Or.resolve_left (a:=x'.rep = [])
          · {
            simp
            rw[←StrNat.minimalPeriod_idemp]
            rw[←StrNat.minimalPeriod_eq_nil_iff]
            apply StrNat.toNat_eq_zero_iff_eq_nil_or_minimalPeriod_eq_zero.mp
            apply hxy'.right.resolve_right
            apply Nat.ne_zero_iff_zero_lt.mpr
            apply Nat.lt_pred_of_succ_lt
            simp[Nat.pow_gt_one_iff]
            apply And.intro (StrNat.n_gt1 h)
            apply List.length_pos_of_ne_nil
            simp
            rw[StrNat.minimalPeriod_eq_nil_iff]
            exact x'.rep_not_nil
          }
          · exact x'.rep_not_nil
        })
        apply realEq.trans (realEq.symm (realEq.of_cycEq hxx'))
        apply realEq.trans (realEq.symm h3)
        exact realEq.of_cycEq hyy'
      }
      · simp; rw[hy']; apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; apply And.intro (StrNat.n_gt1 h); apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact y'.rep_not_nil
    }
  }
  | inr hx' => cases lt_or_eq_of_le hy' with
    | inl hy' => {
      rw[←hx'] at hxy
      rw[div_self] at hxy
      · {
        rw[Rat.natCast_add_one] at hxy
        have hxy:=hxy.symm
        have hxy':=Rat.nat_add_dec_eq_nat (by{
          simp
          rw[le_div_iff₀ (G₀:=ℚ) (a:=0) (b:=y'.rep.minimalPeriod.toNat)]
          · simp
          · simp; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; apply And.intro (StrNat.n_gt1 h); apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact y'.rep_not_nil
        }) (by{
          refine lt_of_mul_lt_mul_right (α:=ℚ) (a:=n ^ y'.rep.minimalPeriod.length - 1) (by{
            simp
            have h':=div_mul_cancel₀ (G₀:=ℚ) (a:=y'.rep.minimalPeriod.toNat) (b:=(n ^ y'.rep.minimalPeriod.length - 1:ℕ)) (by{
              simp
              apply Nat.ne_zero_iff_zero_lt.mpr
              apply Nat.lt_pred_of_succ_lt
              simp[Nat.pow_gt_one_iff]
              apply And.intro (StrNat.n_gt1 h)
              apply List.length_pos_of_ne_nil
              simp
              rw[StrNat.minimalPeriod_eq_nil_iff]
              exact y'.rep_not_nil
            })
            have hy'':(y'.rep.minimalPeriod.toNat:ℚ) < (n ^ y'.rep.minimalPeriod.length - 1:ℕ):=by{simp; exact hy'}
            rw[←h'] at hy''
            rw[hxy'_lemma]
            · exact hy''
            · apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact y'.rep_not_nil
          }) (by{
            rw[hxy'_lemma]
            · simp
            · apply List.length_pos_of_ne_nil;simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact y'.rep_not_nil
          })
        }) hxy
        simp at hxy'
        have h1:=realEq.sub_one x'.pre x'.exp
        have h2:=realEq.trans (x:=x') (by{
          apply realEq.of_cycEq
          unfold cycEq
          simp
          simp[StrNat.natEq_refl]
          unfold StrNat.cycleEq
          simp
          apply Or.resolve_left (a:=x'.rep = [])
          · {
            rw[←StrNat.minimalPeriod_idemp]
            rw[←StrNat.minimalPeriod_eq_nil_iff]
            apply StrNat.toNat_eq_pow_pred_iff_eq_nil_or_minimalPeriod_eq_last.mp
            exact hx'
          }
          · exact x'.rep_not_nil
        }) h1
        have h3:=realEq.trans (z:=y') h2 (by{
          apply realEq.of_cycEq
          unfold cycEq
          simp[hxye]
          unfold StrNat.natEq
          simp[hxy']
          apply StrNat.cycleEq_symm
          unfold StrNat.cycleEq
          apply Or.resolve_left (a:=y'.rep = [])
          · {
            simp
            rw[←StrNat.minimalPeriod_idemp]
            rw[←StrNat.minimalPeriod_eq_nil_iff]
            apply StrNat.toNat_eq_zero_iff_eq_nil_or_minimalPeriod_eq_zero.mp
            apply hxy'.right.resolve_right
            apply Nat.ne_zero_iff_zero_lt.mpr
            apply Nat.lt_pred_of_succ_lt
            simp[Nat.pow_gt_one_iff]
            apply And.intro (StrNat.n_gt1 h)
            apply List.length_pos_of_ne_nil
            simp
            rw[StrNat.minimalPeriod_eq_nil_iff]
            exact y'.rep_not_nil
          }
          · exact y'.rep_not_nil
        })
        apply realEq.trans (realEq.symm (realEq.of_cycEq hxx'))
        apply realEq.trans h3
        exact realEq.of_cycEq hyy'
      }
      · simp; rw[hx']; apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; apply And.intro (StrNat.n_gt1 h); apply List.length_pos_of_ne_nil; simp; rw[StrNat.minimalPeriod_eq_nil_iff]; exact x'.rep_not_nil
    }
    | inr hy' =>  {
      simp[←hx', ←hy'] at hxy
      have hx'':x'.rep.minimalPeriod.toNat ≠ 0:=by{simp[hx']; apply Nat.sub_ne_zero_of_lt;apply Nat.pow_gt_one_iff.mpr; apply And.intro (StrNat.n_gt1 h); exact hx}
      have hy'':y'.rep.minimalPeriod.toNat ≠ 0:=by{simp[hy']; apply Nat.sub_ne_zero_of_lt;apply Nat.pow_gt_one_iff.mpr; apply And.intro (StrNat.n_gt1 h); exact hy}
      rw[div_self (by{exact_mod_cast hx''}), div_self (by{exact_mod_cast hy''})] at hxy
      simp at hxy
      apply realEq.of_cycEq
      unfold cycEq x'' y''
      simp[hxye]
      apply And.intro hxy
      apply StrNat.cycleEq_of_not_nil_ratEq
      · simp; exact x'.rep_not_nil
      · simp; exact y'.rep_not_nil
      · rw[hx', hy', Nat.mul_comm]
    }
}

theorem realEq_iff_toRatEq{x y:CycDec n h}:x.realEq y = (x.toRat = y.toRat):=
  propext ⟨toRatEq_of_realEq, realEq_of_toRatEq⟩
@[inline] instance realEq.decidable:DecidableRel (realEq (h:=h)):=
  fun x y => by{rw[realEq_iff_toRatEq]; infer_instance}

end CycDec
