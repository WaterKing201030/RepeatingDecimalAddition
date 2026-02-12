import Ct4mathlib.Infdec.Digit
import Ct4mathlib.Infdec.Cycle
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Field.Basic

open Function

set_option linter.style.commandStart false
set_option linter.style.longLine false
set_option linter.style.show false

theorem Rat.nat_pos_pow_ge_1{n:Nat}(hn:n > 0)(a:ℕ):(n : ℚ) ^ a ≥ 1:=by{
  have h:=Nat.pow_pos hn (n:=a)
  have h':=Nat.succ_le_of_lt h
  exact_mod_cast h'
}
theorem Rat.nat_pos_pow_sub_one_cast{n:Nat}(hn:n > 0)(a:ℕ):(n : ℚ) ^ a - 1 = (n ^ a - 1:ℕ):=by{
  have h1:(n:ℚ) ^ a - 1 ≥ 0:=by{simp; exact nat_pos_pow_ge_1 hn _}
  have h2:(n:ℚ) ^ a = (n ^ a:ℕ):=by{simp}
  rw[h2]
  have h3:(n ^ a:ℕ) - (1:ℚ) = (n ^ a - 1:ℤ):=by{simp}
  rw[h3]
  have h4:(n ^ a - 1:ℤ) = (n ^ a - 1:ℕ):=by{
    have h1:((n : ℤ) ^ a) = (n ^ a: ℕ):=by{simp}
    rw[h1]
    rw[Int.ofNat_sub]
    · simp
    · exact_mod_cast (Nat.pow_pos hn)
  }
  rw[h4]
  simp
}

structure CycDec(n:Nat)(h:n ≥ 2) where
  pre:StrNat n h
  rep:StrNat n h
  exp:ℤ
  rep_not_nil:rep ≠ []

namespace CycDec

variable {n:Nat}
variable {h:n ≥ 2}

def toRat:CycDec n h → Rat
| ⟨p, r, e, _⟩ => (p.toNat + r.toNat / (n ^ r.length - 1:ℚ)) * ((n:ℚ) ^ e)

def ofNat':Nat → CycDec n h
| k => ⟨StrNat.ofNat' k, [⟨0, StrNat.n_pos h⟩], 0, by{simp}⟩

@[simp] theorem toRat_ofNat'{k:Nat}:(ofNat' (h:=h) k).toRat = k:=by{
  simp[toRat, OfNat.ofNat, ofNat']
  show (k + (0:ℚ) / (↑n - One.one)) * (n:ℚ) ^ (0:ℤ) = ↑k
  simp
}

def rotateLeft:Nat → CycDec n h → CycDec n h
| 0, c => c
| k + 1, ⟨p, r, e, hr⟩ => rotateLeft k ⟨r.getLast hr::p, r.rotate (r.length - 1), e - 1, by{rw[List.ne_nil_iff_length_pos]; simp; rw[←List.ne_nil_iff_length_pos]; exact hr}⟩

def rotateLeftTo(c:CycDec n h)(t:ℤ):CycDec n h:=
  rotateLeft (c.exp - t).toNat c

def cycEq(x y:CycDec n h):Prop:=
  let t:ℤ:=min x.exp y.exp
  let x':=rotateLeftTo x t
  let y':=rotateLeftTo y t
  StrNat.natEq x'.pre y'.pre ∧ StrNat.cycleEq x'.rep y'.rep
@[inline] instance cycEq.dec:DecidableRel (cycEq (h:=h)):=
  fun _ _ => instDecidableAnd

theorem cycEq_refl(x:CycDec n h):cycEq x x:=by{
  unfold cycEq
  simp[StrNat.natEq_refl, StrNat.cycleEq_refl]
}
theorem cycEq_symm{x y:CycDec n h}(h:cycEq x y):cycEq y x:=by{
  unfold cycEq at *
  have ⟨hl, hr⟩:=h
  rw[min_comm x.exp y.exp] at hl hr
  exact ⟨StrNat.natEq_symm hl, StrNat.cycleEq_symm hr⟩
}

@[simp] theorem rotateLeft_zero(x:CycDec n h):rotateLeft 0 x = x:=rfl
theorem rotateLeft_toRat(x:CycDec n h)(k:Nat):(rotateLeft k x).toRat = x.toRat:=by{
  induction k generalizing x with
  | zero => simp
  | succ k' ih => {
    match x with
    | ⟨p, r, e, hr⟩ => {
      unfold rotateLeft
      rw[ih]
      unfold toRat
      simp
      repeat rw[add_mul]
      rw[Rat.mul_comm ↑n ↑p.toNat]
      rw[mul_assoc]
      have h1:↑n * (n:ℚ) ^ (e - 1) = ↑n ^ e:=by{
        calc
        ↑n * (n:ℚ) ^ (e - 1) = (n:ℚ) ^ (1:ℤ) * (n:ℚ) ^ (e - 1) :=by{simp}
        _ = (n:ℚ) ^ (e - 1 + 1) := by{
          apply Eq.symm
          rw[add_comm]
          apply @zpow_add' _ Rat.commGroupWithZero.toGroupWithZero (n:ℚ) (1:ℤ) (e - 1:ℤ)
          apply Or.inl
          simp
          apply Nat.ne_zero_iff_zero_lt.mpr
          exact StrNat.n_pos h
        }
        _ = ↑n ^ e := by{simp}
      }
      simp[h1]
      repeat rw[add_assoc]
      simp
      induction r using List.reverseRecOn with
      | nil => contradiction
      | append_singleton a r' ih => {
        have har:=StrNat.concat_toNat (h:=h) a r'
        simp at har
        simp[har]
        simp[Nat.pow_succ, Nat.mul_mod_mul_right, Nat.mul_div_mul_right _ _ (StrNat.n_pos h)]
        rw[Nat.add_div (Nat.pow_pos (StrNat.n_pos h))]
        rw[Nat.mul_div_cancel _ (Nat.pow_pos (StrNat.n_pos h))]
        have han:=Nat.not_le_of_gt (Nat.mod_lt (StrNat.toNat (h:=h) a) (Nat.pow_pos (StrNat.n_pos h) (n:=a.length)))
        simp[han]
        rw[←add_mul]
        rw[←h1]
        rw[←mul_assoc]
        simp
        apply Or.inl
        apply Eq.symm
        rw[mul_comm _ (n:ℚ)]
        rw[←mul_div_assoc]
        have hna:(n:ℚ) ^ (a.length + 1) - 1 ≠ 0:=by{
          have hna:n ^ (a.length + 1) > 1:=by{
            have hna{k:Nat}:n ^ k.succ > 1:=by{
              induction k with
              | zero => simp; exact StrNat.n_gt1 h
              | succ _ ih => {
                rw[Nat.pow_succ] at *
                rw[Nat.pow_succ]
                have hna:=Nat.mul_lt_mul'' ih (StrNat.n_gt1 h)
                simp at hna
                exact hna
              }
            }
            exact hna
          }
          have hna':↑(n ^ (a.length + 1)) = (n:ℚ) ^ (a.length + 1):=by{
            simp
          }
          rw[←hna']
          simp
          rw[sub_eq_iff_eq_add]
          simp
          apply ne_of_gt
          rw[←hna']
          exact_mod_cast hna
        }
        rw[div_eq_iff_mul_eq hna]
        rw[mul_add]
        rw[add_mul]
        rw[div_mul_cancel₀ _ hna]
        rw[mul_sub]
        simp
        rw[sub_add_comm]
        rw[add_right_comm]
        rw[add_sub_cancel_right]
        rw[add_comm _ 1, pow_add]
        simp
        rw[mul_left_comm]
        simp
        have han':StrNat.toNat a / n ^ a.length + (StrNat.toNat a % n ^ a.length) * n = n * (StrNat.toNat a):=by{
          have han':=Nat.div_add_mod (StrNat.toNat (h:=h) a) (n ^ a.length)
          have han':=congrArg (n * ·) han'
          apply (Eq.trans · han')
          simp
          repeat rw[mul_add]
          rw[mul_comm n, mul_comm n]
          simp
          have han'':StrNat.toNat (h:=h) a / n ^ a.length=0:=by{
            apply Nat.div_eq_zero_iff.mpr
            apply Or.inr
            apply StrNat.toNat_lt_pow
          }
          simp[han'']
          · exact h
          · exact h
        }
        exact_mod_cast han'
      }
    }
  }
}

@[simp] theorem rotateLeft_exp(x:CycDec n h)(k:Nat):(rotateLeft k x).exp = x.exp - k:=by{
  induction k generalizing x with
  | zero => simp
  | succ k' ih => match x with
    | ⟨p, r, e, hr⟩ => {
      simp[rotateLeft]
      rw[ih]
      simp
      rw[sub_sub]
      simp
      rw[add_comm]
    }
}
@[simp] theorem rotateLeftTo_rotateLeft(x:CycDec n h)(k:Nat):rotateLeftTo x (rotateLeft k x).exp = rotateLeft k x:=by{
  unfold rotateLeftTo
  simp
}
@[simp] theorem rotateLeftTo_self(x:CycDec n h):rotateLeftTo x x.exp = x:=by{
  unfold rotateLeftTo
  simp
}
theorem rotateLeft_rotateLeft{x:CycDec n h}(k m:ℕ):x.rotateLeft (k + m) = (x.rotateLeft k).rotateLeft m:=by{
  induction k generalizing x with
  | zero => simp
  | succ k' ih => {
    rw[Nat.succ_add]
    match x with | ⟨p, r, e, hr⟩ => simp[rotateLeft]; apply ih
  }
}
@[simp] theorem rotateLeftTo_rotateLeftTo{x:CycDec n h}{k m:ℤ}:(x.rotateLeftTo k).rotateLeftTo m = x.rotateLeftTo (min k m):=by{
  cases le_total x.exp k with
  | inl hxk => {
    have hxk':(x.exp - k).toNat = 0:=by{simp; exact hxk}
    simp[rotateLeftTo, hxk']
    cases le_total k m with
    | inl hkm => {
      have hxm:=le_trans hxk hkm
      have hxm':(x.exp - m).toNat = 0:=by{simp; exact hxm}
      simp[hxm', hkm, hxk']
    }
    | inr hkm => simp[hkm]
  }
  | inr hxk => {
    simp[rotateLeftTo]
    have hxk':x.exp - k ≥ 0:=by{simp; exact hxk}
    rw[max_eq_left hxk']
    simp
    cases le_total k m with
    | inl hkm => {
      have hkm':(k - m).toNat = 0:=by{simp; exact hkm}
      simp[hkm, hkm']
    }
    | inr hkm => {
      have hxm:=le_trans hkm hxk
      simp[hkm]
      rw[←rotateLeft_rotateLeft]
      apply congrArg (rotateLeft · x)
      rw[←Int.toNat_add]
      · simp
      · simp; exact hxk
      · simp; exact hkm
    }
  }
}
theorem rotateLeft_cycEq(x:CycDec n h)(k:Nat):cycEq (rotateLeft k x) x:=by{
  unfold cycEq
  have h1:min (rotateLeft k x).exp x.exp = (rotateLeft k x).exp:=by{simp}
  have h2:(rotateLeft k x).rotateLeftTo (min (rotateLeft k x).exp x.exp) = rotateLeft k x:=by{
    rw[h1]
    rw[rotateLeftTo_self]
  }
  have h3:x.rotateLeftTo (min (rotateLeft k x).exp x.exp) = rotateLeft k x:=by{
    rw[h1]
    rw[rotateLeftTo_rotateLeft]
  }
  apply And.intro
  · {
    rw[h2, h3]
    apply StrNat.natEq_refl
  }
  · {
    rw[h2, h3]
    apply StrNat.cycleEq_refl
  }
}
theorem rotateLeftTo_le{x:CycDec n h}{t:ℤ}(ht:x.exp ≤ t):rotateLeftTo x t = x:=by{
  unfold rotateLeftTo
  have h:(x.exp - t).toNat = 0:=by{
    apply Int.toNat_eq_zero.mpr
    rw[sub_le_iff_le_add]
    simp
    exact ht
  }
  simp[h]
}
theorem rotateLeftTo_ge_exp{x:CycDec n h}{t:ℤ}(ht:x.exp ≥ t):(rotateLeftTo x t).exp = t:=by{
  unfold rotateLeftTo
  simp
  have h:x.exp - t ≥ 0:=by{
    show 0 ≤ x.exp - t
    rw[le_sub_iff_add_le]
    simp
    exact ht
  }
  rw[max_eq_left h]
  simp
}
@[simp] theorem rotateLeftTo_exp(x:CycDec n h)(t:ℤ):(rotateLeftTo x t).exp = min x.exp t:=by{
  cases le_total x.exp t with
  | inl h => {
    simp[h]
    rw[rotateLeftTo_le h]
  }
  | inr h => {
    simp[h]
    rw[rotateLeftTo_ge_exp h]
  }
}
theorem rotateLeft_add{x:CycDec n h}{m n:ℕ}:rotateLeft (m + n) x = rotateLeft m (rotateLeft n x):=by{
  induction n generalizing x with
  | zero => simp
  | succ n' ih => {
    rw[Nat.add_succ]
    match x with
    | ⟨p, r, e, hr⟩ => {
      simp[rotateLeft]
      apply ih
    }
  }
}
theorem cycEq_rotateLeft_one_of_cycEq_expEq{x y:CycDec n h}(hxyc:x.cycEq y)(hxye:x.exp = y.exp):(x.rotateLeft 1).cycEq (y.rotateLeft 1):=by{
  unfold cycEq at hxyc
  simp[hxye] at hxyc
  simp[←hxye] at hxyc
  unfold cycEq
  have hxyc':(rotateLeft 1 x).exp = (rotateLeft 1 y).exp:=by{simp; exact hxye}
  have hx':(rotateLeft 1 x).rotateLeftTo (min (rotateLeft 1 x).exp (rotateLeft 1 y).exp) = rotateLeft 1 x:=by{
    rw[←hxyc']
    rw[min_self]
    rw[rotateLeftTo_self]
  }
  have hy':(rotateLeft 1 y).rotateLeftTo (min (rotateLeft 1 x).exp (rotateLeft 1 y).exp) = rotateLeft 1 y:=by{
    rw[hxyc']
    rw[min_self]
    rw[rotateLeftTo_self]
  }
  apply And.intro
  · {
    rw[hx', hy']
    match x, y with
    | ⟨px, rx, ex, hrx⟩, ⟨py, ry, ey, hry⟩ => {
      simp[rotateLeft]
      unfold StrNat.natEq
      simp[StrNat.toNat]
      simp at hxyc
      unfold StrNat.natEq at hxyc
      simp[hxyc.left]
      simp[StrNat.not_nil_cycleEq_getLast_eq hrx hry hxyc.right]
    }
  }
  · {
    rw[hx', hy']
    match x, y with
    | ⟨px, rx, ex, hrx⟩, ⟨py, ry, ey, hry⟩ => {
      simp[rotateLeft]
      rw[StrNat.cycleEq_rotate_neg_one]
      simp at hxye hxyc
      exact hxyc.right
    }
  }
}
theorem cycEq_rotateLeft_of_cycEq_expEq{x y:CycDec n h}(hxyc:x.cycEq y)(hxye:x.exp = y.exp)(k:ℕ):(x.rotateLeft k).cycEq (y.rotateLeft k):=by{
  induction k generalizing x y with
  | zero => simp; exact hxyc
  | succ k' ih => {
    rw[Nat.add_comm _ 1]
    rw[rotateLeft_add, rotateLeft_add]
    apply cycEq_rotateLeft_one_of_cycEq_expEq
    · exact ih hxyc hxye
    · simp; exact hxye
  }
}
@[simp] theorem rotateLeftTo_idemp{x:CycDec n h}(t:ℤ):(x.rotateLeftTo t).rotateLeftTo t = x.rotateLeftTo t:=by{
  simp[rotateLeftTo]
  have h':(x.exp - max (x.exp - t) 0 - t).toNat = 0:=by{
    simp
    rw[←sub_le_iff_le_add']
    simp
  }
  simp[h']
}
theorem cycEq_rotateLeft_one_of_cycEq{x y:CycDec n h}(hxy:x.cycEq y):x.cycEq (y.rotateLeft 1):=by{
  unfold cycEq at *
  simp at *
  simp[rotateLeftTo] at *
  repeat rw[←rotateLeft_rotateLeft]
  simp[Int.left_sub_min, Int.right_sub_min] at *
  cases le_total x.exp y.exp with
  | inl hxyl => {
    have hxyl':(x.exp - y.exp).toNat = 0:=by{
      simp
      exact hxyl
    }
    simp[hxyl'] at hxy
    cases lt_or_eq_of_le hxyl with
    | inl hxyl => {
      have hxyl'':x.exp ≤ y.exp - 1:=by{
        apply Int.le_sub_one_iff.mpr
        exact hxyl
      }
      have hxyl''':(x.exp - (y.exp - 1)).toNat = 0:=by{simp; exact hxyl''}
      simp[hxyl''']
      have h1:1 + (y.exp - 1 - x.exp).toNat = (y.exp - x.exp).toNat:=by{
        rw[add_comm]
        rw[←Int.toNat_add_nat]
        · {
          simp
          rw[sub_add_comm]
          simp
        }
        · {simp; exact hxyl''}
      }
      simp[h1]
      exact hxy
    }
    | inr hxyl => {
      simp[hxyl]
      simp[hxyl] at hxy
      have hxy':x.cycEq y:=by{
        unfold cycEq
        simp[hxyl]
        simp[←hxyl]
        exact hxy
      }
      have hxy'':=cycEq_rotateLeft_of_cycEq_expEq hxy' hxyl 1
      unfold cycEq at hxy''
      simp at hxy''
      have h1:((rotateLeft 1 x).rotateLeftTo (min (x.exp - 1) (y.exp - 1))) = (rotateLeft 1 x):=by{
        simp[←hxyl]
        have h1:(rotateLeft 1 x).exp = x.exp - 1:=by{simp}
        rw[←h1]
        rw[rotateLeftTo_self]
      }
      have h2:((rotateLeft 1 y).rotateLeftTo (min (x.exp - 1) (y.exp - 1))) = (rotateLeft 1 y):=by{
        simp[hxyl]
        have h1:(rotateLeft 1 y).exp = y.exp - 1:=by{simp}
        rw[←h1]
        rw[rotateLeftTo_self]
      }
      simp[h1, h2] at hxy''
      exact hxy''
    }
  }
  | inr hxyl => {
    have hxyl':(y.exp - x.exp).toNat = 0:=by{simp[hxyl]}
    simp[hxyl'] at hxy
    have hxyl'':y.exp - 1 ≤ x.exp:=by{apply (le_trans · hxyl);simp}
    have hxyl''':((y.exp - 1) - x.exp).toNat = 0:=by{simp[hxyl'']}
    simp[hxyl''']
    rw[←sub_add]
    have hxyl'''':((x.exp - y.exp) + 1).toNat = (x.exp - y.exp).toNat + 1:=by{
      rw[Int.toNat_add]
      · simp
      · simp; exact hxyl
      · simp
    }
    simp[hxyl'''']
    rw[rotateLeft_rotateLeft]
    have h1:cycEq (rotateLeft (x.exp - y.exp).toNat x) y:=by{
      unfold cycEq
      simp
      have h3:x.exp - y.exp ≥ 0:=by{simp; exact hxyl}
      simp[max_eq_left h3]
      have h1:(rotateLeft (x.exp - y.exp).toNat x).rotateLeftTo y.exp = rotateLeft (x.exp - y.exp).toNat x:=by{
        have h1:(rotateLeft (x.exp - y.exp).toNat x).exp = y.exp:=by{simp[max_eq_left h3]}
        have h1':=rotateLeftTo_self (rotateLeft (x.exp - y.exp).toNat x)
        rw[h1] at h1'
        exact h1'
      }
      rw[h1]
      exact hxy
    }
    have h2:=cycEq_rotateLeft_of_cycEq_expEq h1 (by{
      simp
      have h:x.exp - y.exp ≥ 0:=by{simp; exact hxyl}
      simp[max_eq_left h]
    }) 1
    unfold cycEq at h2
    simp at h2
    have h3:x.exp - y.exp ≥ 0:=by{simp; exact hxyl}
    simp[max_eq_left h3] at h2
    have h4:(rotateLeft 1 (rotateLeft (x.exp - y.exp).toNat x)).rotateLeftTo (y.exp - 1) = rotateLeft 1 (rotateLeft (x.exp - y.exp).toNat x):=by{
      have h4:(rotateLeft 1 (rotateLeft (x.exp - y.exp).toNat x)).exp = (y.exp - 1):=by{simp[max_eq_left h3]}
      rw[←h4]
      rw[rotateLeftTo_self]
    }
    rw[h4] at h2
    have h5:(rotateLeft 1 y).rotateLeftTo (y.exp -1) = rotateLeft 1 y:=by{
      have h5:(rotateLeft 1 y).exp = y.exp - 1:=by{simp}
      rw[←h5]
      rw[rotateLeftTo_self]
    }
    simp[h5] at h2
    exact h2
  }
}
theorem cycEq_rotateLeft_of_cycEq{x y:CycDec n h}(hxy:x.cycEq y)(k:ℕ):x.cycEq (y.rotateLeft k):=by{
  induction k generalizing y with
  | zero => simp; exact hxy
  | succ k' ih => {
    rw[Nat.add_comm, rotateLeft_rotateLeft]
    apply ih
    apply cycEq_rotateLeft_one_of_cycEq
    exact hxy
  }
}
theorem rotateLeftTo_cycEq_rotateLeftTo_of_cycEq{x y:CycDec n h}(hxy:x.cycEq y)(t:ℤ):(x.rotateLeftTo t).cycEq (y.rotateLeftTo t):=by{
  unfold rotateLeftTo
  have hxy':=cycEq_rotateLeft_of_cycEq hxy (y.exp - t).toNat
  have hxy'':=cycEq_rotateLeft_of_cycEq (cycEq_symm hxy') (x.exp - t).toNat
  exact cycEq_symm hxy''
}
theorem cycEq_of_rotateLeft_one_cycEq_exp_eq{x y:CycDec n h}(hxyc:(x.rotateLeft 1).cycEq (y.rotateLeft 1))(hxye:x.exp = y.exp):x.cycEq y:=by{
  unfold cycEq at *
  simp at *
  simp[hxye]
  simp[←hxye]
  simp[hxye] at hxyc
  have hy:(rotateLeft 1 y).rotateLeftTo (y.exp - 1) = rotateLeft 1 y:=by{
    have hy:(rotateLeft 1 y).exp = y.exp - 1:=by{simp}
    rw[←hy, rotateLeftTo_self]
  }
  simp[hy] at hxyc
  rw[←hxye] at hxyc
  have hx:(rotateLeft 1 x).rotateLeftTo (x.exp - 1) = rotateLeft 1 x:=by{
    have hx:(rotateLeft 1 x).exp = x.exp - 1:=by{simp}
    rw[←hx, rotateLeftTo_self]
  }
  simp[hx] at hxyc
  match x, y with
  | ⟨px, rx, ex, hrx⟩, ⟨py, ry, ey, hry⟩ => {
    simp[rotateLeft] at *
    simp[StrNat.natEq] at hxyc
    have h1:rx.cycleEq ry:=by{
      have hxyc':=StrNat.cycleEq_rotate_iff (k:=1).mpr (hxyc.right)
      repeat rw[List.rotate_rotate] at hxyc'
      have h1:rx.length ≥ 1:=Nat.succ_le_of_lt (List.length_pos_iff.mpr hrx)
      have h2:ry.length ≥ 1:=Nat.succ_le_of_lt (List.length_pos_iff.mpr hry)
      simp[Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at hxyc'
      exact hxyc'
    }
    apply And.intro
    · {
      have h2:=StrNat.not_nil_cycleEq_getLast_eq hrx hry h1
      simp[h2] at hxyc
      simp[Nat.ne_zero_iff_zero_lt.mpr (StrNat.n_pos h)] at hxyc
      exact hxyc.left
    }
    · exact h1
  }
}
theorem cycEq_of_rotateLeft_one_cycEq{x y:CycDec n h}(hxy:x.cycEq (y.rotateLeft 1)):x.cycEq y:=by{
  unfold cycEq at *
  simp at *
  cases le_total x.exp y.exp with
  | inl hxyl => {
    simp[hxyl]
    cases lt_or_eq_of_le hxyl with
    | inl hxyl => {
      have hxyl':x.exp ≤ y.exp - 1:=by{rw[Int.le_sub_one_iff]; exact hxyl}
      simp[hxyl'] at hxy
      unfold rotateLeftTo at *
      simp at *
      rw[←rotateLeft_rotateLeft] at hxy
      have h_lemma:(1 + (y.exp - 1 - x.exp).toNat) = (y.exp - x.exp).toNat:=by{
        rw[add_comm]
        rw[←Int.toNat_add_nat]
        · {
          simp
          rw[sub_add_comm]
          simp
        }
        · {simp; exact hxyl'}
      }
      simp[h_lemma] at hxy
      exact hxy
    }
    | inr hxyl => {
      simp[hxyl]
      simp[hxyl] at hxy
      have h1:(rotateLeft 1 y).rotateLeftTo (y.exp - 1) = rotateLeft 1 y:=by{
        have h1:(rotateLeft 1 y).exp = y.exp - 1:=by{simp}
        rw[←h1]
        rw[rotateLeftTo_self]
      }
      have h2:(rotateLeft 1 x).rotateLeftTo (x.exp - 1) = rotateLeft 1 x:=by{
        have h2:(rotateLeft 1 x).exp = x.exp - 1:=by{simp}
        rw[←h2]
        rw[rotateLeftTo_self]
      }
      simp[h1] at hxy
      simp[←hxyl] at hxy
      unfold rotateLeftTo at hxy
      simp at hxy
      have hxy':(rotateLeft 1 x).cycEq (rotateLeft 1 y):=by{
        unfold cycEq
        simp[hxyl, h1]
        simp[←hxyl, h2]
        exact hxy
      }
      have hxy'':=cycEq_of_rotateLeft_one_cycEq_exp_eq hxy' hxyl
      unfold cycEq at hxy''
      simp[hxyl] at hxy''
      simp[←hxyl] at hxy''
      exact hxy''
    }
  }
  | inr hxyl => {
    have hxyl':y.exp - 1 ≤ x.exp:=le_trans (by{simp}) hxyl
    simp[hxyl'] at hxy
    simp[hxyl]
    have h1:((rotateLeft 1 y).rotateLeftTo (y.exp - 1)) = rotateLeft 1 y:=by{
      have h1:(rotateLeft 1 y).exp = y.exp - 1:=by{simp}
      rw[←h1]
      rw[rotateLeftTo_self]
    }
    rw[h1] at hxy
    simp[rotateLeftTo] at hxy
    simp[rotateLeftTo]
    simp[←sub_add] at hxy
    have h_lemma:(x.exp - y.exp + 1).toNat = (x.exp - y.exp).toNat + 1:=by{
      rw[Int.toNat_add]
      · simp
      · simp; exact hxyl
      · simp
    }
    rw[h_lemma, rotateLeft_rotateLeft] at hxy
    have h_lemma':x.exp - y.exp ≥ 0:=by{simp; exact hxyl}
    have hxy':(rotateLeft 1 (rotateLeft (x.exp - y.exp).toNat x)).cycEq (rotateLeft 1 y):=by{
      unfold cycEq
      simp[max_eq_left h_lemma']
      have h2:((rotateLeft 1 (rotateLeft (x.exp - y.exp).toNat x)).rotateLeftTo (y.exp - 1)) = rotateLeft 1 (rotateLeft (x.exp - y.exp).toNat x):=by{
        have h2:(rotateLeft 1 (rotateLeft (x.exp - y.exp).toNat x)).exp = y.exp - 1:=by{simp[max_eq_left h_lemma']}
        rw[←h2]
        rw[rotateLeftTo_self]
      }
      simp[h1, h2]
      exact hxy
    }
    have hxy'':(rotateLeft (x.exp - y.exp).toNat x).exp = y.exp:=by{
      simp[max_eq_left (by{simp; exact hxyl}:x.exp - y.exp ≥ 0)]
    }
    have hxy''':=cycEq_of_rotateLeft_one_cycEq_exp_eq hxy' hxy''
    unfold cycEq at hxy'''
    simp[max_eq_left h_lemma'] at hxy'''
    have h3:(rotateLeft (x.exp - y.exp).toNat x).rotateLeftTo y.exp = rotateLeft (x.exp - y.exp).toNat x:=by{
      have h3:(rotateLeft (x.exp - y.exp).toNat x).exp = y.exp:=by{simp[max_eq_left h_lemma']}
      have h3':=rotateLeftTo_self (rotateLeft (x.exp - y.exp).toNat x)
      rw[h3] at h3'
      exact h3'
    }
    simp[h3] at hxy'''
    exact hxy'''
  }
}
theorem cycEq_of_rotateLeft_cycEq{x y:CycDec n h}{k:ℕ}(hxy:x.cycEq (y.rotateLeft k)):x.cycEq y:=by{
  induction k generalizing y with
  | zero => simp at hxy; exact hxy
  | succ k' ih => {
    rw[add_comm, rotateLeft_rotateLeft] at hxy
    have hxy':=ih hxy
    exact cycEq_of_rotateLeft_one_cycEq hxy'
  }
}
theorem rotateLeftTo_cycEq_rotateLeftTo_iff{x y:CycDec n h}{t : ℤ}:(x.rotateLeftTo t).cycEq (y.rotateLeftTo t) = x.cycEq y:=by{
  simp
  apply Iff.intro
  · {
    intro h
    unfold rotateLeftTo at h
    have h':=cycEq_of_rotateLeft_cycEq h
    have h'':=cycEq_of_rotateLeft_cycEq (cycEq_symm h')
    exact cycEq_symm h''
  }
  · exact (rotateLeftTo_cycEq_rotateLeftTo_of_cycEq · t)
}
theorem cycEq_trans{x y z:CycDec n h}(hxy:cycEq x y)(hyz:cycEq y z):cycEq x z:=by{
  let m:=min x.exp (min y.exp z.exp)
  have hxy':=rotateLeftTo_cycEq_rotateLeftTo_of_cycEq hxy m
  have hyz':=rotateLeftTo_cycEq_rotateLeftTo_of_cycEq hyz m
  have hxz':(x.rotateLeftTo m).cycEq (z.rotateLeftTo m):=by{
    have hxm:m ≤ x.exp:=by{unfold m; simp}
    have hym:m ≤ y.exp:=by{unfold m; simp}
    have hzm:m ≤ z.exp:=by{unfold m; simp}
    unfold cycEq at *
    simp[hxm, hym, hzm] at hxy' hyz'
    simp[hxm, hzm]
    exact ⟨StrNat.natEq_trans hxy'.left hyz'.left, StrNat.cycleEq_trans hxy'.right hyz'.right⟩
  }
  exact rotateLeftTo_cycEq_rotateLeftTo_iff.mp hxz'
}
theorem toRatEq_of_cycEq_expEq{x y:CycDec n h}(hxyc:cycEq x y)(hxye:x.exp = y.exp):x.toRat = y.toRat:=by{
  unfold cycEq at hxyc
  simp[hxye] at hxyc
  simp[←hxye] at hxyc
  simp[StrNat.natEq] at hxyc
  simp[toRat]
  simp[hxyc, hxye]
  apply Or.inl
  unfold StrNat.cycleEq at hxyc
  have hx_min_ne_nil:x.rep.minimalPeriod ≠ []:=by{simp; exact x.rep_not_nil}
  have hy_min_ne_nil:y.rep.minimalPeriod ≠ []:=by{simp; exact y.rep_not_nil}
  have hxrat_lemma:(n:ℚ) ^ List.length x.rep - 1 ≠ 0:=by{
    simp
    rw[sub_eq_iff_eq_add]
    simp
    have h:n ^ x.rep.length ≠ 1:=by{
      simp
      apply And.intro (Nat.ne_of_gt (StrNat.n_gt1 h))
      exact x.rep_not_nil
    }
    exact_mod_cast h
  }
  have hyrat_lemma:(n:ℚ) ^ List.length y.rep - 1 ≠ 0:=by{
    simp
    rw[sub_eq_iff_eq_add]
    simp
    have h:n ^ y.rep.length ≠ 1:=by{
      simp
      apply And.intro (Nat.ne_of_gt (StrNat.n_gt1 h))
      exact y.rep_not_nil
    }
    exact_mod_cast h
  }
  have hxrat_min_lemma:(n:ℚ) ^ List.length x.rep.minimalPeriod - 1 ≠ 0:=by{
    simp
    rw[sub_eq_iff_eq_add]
    simp
    have h:n ^ x.rep.minimalPeriod.length ≠ 1:=by{
      simp
      apply And.intro (Nat.ne_of_gt (StrNat.n_gt1 h))
      exact hx_min_ne_nil
    }
    exact_mod_cast h
  }
  have hyrat_min_lemma:(n:ℚ) ^ List.length y.rep.minimalPeriod - 1 ≠ 0:=by{
    simp
    rw[sub_eq_iff_eq_add]
    simp
    have h:n ^ y.rep.minimalPeriod.length ≠ 1:=by{
      simp
      apply And.intro (Nat.ne_of_gt (StrNat.n_gt1 h))
      exact hy_min_ne_nil
    }
    exact_mod_cast h
  }
  have hxrat:(x.rep.toNat : ℚ) / ((n:ℚ) ^ List.length x.rep - 1) = x.rep.minimalPeriod.toNat / ((n:ℚ) ^ List.length x.rep.minimalPeriod - 1):=by{
    rw[div_eq_iff]
    · {
      rw[mul_comm, mul_div_assoc']
      symm
      rw[div_eq_iff]
      · {
        have rat_lemma:=StrNat.rateq_of_minimalPeriod x.rep
        symm
        rw[mul_comm x.rep.minimalPeriod.toNat] at rat_lemma
        rw[Rat.nat_pos_pow_sub_one_cast (StrNat.n_pos h)]
        rw[Rat.nat_pos_pow_sub_one_cast (StrNat.n_pos h)]
        exact_mod_cast rat_lemma
      }
      · exact hxrat_min_lemma
    }
    · exact hxrat_lemma
  }
  have hyrat:(y.rep.toNat : ℚ) / ((n:ℚ) ^ List.length y.rep - 1) = y.rep.minimalPeriod.toNat / ((n:ℚ) ^ List.length y.rep.minimalPeriod - 1):=by{
    rw[div_eq_iff]
    · {
      rw[mul_comm, mul_div_assoc']
      symm
      rw[div_eq_iff]
      · {
        have rat_lemma:=StrNat.rateq_of_minimalPeriod y.rep
        symm
        rw[mul_comm y.rep.minimalPeriod.toNat] at rat_lemma
        rw[Rat.nat_pos_pow_sub_one_cast (StrNat.n_pos h)]
        rw[Rat.nat_pos_pow_sub_one_cast (StrNat.n_pos h)]
        exact_mod_cast rat_lemma
      }
      · exact hyrat_min_lemma
    }
    · exact hyrat_lemma
  }
  simp[←hxyc.right] at hyrat
  exact hxrat.trans hyrat.symm
}
theorem toRatEq_of_cycEq{x y:CycDec n h}(hxy:cycEq x y):x.toRat = y.toRat:=by{
  have hx:x.cycEq (x.rotateLeftTo (min x.exp y.exp)):=by{
    unfold rotateLeftTo
    apply cycEq_symm
    apply rotateLeft_cycEq
  }
  have hy:y.cycEq (y.rotateLeftTo (min x.exp y.exp)):=by{
    apply cycEq_symm
    apply rotateLeft_cycEq
  }
  have hx':x.toRat = (x.rotateLeftTo (min x.exp y.exp)).toRat:=by{
    unfold rotateLeftTo
    rw[rotateLeft_toRat]
  }
  have hy':y.toRat = (y.rotateLeftTo (min x.exp y.exp)).toRat:=by{
    unfold rotateLeftTo
    rw[rotateLeft_toRat]
  }
  have hxy':=cycEq_trans (cycEq_trans (cycEq_symm hx) hxy) hy
  have hxy'':=toRatEq_of_cycEq_expEq hxy' (by{simp})
  exact hx'.trans (hxy''.trans hy'.symm)
}

def cycEq.equivalence:Equivalence (cycEq (h:=h)) where
  refl:=cycEq_refl
  symm:=cycEq_symm
  trans:=cycEq_trans

def toDecimal(x:CycDec n h)(t:ℤ):Digit n:=
  let t':=t - x.exp
  match t' with
  | Int.ofNat t'' => x.pre.toDecimal t''
  | Int.negSucc t'' => x.rep.toCycleDecimal t''
def decimalEq(x y:CycDec n h):Prop:=
  x.toDecimal = y.toDecimal
theorem decimalEq_iff_def{x y:CycDec n h}:x.decimalEq y = ∀t, x.toDecimal t = y.toDecimal t:=by{
  unfold decimalEq
  simp
  exact funext_iff
}
theorem decimalEq_symm{x y:CycDec n h}(hxy:x.decimalEq y):y.decimalEq x:=hxy.symm
theorem decimalEq_trans{x y z:CycDec n h}(hxy:x.decimalEq y)(hyz:y.decimalEq z):x.decimalEq z:=hxy.trans hyz
theorem rotateLeft_one_decimal{x:CycDec n h}:(x.rotateLeft 1).decimalEq x:=by{
  unfold decimalEq
  match x with
  | ⟨p, r, e, hr⟩ => {
    simp[rotateLeft]
    apply funext
    intro t
    match ht':t - e with
    | Int.ofNat k => {
      have ht'_lemma:t - (e - 1) = Int.ofNat (k + 1):=by{
        rw[←sub_add, ht']
        simp
      }
      simp[toDecimal, ht']
      rw[ht'_lemma]
      simp[StrNat.toDecimal]
    }
    | Int.negSucc 0 => {
      have h:- (1 : ℤ) = Int.negSucc 0:=rfl
      simp[toDecimal, ht']
      rw[h]
      simp
      rw[←sub_add, ht']
      simp[StrNat.toDecimal]
      simp[StrNat.toCycleDecimal]
      simp[hr]
      apply List.getLast_eq_getElem
    }
    | Int.negSucc (k + 1) => {
      simp[toDecimal]
      rw[←sub_add, ht']
      simp
      have ht'_lemma:Int.negSucc (k + 1) + 1 = Int.negSucc k:=rfl
      rw[ht'_lemma]
      simp
      rw[←StrNat.toCycleDecimalSucc_eq_rotate]
    }
  }
}
theorem rotateLeft_decimalEq{x:CycDec n h}{k:ℕ}:(x.rotateLeft k).decimalEq x:=by{
  induction k with
  | zero => simp; rfl
  | succ k' ih => {
    rw[rotateLeft_rotateLeft]
    apply decimalEq_trans rotateLeft_one_decimal
    exact ih
  }
}
theorem decimalEq_iff_cycEq_of_exp_eq{x y:CycDec n h}(hxy:x.exp = y.exp):decimalEq x y = cycEq x y:=by{
  simp[decimalEq_iff_def, cycEq]
  simp[hxy]
  simp[←hxy]
  apply Iff.intro
  · {
    intro hd
    rw[←StrNat.decimalEq_iff_natEq, ←StrNat.not_nil_cycleDecimalEq_iff_cycleEq x.rep_not_nil y.rep_not_nil]
    apply And.intro
    · {
      apply funext
      intro k
      have hd':=hd (k + x.exp)
      simp[toDecimal, ←hxy] at hd'
      exact hd'
    }
    · {
      apply funext
      intro k
      have hd':=hd (x.exp - k - 1)
      have hd'_lemma:x.exp - ↑k - 1 - x.exp = Int.negSucc k:=by{
        rw[Int.negSucc_eq]
        simp
        repeat rw[sub_eq_add_neg]
        rw[add_right_comm, add_right_comm _ _ (- x.exp)]
        simp
        rw[add_comm]
      }
      simp[toDecimal, ←hxy, hd'_lemma] at hd'
      exact hd'
    }
  }
  · {
    intro ⟨hl, hr⟩ t
    simp[toDecimal, ←hxy]
    match ht:t - x.exp with
    | Int.ofNat t' => simp; exact (StrNat.decimalEq_iff_def ▸ StrNat.decimalEq_iff_natEq ▸ hl) t'
    | Int.negSucc t' => simp; exact (StrNat.cycleDecimalEq_iff_def ▸ StrNat.not_nil_cycleDecimalEq_iff_cycleEq x.rep_not_nil y.rep_not_nil ▸ hr) t'
  }
}
theorem decimalEq_iff_cycEq{x y:CycDec n h}:decimalEq x y = cycEq x y:=by{
  have hxd:x.decimalEq (x.rotateLeftTo (min x.exp y.exp)):=by{unfold rotateLeftTo; apply decimalEq_symm; exact rotateLeft_decimalEq}
  have hyd:y.decimalEq (y.rotateLeftTo (min x.exp y.exp)):=by{unfold rotateLeftTo; apply decimalEq_symm; exact rotateLeft_decimalEq}
  have hxc:x.cycEq (x.rotateLeftTo (min x.exp y.exp)):=by{unfold rotateLeftTo; apply cycEq_symm; apply rotateLeft_cycEq}
  have hyc:y.cycEq (y.rotateLeftTo (min x.exp y.exp)):=by{unfold rotateLeftTo; apply cycEq_symm; apply rotateLeft_cycEq}
  have hxe:(x.rotateLeftTo (min x.exp y.exp)).exp = min x.exp y.exp:=by{unfold rotateLeftTo; simp}
  have hye:(x.rotateLeftTo (min x.exp y.exp)).exp = min x.exp y.exp:=by{unfold rotateLeftTo; simp}
  have hxyd:(x.rotateLeftTo (min x.exp y.exp)).decimalEq (y.rotateLeftTo (min x.exp y.exp)) = x.decimalEq y:=by{
    simp
    apply Iff.intro
    · {
      intro hxyd
      apply decimalEq_trans hxd
      apply (decimalEq_trans · (decimalEq_symm hyd))
      exact hxyd
    }
    · {
      intro hxyd
      apply decimalEq_trans (decimalEq_symm hxd)
      apply (decimalEq_trans · hyd)
      exact hxyd
    }
  }
  have hxyc:(x.rotateLeftTo (min x.exp y.exp)).cycEq (y.rotateLeftTo (min x.exp y.exp)) = x.cycEq y:=by{
    simp
    apply Iff.intro
    · {
      intro hxyc
      apply cycEq_trans hxc
      apply (cycEq_trans · (cycEq_symm hyc))
      exact hxyc
    }
    · {
      intro hxyd
      apply cycEq_trans (cycEq_symm hxc)
      apply (cycEq_trans · hyc)
      exact hxyd
    }
  }
  have hxye:(x.rotateLeftTo (min x.exp y.exp)).exp = (y.rotateLeftTo (min x.exp y.exp)).exp:=by{simp}
  exact hxyd ▸ hxyc ▸ decimalEq_iff_cycEq_of_exp_eq hxye
}
theorem decimalEq_eq_cycEq:decimalEq (h:=h) = cycEq:=by{
  apply funext₂
  simp[decimalEq_iff_cycEq]
}
@[inline] instance decimalEq.decidable:DecidableRel (decimalEq (h:=h)):=by{
  simp[decimalEq_eq_cycEq]
  infer_instance
}

end CycDec
