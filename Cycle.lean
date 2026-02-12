import Ct4mathlib.Infdec.Digit

open Function

set_option linter.style.commandStart false
set_option linter.style.longLine false
set_option linter.style.show false

namespace StrNat

variable {n:Nat}
variable {h:n ≥ 2}

def isCycleOf(x y:StrNat n h):Prop:=
  if x = [] then
    True
  else if y = [] then
    False
  else x.take y.length = y ∧ isCycleOf (x.drop y.length) y
termination_by x.length
decreasing_by {
  match x, y with
  | _::_, _::_ =>{
    simp
    apply Nat.lt_succ_of_le
    apply Nat.sub_le
  }
}

@[simp] theorem nil_isCycleOf(x:StrNat n h):isCycleOf [] x:=by{simp[isCycleOf]}
@[simp] theorem isCycleOfNil_iff{x:StrNat n h}:(isCycleOf x []) = (x = []):=by{simp[isCycleOf]}
@[simp] theorem replicate_flatten_isCycleOf{k:Nat}{x:StrNat n h}:isCycleOf (List.replicate k x).flatten x:=by{
  induction k with
  | zero => simp; rw[List.flatten_nil]; simp
  | succ k' ih => {
    unfold isCycleOf
    rw[List.replicate_succ, List.flatten_cons]
    match decEq x [] with
    | isTrue hx => {
      simp[hx]
      rw[List.flatten_eq_nil_iff]
      simp
    }
    | isFalse hx => {
      simp[hx]
      intro _
      exact ih
    }
  }
}
theorem isCycleOf_iff_exists_replicate_flatten{x y:StrNat n h}:(isCycleOf x y) = (∃k, List.flatten (List.replicate k y) = x):=by{
  cases decEq x [] with
  | isTrue hx => {
    simp[hx]
    use 0
    simp
  }
  | isFalse hx => {
    cases decEq y [] with
    | isTrue hy => {
      simp[hx, hy]
    }
    | isFalse hy => {
      unfold isCycleOf
      simp[hx, hy]
      apply Iff.intro
      · {
        intro ⟨hxy, ih⟩
        have ⟨k, hk⟩:=isCycleOf_iff_exists_replicate_flatten ▸ ih
        use k + 1
        rw[List.replicate_succ]
        rw[List.flatten_cons]
        rw[←List.take_append_drop y.length x]
        rw[hxy, hk]
      }
      · {
        intro ⟨k, hk⟩
        induction k generalizing x with
        | zero => {
          simp at hk
          contradiction
        }
        | succ k' ih => {
          rw[List.replicate_succ] at hk
          rw[List.flatten_cons] at hk
          rw[←hk]
          simp
          apply replicate_flatten_isCycleOf
        }
      }
    }
  }
}
termination_by x.length
decreasing_by{
  match x, y with
  | _::_, _::_ =>{
    simp
    apply Nat.lt_succ_of_le
    apply Nat.sub_le
  }
}

@[simp] theorem isCycle_refl{x:StrNat n h}:isCycleOf x x:=by{
  rw[isCycleOf_iff_exists_replicate_flatten]
  use 1
  simp
}

@[inline] private instance isCycleOf.decidable'{x y:StrNat n h}:Decidable (isCycleOf x y):=by{
  match decEq x [], decEq y [] with
  | isTrue hx, _ => simp[hx]; exact instDecidableTrue
  | isFalse hx, isTrue hy => simp[hx, hy]; exact instDecidableFalse
  | isFalse hx, isFalse hy => {
    unfold isCycleOf
    simp[hx, hy]
    exact instDecidableAnd (dq:=decidable')
  }
}
termination_by x.length
decreasing_by{
  match x, y with
  | _::_, _::_ =>{
    simp
    apply Nat.lt_succ_of_le
    apply Nat.sub_le
  }
}

@[inline] instance isCycleOf.decidable:DecidableRel (isCycleOf (h:=h)):=
  fun _ _ => decidable'

def isShorterCycleOf(x:StrNat n h)(k:Fin x.length):Prop:=
  isCycleOf x (x.take k)

@[inline] instance isShorterCycleOf.decidable{x:StrNat n h}{k:Fin x.length}:Decidable (isShorterCycleOf x k):=
  isCycleOf.decidable _ _

def hasShorterCycle(x:StrNat n h):Prop:=
  ∃k:Fin x.length, isShorterCycleOf x k

def minimalPeriod(x:StrNat n h):StrNat n h:=
  match Fin.find (isShorterCycleOf x) with
  | none => x
  | some k => x.take k
@[simp] theorem minimalPeriod_nil:minimalPeriod (h:=h) ([]:StrNat n h) = []:=rfl

theorem isCycleOf_minimalPeriod{x:StrNat n h}:isCycleOf x x.minimalPeriod:=by{
  unfold minimalPeriod
  match hkx:Fin.find (isShorterCycleOf x) with
  | none => simp
  | some k => {
    simp
    have hkx':=Fin.find_eq_some_iff.mp hkx
    unfold isShorterCycleOf at hkx'
    exact hkx'.left
  }
}

theorem isCycleOf_rotate{x y:StrNat n h}(hxy:isCycleOf x y)(k:Nat):isCycleOf (h:=h) (List.rotate x k) (List.rotate y k):=by{
  rw[isCycleOf_iff_exists_replicate_flatten] at *
  have ⟨m, hm⟩:=hxy
  use m
  rw[←hm]
  rw[List.replicate_rotate_flatten_comm]
}

theorem isShorterCycleOf_take_rotate'{x:StrNat n h}{m:Fin (x.length + 1)}(hxy:isCycleOf x (List.take m.val x))(k:Nat):(x.rotate k).take m.val = (x.take m.val).rotate k:=by{
  rw[isCycleOf_iff_exists_replicate_flatten] at *
  have ⟨s, hs⟩:=hxy
  match s with
  | 0 => simp at hs; simp[hs]
  | s' + 1 => induction s' generalizing x with
    | zero => {
      simp at hs
      have hs':=m.is_le
      have hs'':=le_antisymm hs hs'
      simp[←hs'']
    }
    | succ s'' ih => {
      let l:=(List.replicate (s'' + 1) (List.take m.val x)).flatten
      have cast_lemma:m.val ≤ l.length:=by{
        unfold l
        simp[min_eq_left m.is_le]
        simp[Nat.succ_mul]
      }
      have ih_lemma:(List.replicate (s'' + 1) (List.take (↑m) l)).flatten = l:=by{
        unfold l
        apply congrArg
        apply congrArg
        rw[List.replicate_succ, List.flatten_cons]
        rw[List.take_append]
        simp[min_eq_left m.is_le]
      }
      have ih':=@ih (List.replicate (s'' + 1) (List.take m.val x)).flatten ⟨m.val, Nat.lt_succ_of_le cast_lemma⟩ ⟨s'' + 1, ih_lemma⟩ ih_lemma
      simp at ih'
      rw[←List.replicate_rotate_flatten_comm] at ih'
      have h1:(List.take (↑m) (List.replicate (s'' + 1) (List.take (↑m) x)).flatten) = List.take (↑m) x:=by{
        rw[List.replicate_succ, List.flatten_cons]
        rw[List.take_append]
        simp[min_eq_left m.is_le]
      }
      rw[h1] at ih'
      have h2:List.take (↑m) (List.replicate (s'' + 1) ((List.take (↑m) x).rotate k)).flatten = List.take m.val (x.rotate k):=by{
        rw[List.replicate_succ, List.flatten_cons]
        rw[List.take_append]
        simp[min_eq_left m.is_le]
        have h2':List.take (↑m) (List.rotate x k) = List.take (↑m) (List.rotate (List.replicate (s'' + 1 + 1) (List.take (↑m) x)).flatten k):=by{rw[hs]}
        rw[h2']
        rw[←List.replicate_rotate_flatten_comm]
        rw[List.replicate_succ, List.flatten_cons]
        rw[List.take_append]
        simp[min_eq_left m.is_le]
      }
      rw[h2] at ih'
      exact ih'
    }
}

theorem isShorterCycleOf_take_rotate{x:StrNat n h}{m:Fin x.length}(hxy:isShorterCycleOf x m)(k:Nat):(x.rotate k).take m.val = (x.take m.val).rotate k:=by{
  unfold isShorterCycleOf at hxy
  let m':Fin (List.length x + 1):=Fin.castLE (Nat.le_succ _) m
  have hm_lemma:m.val = m'.val:=rfl
  have hxy':x.isCycleOf (List.take m'.val x):=hm_lemma ▸ hxy
  have h:=isShorterCycleOf_take_rotate' hxy' k
  exact hm_lemma ▸ h
}

theorem isShorterCycleOf_rotate{x:StrNat n h}{m:Fin x.length}(hxy:isShorterCycleOf x m)(k:Nat):isShorterCycleOf (h:=h) (List.rotate x k) (Fin.cast (by{rw[List.length_rotate]}) m):=by{
  have h1:(x.rotate k).take m.val = (x.take m.val).rotate k:=
    isShorterCycleOf_take_rotate hxy k
  unfold isShorterCycleOf at *
  simp
  rw[isCycleOf_iff_exists_replicate_flatten] at *
  have ⟨s, hs⟩:=hxy
  use s
  simp[h1]
  rw[List.replicate_rotate_flatten_comm]
  simp
  exact hs
}

theorem minimalPeriod_rotate_comm{x:StrNat n h}{k:Nat}:minimalPeriod (h:=h) (x.rotate k) = x.minimalPeriod.rotate k:=by{
  cases decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => {
    unfold minimalPeriod
    match hf:Fin.find x.isShorterCycleOf with
    | none => {
      have hr:Fin.find (isShorterCycleOf (List.rotate x k)) = none:=by{
        simp[Fin.find_eq_none_iff] at *
        intro i hi
        have hi':=isShorterCycleOf_rotate hi ((k / x.length + 1) * x.length - k)
        simp at hi'
        have hi'_lemma:((List.rotate x k).rotate ((k / x.length + 1) * x.length - k))=List.rotate x (x.length * (k / x.length + 1)):=by{
          rw[List.rotate_rotate]
          rw[Nat.add_sub_cancel']
          rw[Nat.mul_comm]
          have hk:=Nat.div_add_mod k x.length
          rw[Nat.mul_comm] at hk
          have hl:k % x.length ≤ x.length:=Nat.le_of_lt (Nat.mod_lt k (List.length_pos_iff_ne_nil.mpr hx))
          have hl':=Nat.add_le_add_left hl (k / x.length * x.length)
          rw[hk] at hl'
          simp[Nat.succ_mul]
          exact hl'
        }
        unfold isShorterCycleOf at hi'
        simp[hi'_lemma] at hi'
        have hf':=hf (Fin.cast (by{simp}) i)
        unfold isShorterCycleOf at hf'
        simp at hf'
        contradiction
      }
      simp[hr]
    }
    | some s => {
      let s':Fin (List.rotate x k).length:=Fin.cast (by{simp}) s
      have hr:Fin.find (isShorterCycleOf (List.rotate x k)) = some s':=by{
        simp[Fin.find_eq_some_iff] at *
        apply And.intro
        · {
          have hf':=isShorterCycleOf_rotate hf.left k
          unfold isShorterCycleOf at *
          have hf':isCycleOf (List.rotate x k) (List.take (↑s) (List.rotate x k)):=hf'
          show isCycleOf (List.rotate x k) (List.take (↑s') (List.rotate x k))
          unfold s' at *
          simp at *
          exact hf'
        }
        · {
          intro j hj
          let j':Fin x.length:=Fin.cast (by{simp}) j
          have h:x.isShorterCycleOf j':=by{
            have hj':=isShorterCycleOf_rotate hj ((k / x.length + 1) * x.length - k)
            have hj'_lemma:(List.rotate x k).rotate ((k / List.length x + 1) * List.length x - k) = List.rotate x (x.length * (k / x.length + 1)):=by{
              rw[List.rotate_rotate]
              rw[Nat.add_sub_cancel']
              rw[Nat.mul_comm]
              have hk:=Nat.div_add_mod k x.length
              rw[Nat.mul_comm] at hk
              have hl:k % x.length ≤ x.length:=Nat.le_of_lt (Nat.mod_lt k (List.length_pos_iff_ne_nil.mpr hx))
              have hl':=Nat.add_le_add_left hl (k / x.length * x.length)
              rw[hk] at hl'
              simp[Nat.succ_mul]
              exact hl'
            }
            unfold isShorterCycleOf at hj'
            simp[hj'_lemma] at hj'
            unfold isShorterCycleOf j'
            simp
            exact hj'
          }
          have hf':=hf.right j' h
          exact hf'
        }
      }
      simp[hr]
      simp[Fin.find_eq_some_iff] at *
      have h:=isShorterCycleOf_take_rotate hf.left k
      exact h
    }
  }
}

def cycleEq(x y:StrNat n h):Prop:=
  x.minimalPeriod = y.minimalPeriod
@[inline] instance cycleEq.decidable:DecidableRel (cycleEq (h:=h)):=
  fun _ _ => decEq _ _
theorem cycleEq_refl(x:StrNat n h):cycleEq x x:=rfl
theorem cycleEq_symm{x y:StrNat n h}(h:cycleEq x y):cycleEq y x:=h.symm
theorem cycleEq_trans{x y z:StrNat n h}(hxy:cycleEq x y)(hyz:cycleEq y z):cycleEq x z:=hxy.trans hyz

theorem cycleEq_rotate_iff{x y:StrNat n h}{k:ℕ}:cycleEq (h:=h) (x.rotate k) (y.rotate k) = cycleEq x y:=by{
  unfold cycleEq
  simp[minimalPeriod_rotate_comm]
  apply Iff.intro
  · exact List.rotate_eq_rotate.mp
  · exact congrArg (List.rotate · k)
}
theorem eq_nil_or_exists_take_of_isCycleOf{x y:StrNat n h}(hxy:x.isCycleOf y):x = [] ∨ ∃k:Fin (x.length + 1), x.take k.val = y:=by{
  cases decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => {
    apply Or.inr
    simp[isCycleOf_iff_exists_replicate_flatten] at hxy
    have ⟨k, hk⟩:=hxy
    match k with
    | 0 => simp at hk; contradiction
    | _ + 1 => {
      rw[List.replicate_succ, List.flatten_cons] at hk
      rw[←hk]
      use ⟨y.length, by{simp; apply Nat.lt_succ_of_le; apply Nat.le_add_right}⟩
      simp
    }
  }
}
theorem minimalPeriod_eq_iff{x y:StrNat n h}:(x.minimalPeriod = y) = (x.isCycleOf y ∧ ∀z, x.isCycleOf z → y.length ≤ z.length):=by{
  simp
  apply Iff.intro
  · {
    intro hxy
    unfold minimalPeriod at hxy
    match hf:Fin.find x.isShorterCycleOf with
    | none => {
      simp[hf] at hxy
      simp[hxy]
      simp[Fin.find_eq_none_iff] at hf
      simp[←hxy]
      intro z hxz
      unfold isShorterCycleOf at hf
      have hxz':=eq_nil_or_exists_take_of_isCycleOf hxz
      cases hxz' with
      | inl hxz' => simp[hxz']
      | inr hxz' => {
        have ⟨k, hk⟩:=hxz'
        match Nat.lt_or_eq_of_le k.is_le with
        | Or.inl hkl => {
          let k':Fin x.length:=⟨k.val, hkl⟩
          have hf':=hf k'
          rw[←hk] at hxz
          unfold k' at hf'
          simp at hf'
          contradiction
        }
        | Or.inr hkl => {
          simp[hkl] at hk
          simp[hk]
        }
      }
    }
    | some k'' => {
      simp[hf] at hxy
      simp[Fin.find_eq_some_iff] at hf
      unfold isShorterCycleOf at hf
      rw[hxy] at hf
      apply And.intro hf.left
      intro z hxz
      have hxz':=eq_nil_or_exists_take_of_isCycleOf hxz
      cases hxz' with
      | inl hxz' => rw[←hxy]; simp[hxz']
      | inr hxz' => {
        have ⟨k, hk⟩:=hxz'
        match Nat.lt_or_eq_of_le k.is_le with
        | Or.inl hkl => {
          let k':Fin x.length:=⟨k.val, hkl⟩
          have hf':=hf.right k'
          rw[←hk] at hxz
          unfold k' at hf'
          simp at hf'
          simp[hxz] at hf'
          simp[Fin.le_iff_val_le_val] at hf'
          rw[←hxy, ←hk]
          simp
          exact hf'
        }
        | Or.inr hkl => {
          simp[hkl] at hk
          simp[←hk, ←hxy]
        }
      }
    }
  }
  · {
    intro ⟨hxy, hxz⟩
    unfold minimalPeriod
    match hf:Fin.find x.isShorterCycleOf with
    | none => {
      simp
      simp[Fin.find_eq_none_iff] at hf
      unfold isShorterCycleOf at hf
      have hxy':=eq_nil_or_exists_take_of_isCycleOf hxy
      cases hxy' with
      | inl hxy' => {
        match y with
        | [] => simp[hxy']
        | _::y' => {
          have hxz':=hxz y'
          simp[hxy'] at hxz'
          have hxz'':=Nat.not_le_of_gt (Nat.lt_succ_self y'.length)
          exact (hxz'' hxz').elim
        }
      }
      | inr hxy' => {
        have ⟨k, hk⟩:=hxy'
        cases Nat.lt_or_eq_of_le k.is_le with
        | inl hkl => {
          let k':Fin x.length:=⟨k, hkl⟩
          rw[←hk] at hxy
          have hf':=hf k'
          contradiction
        }
        | inr hkl => {
          simp[hkl] at hk
          exact hk
        }
      }
    }
    | some k'' => {
      simp
      simp[Fin.find_eq_some_iff] at hf
      unfold isShorterCycleOf at hf
      have hxz':=hxz (x.take k''.val) hf.left
      cases eq_nil_or_exists_take_of_isCycleOf hxy with
      | inl hxy' => {
        simp[hxy'] at *
        exact hxz'.symm
      }
      | inr hxy' => {
        have ⟨k, hk⟩:=hxy'
        cases Nat.lt_or_eq_of_le k.is_le with
        | inl hkl => {
          have hf':=hf.right ⟨k.val, hkl⟩ (by{simp; exact hk ▸ hxy})
          simp[Fin.le_iff_val_le_val] at hf'
          simp at hxz'
          rw[←hk] at hxz'
          simp[Nat.not_le_of_gt k''.is_lt] at hxz'
          rw[←hk]
          simp[le_antisymm hf' hxz']
        }
        | inr hkl => {
          simp[hkl] at hk
          rw[←hk]
          rw[List.take_eq_self_iff]
          simp at hxz'
          exact hk ▸ hxz'
        }
      }
    }
  }
}
theorem eq_nil_or_length_le_of_isCycleOf{x y:StrNat n h}(hxy:x.isCycleOf y):x = [] ∨ y.length ≤ x.length:=by{
  match decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => {
    simp[hx]
    simp[isCycleOf_iff_exists_replicate_flatten] at hxy
    have ⟨k, hk⟩:=hxy
    induction k with
    | zero => simp at hk; contradiction
    | succ k' ih => {
      match decEq y [] with
      | isTrue hy => simp[hy] at hk; contradiction
      | isFalse hy => {
        rw[←hk]
        rw[List.replicate_succ, List.flatten_cons]
        simp
      }
    }
  }
}
theorem eq_nil_or_not_nil_and_length_le_of_isCycleOf{x y:StrNat n h}(hxy:x.isCycleOf y):x = [] ∨ (x ≠ [] ∧ y.length ≤ x.length):=by{
  match decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => {
    simp[hx]
    simp[isCycleOf_iff_exists_replicate_flatten] at hxy
    have ⟨k, hk⟩:=hxy
    induction k with
    | zero => simp at hk; contradiction
    | succ k' ih => {
      match decEq y [] with
      | isTrue hy => simp[hy] at hk; contradiction
      | isFalse hy => {
        rw[←hk]
        rw[List.replicate_succ, List.flatten_cons]
        simp
      }
    }
  }
}
theorem isCycleOf_iff_replicate_div_flatten{x y:StrNat n h}:(isCycleOf x y) = (List.flatten (List.replicate (x.length / y.length) y) = x):=by{
  induction ht:x.length / y.length generalizing x with
  | zero => {
    simp
    apply Iff.intro
    · {
      intro hx
      have ht':=eq_nil_or_not_nil_and_length_le_of_isCycleOf hx
      apply ht'.resolve_right
      simp[Nat.div_eq_zero_iff] at ht
      intro ⟨hl, hr⟩
      rw[lt_iff_not_ge] at ht
      simp[hr] at ht
      simp[ht, hl] at hx
    }
    · {
      intro hx
      simp[hx]
    }
  }
  | succ t' ih => {
    simp
    let x':=x.drop y.length
    have hx:x ≠ []:=by{intro hn; simp[hn] at ht}
    have hy:y ≠ []:=by{intro hn; simp[hn] at ht}
    have hxy:y.length ≤ x.length:=by{
        apply Nat.le_of_not_lt
        intro hn
        have hn':=Nat.div_eq_zero_iff.mpr (Or.inr hn)
        simp[hn'] at ht
    }
    have ih':=ih (x:=x') (by{
      unfold x'
      simp
      have ih'':=List.take_append_drop y.length x
      have ih'':=congrArg List.length ih''
      rw[List.length_append] at ih''
      rw[List.length_drop] at ih''
      rw[List.length_take] at ih''
      rw[←ih''] at ht
      have hy':y.length > 0:=by{simp[List.length_pos_iff]; exact hy}
      rw[min_eq_left hxy] at ht
      rw[Nat.add_div_left _ hy'] at ht
      simp at ht
      exact ht
    })
    unfold isCycleOf
    simp[hx, hy]
    rw[ih']
    unfold x'
    apply Iff.intro
    · {
      intro ⟨hl, hr⟩
      rw[List.replicate_succ, List.flatten_cons]
      rw[hr]
      have ih'':=List.take_append_drop y.length x
      rw[hl] at ih''
      exact ih''
    }
    · {
      intro h
      simp[←h, List.replicate_succ]
    }
  }
}
theorem minimalPeriod_le{x:StrNat n h}:x.minimalPeriod.length ≤ x.length:=by{
  have h:=isCycleOf_minimalPeriod (x:=x)
  have h':=eq_nil_or_length_le_of_isCycleOf h
  cases h' with
  | inl h' => simp[h']
  | inr h' => exact h'
}
@[simp] theorem minimalPeriod_eq_nil_iff{x:StrNat n h}:(x.minimalPeriod = []) = (x = []):=by{
  have ⟨k, hk⟩:=isCycleOf_iff_exists_replicate_flatten ▸ isCycleOf_minimalPeriod (x:=x)
  simp
  apply Iff.intro
  · intro h; simp[h] at hk; exact hk
  · intro h; simp[h]
}
@[simp] theorem not_nil_minimalPeriod_isCycleOf_iff{x y:StrNat n h}(hx:x ≠ []):(x.minimalPeriod.isCycleOf y) = (x.minimalPeriod = y):=by{
  simp
  apply Iff.intro
  · {
    intro h'
    rw[minimalPeriod_eq_iff]
    apply And.intro
    · {
      simp[isCycleOf_iff_exists_replicate_flatten] at *
      have ⟨k, hk⟩:=h'
      have ⟨hl, hr⟩:=minimalPeriod_eq_iff (y:=x.minimalPeriod) ▸ rfl
      simp[isCycleOf_iff_exists_replicate_flatten] at hl
      have ⟨m, hm⟩:=hl
      use k * m
      rw[←hm]
      rw[←hk]
      rw[Nat.mul_comm, List.replicate_flatten_mul]
    }
    · {
      intro z hxz
      have hxyl:=eq_nil_or_length_le_of_isCycleOf h'
      simp[minimalPeriod_eq_nil_iff, hx] at hxyl
      unfold minimalPeriod at h'
      match hf:Fin.find x.isShorterCycleOf with
      | none => {
        simp[hf] at h'
        simp[Fin.find_eq_none_iff] at hf
        have h'':=eq_nil_or_exists_take_of_isCycleOf h'
        have hxz':=eq_nil_or_exists_take_of_isCycleOf hxz
        simp[hx] at h'' hxz'
        have ⟨kx, hkx⟩:=h''
        have ⟨ky, hky⟩:=hxz'
        cases Nat.lt_or_eq_of_le ky.is_le with
        | inl hkyl => {
          let ky':Fin x.length:=⟨ky.val, hkyl⟩
          have hf':=hf ky'
          unfold isShorterCycleOf ky' at hf'
          simp at hf'
          simp[hky] at hf'
          contradiction
        }
        | inr hkyl => {
          cases Nat.lt_or_eq_of_le kx.is_le with
          | inl hkxl => {
            let kx':Fin x.length:=⟨kx.val, hkxl⟩
            have hf':=hf kx'
            unfold isShorterCycleOf kx' at hf'
            simp[hkx] at hf'
            contradiction
          }
          | inr hkxl => {
            rw[←hkx, ←hky]
            simp[hkxl, hkyl]
          }
        }
      }
      | some k => {
        simp[hf] at h'
        simp[Fin.find_eq_some_iff] at hf
        have hxz':=eq_nil_or_exists_take_of_isCycleOf hxz
        simp[hx] at hxz'
        have ⟨k', hk⟩:=hxz'
        cases Nat.lt_or_eq_of_le k'.is_le with
        | inl hkl => {
          let k'':Fin x.length:=⟨k'.val, hkl⟩
          have hf':=hf.right k'' (by{
            unfold isShorterCycleOf k''
            simp[hk]
            exact hxz
          })
          unfold isShorterCycleOf at hf
          rw[←hk]
          simp
          have h'':=eq_nil_or_length_le_of_isCycleOf h'
          cases decEq (h:=h) (x.take k.val) [] with
          | isTrue hx' => {
            simp[hx'] at hf
            simp[hf.left] at hx
          }
          | isFalse hx => {
            simp[hx] at h''
            have hy:List.length y ≤ k'.val:=by{
              apply Nat.le_trans h''
              have hf':=Fin.le_iff_val_le_val.mp hf'
              unfold k'' at hf'
              simp at hf'
              exact hf'
            }
            apply And.intro hy
            apply Nat.le_trans hy
            apply k'.is_le
          }
        }
        | inr hkl => {
          simp[hkl] at hk
          simp[←hk]
          apply Nat.le_trans hxyl
          apply minimalPeriod_le
        }
      }
    }
  }
  · {
    intro h
    simp[h]
  }
}
@[simp] theorem minimalPeriod_idemp(x:StrNat n h):x.minimalPeriod.minimalPeriod = x.minimalPeriod:=by{
  rw[minimalPeriod_eq_iff]
  simp
  cases decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => simp[not_nil_minimalPeriod_isCycleOf_iff hx]
}
theorem rotate_minimalPeriod_length_eq(x:StrNat n h):x.rotate x.minimalPeriod.length = x:=by{
  have ⟨k, hk⟩:=isCycleOf_iff_exists_replicate_flatten ▸ isCycleOf_minimalPeriod (x:=x)
  induction k with
  | zero => simp at hk; simp[hk]
  | succ k' ih => {
    rw[List.replicate_succ, List.flatten_cons] at hk
    apply Eq.trans (congrArg (List.rotate · x.minimalPeriod.length) hk.symm)
    simp
    rw[←List.flatten_concat, ←List.replicate_succ', List.replicate_succ, List.flatten_cons]
    exact hk
  }
}
theorem cycleEq_rotate_neg_one{x y:StrNat n h}:cycleEq (h:=h) (x.rotate (x.length - 1)) (y.rotate (y.length - 1)) = cycleEq x y:=by{
  simp
  apply Iff.intro
  · {
    intro h
    have h':=(cycleEq_rotate_iff (k:=1)).mpr h
    rw[List.rotate_rotate, List.rotate_rotate] at h'
    match x, y with
    | [], [] | [], _::_ | _::_, [] | _::_, _::_ => simp at h'; exact h'
  }
  · {
    intro hxy
    have h_lemma(x:StrNat n h):cycleEq (h:=h) (x.rotate (x.length - 1)) (x.minimalPeriod.rotate (x.minimalPeriod.length - 1)):=by{
      have ⟨k, hk⟩:=isCycleOf_iff_exists_replicate_flatten ▸ isCycleOf_minimalPeriod (x:=x)
      have hk':=congrArg List.length hk
      simp at hk'
      simp[←hk']
      induction k with
      | zero => simp at hk; simp[hk]; apply cycleEq_refl
      | succ k' ih => {
        rw[Nat.succ_mul]
        cases decEq x [] with
        | isTrue hx => {
          simp[hx]
          apply cycleEq_refl
        }
        | isFalse hx => {
          have hxl_lemma:x.minimalPeriod.length ≥ 1:=by{
            apply Nat.succ_le_of_lt
            apply List.ne_nil_iff_length_pos.mp
            simp
            rw[minimalPeriod_eq_nil_iff]
            exact hx
          }
          rw[Nat.add_sub_assoc hxl_lemma]
          rw[←List.rotate_rotate]
          have h{x:StrNat n h}(k:Nat):x.rotate (k * x.minimalPeriod.length) = x:=by{
            induction k with
            | zero => simp
            | succ k' ih => {
              rw[Nat.succ_mul, ←List.rotate_rotate, ih]
              exact rotate_minimalPeriod_length_eq x
            }
          }
          rw[h]
          rw[cycleEq_rotate_iff]
          unfold cycleEq
          simp
        }
      }
    }
    apply cycleEq_trans (h_lemma x)
    apply cycleEq_symm
    apply cycleEq_trans (h_lemma y)
    unfold cycleEq at hxy
    simp[hxy]
    apply cycleEq_refl
  }
}

theorem not_nil_minimalPeriod_getLast{x:StrNat n h}(hx:x ≠ []):x.minimalPeriod.getLast (by{simp;rw[minimalPeriod_eq_nil_iff]; exact hx}) = x.getLast hx:=by{
  have ⟨k, hk⟩:=isCycleOf_iff_exists_replicate_flatten ▸ isCycleOf_minimalPeriod (x:=x)
  induction k with
  | zero => simp at *; contradiction
  | succ k' ih => {
    have h':=List.replicate_flatten_getLast_eq (by{simp;exact hx}:x.minimalPeriod ≠ []) (by{simp}:k' + 1 ≠ 0)
    simp[hk] at h'
    exact h'.symm
  }
}

theorem not_nil_cycleEq_getLast_eq{x y:StrNat n h}(hx:x ≠ [])(hy:y ≠ [])(hxy:cycleEq x y):x.getLast hx = y.getLast hy:=by{
  unfold cycleEq at hxy
  have h0:=not_nil_minimalPeriod_getLast hx
  have h1:=not_nil_minimalPeriod_getLast hy
  simp[←hxy] at h1
  exact h0.symm.trans h1
}
theorem isCycleOf_refl(x:StrNat n h):x.isCycleOf x:=by{
  rw[isCycleOf_iff_replicate_div_flatten]
  cases Nat.eq_zero_or_pos x.length with
  | inl hx => simp at hx; simp[hx]
  | inr hx => simp[Nat.div_self hx]
}
theorem isCycleOf_trans{x y z:StrNat n h}(hxy:x.isCycleOf y)(hyz:y.isCycleOf z):x.isCycleOf z:=by{
  simp[isCycleOf_iff_exists_replicate_flatten] at *
  have ⟨kxy, hxy'⟩:=hxy
  have ⟨kyz, hyz'⟩:=hyz
  use kxy * kyz
  rw[List.replicate_flatten_mul, hyz', hxy']
}
theorem isCycleOf_antisymm{x y:StrNat n h}(hxy:x.isCycleOf y)(hyx:y.isCycleOf x):x = y:=by{
  cases decEq x [] with
  | isTrue hx => simp[hx] at *; simp[hyx]
  | isFalse hx => {
    have hy:¬y = []:=by{intro hn; simp[hn] at hxy; contradiction}
    have hxy':=eq_nil_or_length_le_of_isCycleOf hxy
    have hyx':=eq_nil_or_length_le_of_isCycleOf hyx
    simp[hx] at hxy'
    simp[hy] at hyx'
    have hxy'':=le_antisymm hyx' hxy'
    have hxy''':=isCycleOf_iff_replicate_div_flatten ▸ hxy
    simp[hxy''] at hxy'''
    rw[Nat.div_self] at hxy'''
    · {simp at hxy'''; exact hxy'''.symm}
    · {rw[List.length_pos_iff]; exact hy}
  }
}
theorem take_eq_of_not_nil_isCycleOf{x y:StrNat n h}(hx:x ≠ [])(hxy:x.isCycleOf y):x.take y.length = y:=by{
  have hy:y ≠ []:=by{intro hn; simp[hn] at hxy; contradiction}
  unfold isCycleOf at hxy
  simp[hx, hy] at hxy
  exact hxy.left
}
theorem length_dvd_of_isCycleOf{x y:StrNat n h}(hxy:x.isCycleOf y):y.length ∣ x.length:=by{
  simp[isCycleOf_iff_replicate_div_flatten] at hxy
  rw[←hxy]
  simp
}
theorem offset_eq_of_isCycleOf{x y:StrNat n h}(hxy:x.isCycleOf y):∀k:Fin (x.length - y.length), x.get (k.castLE (Nat.sub_le _ _)) = x.get ⟨k.val + y.length, by{rw[Nat.add_lt_iff_lt_sub_right]; exact k.is_lt}⟩:=by{
  intro k
  rw[isCycleOf_iff_replicate_div_flatten] at hxy
  induction ht:x.length / y.length generalizing x with
  | zero => simp[ht] at hxy; simp[hxy] at k; exact k.elim0
  | succ t' ih => {
    cases lt_or_ge k.val y.length with
    | inl hky => {
      match t' with
      | 0 => simp at ht; simp[ht] at hxy; simp[hxy] at k; exact k.elim0
      | t'' + 1 => {
        rw[ht] at hxy
        simp[List.replicate_succ, List.flatten_cons] at hxy
        simp[←hxy, hky]
      }
    }
    | inr hky => {
      have hxyl:=congrArg List.length hxy
      have hy:y ≠ []:=by{intro hy; simp[hy] at ht}
      simp[ht] at hxyl
      have ih':=@ih (List.replicate t' y).flatten (by{
        simp
        apply congrArg
        apply congrArg (List.replicate · y)
        rw[Nat.mul_div_cancel]
        rw[Nat.pos_iff_ne_zero]
        intro hy
        simp[hy] at ht
      }) ⟨k.val - y.length, by{
        apply Nat.sub_lt_sub_right
        · exact hky
        · {
          simp
          have hk:=k.is_lt
          simp[←hxyl, Nat.succ_mul] at hk
          exact hk
        }
      }⟩ (by{
        simp
        rw[Nat.mul_div_cancel]
        rw[List.length_pos_iff]
        exact hy
      })
      have hl:List.get x (k.castLE (Nat.sub_le _ _)) = List.get ((List.replicate (List.length x / List.length y) y).flatten) (k.castLE (by{rw[hxy]; apply Nat.sub_le})):=by{simp[hxy]}
      have hr:List.get x ⟨k.val + y.length, by{rw[Nat.add_lt_iff_lt_sub_right]; exact k.is_lt}⟩ = List.get ((List.replicate (List.length x / List.length y) y).flatten) ⟨k.val + y.length, by{rw[hxy]; rw[Nat.add_lt_iff_lt_sub_right]; exact k.is_lt}⟩:=by{simp[hxy]}
      rw[hr, hl]
      have hky':k.val - y.length + y.length = k.val:=Nat.sub_add_cancel hky
      have hxy':(List.replicate (List.length x / List.length y) y).flatten = y.append (List.replicate t' y).flatten:=by{simp[ht, List.replicate_succ];rw[List.flatten_cons]}
      simp at hxy'
      have ihl:(List.replicate t' y).flatten.get ⟨↑k - List.length y, by{rw[Nat.sub_lt_iff_lt_add hky]; simp; rw[←Nat.succ_mul, hxyl]; exact Nat.lt_of_lt_of_le k.is_lt (Nat.sub_le _ _)}⟩ = List.get ((List.replicate (List.length x / List.length y) y).flatten) ⟨k.val - y.length + y.length, by{simp[hky', ht, hxyl]; exact Nat.lt_of_lt_of_le k.is_lt (Nat.sub_le _ _)}⟩:=by{simp[hxy']}
      simp[hxy, hky'] at ih' ihl
      simp[hxy]
      rw[←ihl, ih']
      have ihr:(List.replicate t' y).flatten.get ⟨k.val, by{
        simp
        apply Nat.lt_of_add_lt_add_right (n:=y.length)
        rw[←Nat.succ_mul, hxyl, Nat.add_lt_iff_lt_sub_right]
        exact k.is_lt
      }⟩ = (List.replicate (List.length x / List.length y) y).flatten.get ⟨k.val + y.length, by{rw[hxy, Nat.add_lt_iff_lt_sub_right]; exact k.is_lt}⟩:=by{simp[hxy']}
      simp[hxy] at ihr
      exact ihr
    }
  }
}
theorem isCycleOf_iff_offset_eq_and_dvd_and_take_eq{x y:StrNat n h}:x.isCycleOf y = ((∀k:Fin (x.length - y.length), x.get (k.castLE (Nat.sub_le _ _)) = x.get ⟨k.val + y.length, by{rw[Nat.add_lt_iff_lt_sub_right]; exact k.is_lt}⟩) ∧ (y.length ∣ x.length) ∧ (x = [] ∨ (x ≠ [] ∧ x.take y.length = y))):=by{
  apply propext
  apply Iff.intro
  · {
    intro hxy
    apply And.intro (offset_eq_of_isCycleOf hxy)
    apply And.intro (length_dvd_of_isCycleOf hxy)
    cases decEq x [] with
    | isTrue hx => simp[hx]
    | isFalse hx => {
      simp[hx]
      unfold isCycleOf at hxy
      simp[hx] at hxy
      exact hxy.right.left
    }
  }
  · {
    intro ⟨hxyo, hxyl, hxyt⟩
    rw[dvd_iff_exists_eq_mul_left] at hxyl
    have ⟨k, hk⟩:=hxyl
    induction k generalizing x with
    | zero => simp at hk; simp[hk]
    | succ k' ih => {
      have hxy':y.length ≤ x.length:=by{rw[hk]; apply Nat.le_mul_of_pos_left; simp}
      have ih':=ih (x:=x.drop y.length) (by{
        intro s
        have hyx'':y.length + y.length < x.length:=by{
          have hs:=s.is_lt
          have hs'':=Nat.zero_lt_of_lt hs
          simp at hs''
          repeat rw[Nat.lt_sub_iff_add_lt] at hs''
          simp at hs''
          exact hs''
        }
        have hxyo':=hxyo ⟨s.val + y.length, by{
          have hs:=s.is_lt
          simp at hs
          have hs':=Nat.add_lt_add_right hs y.length
          rw[Nat.sub_add_cancel] at hs'
          · exact hs'
          · {
            rw[Nat.le_sub_iff_add_le]
            · exact Nat.le_of_lt hyx''
            · exact hxy'
          }
        }⟩
        simp
        simp at hxyo'
        simp[Nat.add_comm y.length]
        exact hxyo'
      }) (by{
        use k'
        simp
        rw[hk, Nat.succ_mul]
        rw[Nat.add_sub_cancel]
      }) (by{
        cases instDecidableEqList (x.drop y.length) [] with
        | isTrue hx' => simp[hx']
        | isFalse hx' => {
          simp[hx']
          have hxyl':(List.take (List.length y) (List.drop (List.length y) x)).length = (x.take y.length).length:=by{
            simp[hxy']
            simp at hx'
            rw[Nat.le_sub_iff_add_le hxy']
            match k' with
            | 0 => simp at hk; simp[hk] at hx'
            | _ + 1 => {
              rw[hk]
              simp[Nat.succ_mul]
            }
          }
          have hx:x ≠ []:=by{intro hx; simp[hx] at hx'}
          simp[hx] at hxyt
          apply (Eq.trans · hxyt)
          apply List.forall_get_eq hxyl'
          intro k
          simp
          have hxyo':=hxyo (k.castLE (by{simp}))
          simp at hxyo'
          simp[Nat.add_comm]
          exact hxyo'.symm
        }
      }) (by{simp; rw[hk, Nat.succ_mul]; rw[Nat.add_sub_cancel]})
      cases decEq y [] with
      | isTrue hy => {
        have hx:x = []:=by{simp[hy] at hk; exact hk}
        simp[hx]
      }
      | isFalse hy => {
        have hx:x ≠ []:=by{
          rw[List.ne_nil_iff_length_pos]
          have hy:=List.ne_nil_iff_length_pos.mp hy
          exact Nat.lt_of_lt_of_le hy hxy'
        }
        unfold isCycleOf
        simp[hx, hy]
        apply (And.intro · ih')
        simp[hx] at hxyt
        exact hxyt
      }
    }
  }
}
theorem isCycleOf_get_pos_translation{x y:StrNat n h}{k a:ℕ}(hxy:x.isCycleOf y)(hk':k + a * y.length < x.length):x.get ⟨k, Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk'⟩ = x.get ⟨k + a * y.length, hk'⟩:=by{
  induction a with
  | zero => simp
  | succ a' ih => {
    have hk:k < x.length:=Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk'
    have hk'':k + a' * y.length < x.length:=by{
      apply (Nat.lt_of_le_of_lt · hk')
      rw[Nat.succ_mul, ←Nat.add_assoc]
      apply Nat.le_add_right
    }
    have hx:x ≠ []:=by{intro hx; simp[hx] at hk}
    have hy:y ≠ []:=by{intro hy; simp[hy] at hxy; contradiction}
    have hp:=offset_eq_of_isCycleOf hxy ⟨k + a' * y.length, by{rw[Nat.lt_sub_iff_add_lt]; rw[Nat.add_assoc, ←Nat.succ_mul]; exact hk'}⟩
    rw[ih]
    · {
      simp at hp
      simp[Nat.succ_mul, ←Nat.add_assoc]
      exact hp
    }
  }
}
theorem isCycleOf_get_neg_translation{x y:StrNat n h}{k a:ℕ}(hxy:x.isCycleOf y)(hk:k < x.length)(hk'p:k ≥ a * y.length):x.get ⟨k, hk⟩ = x.get ⟨k - a * y.length, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk⟩:=by{
  induction a with
  | zero => simp
  | succ a' ih => {
    have hx:x ≠ []:=by{intro hx; simp[hx] at hk}
    have hy:y ≠ []:=by{intro hy; simp[hy] at hxy; contradiction}
    have hk'p':k ≥ a' * y.length:=by{
      apply Nat.le_trans (m:=(a' + 1) * y.length)
      · apply Nat.mul_le_mul_right; simp
      · exact hk'p
    }
    have ih':=ih hk'p'
    rw[ih']
    symm
    have h_lemma:k - (a' + 1) * List.length y + 1 * List.length y = k - a' * List.length y:=by{
      simp[Nat.succ_mul, Nat.sub_add_eq]
      rw[Nat.sub_add_cancel]
      rw[Nat.le_sub_iff_add_le]
      · rw[Nat.add_comm, ←Nat.succ_mul]; exact hk'p
      · exact hk'p'
    }
    have hp:=isCycleOf_get_pos_translation (k:=k - (a' + 1) * y.length) (a:=1) hxy (by{rw[h_lemma]; apply (Nat.lt_of_le_of_lt · hk); apply Nat.sub_le})
    simp at h_lemma
    simp[h_lemma] at hp
    simp
    exact hp
  }
}
theorem isCycleOf_length_eq{x y:StrNat n h}(hxy:x.isCycleOf y)(hxyl:x.length = y.length):x = y:=by{
  cases decEq x [] with
  | isTrue hx => simp[hx] at hxyl; rw[Eq.comm] at hxyl; simp at hxyl;simp[hx, hxyl]
  | isFalse hx => {
    unfold isCycleOf at hxy
    simp[hx] at hxy
    simp[←hxyl] at hxy
    exact hxy.right
  }
}
theorem isCycleOf_get_bi_translation{x y z:StrNat n h}{k a b:ℕ}(hxy:x.isCycleOf y)(hxz:x.isCycleOf z)(hk:k < x.length)(hk'p:k + a * y.length ≥ b * z.length)(hk':k + a * y.length - b * z.length < x.length):x.get ⟨k, hk⟩ = x.get ⟨k + a * y.length - b * z.length, hk'⟩:=by{
  induction b generalizing a with
  | zero => {
    simp
    simp at hk'
    have ih:=isCycleOf_get_pos_translation hxy hk'
    simp at ih
    exact ih
  }
  | succ b' ihb => {
    cases lt_or_ge (k + a * y.length - b' * z.length) x.length with
    | inl hk'' => {
      have hk'p':k + a * y.length ≥ b' * z.length:=by{
        apply (Nat.le_trans · hk'p)
        rw[Nat.succ_mul]
        simp
      }
      have ihb':=ihb hk'p' hk''
      have hk'p_lemma:k + a * List.length y - b' * z.length ≥ 1 * List.length z:=by{
        simp
        rw[Nat.le_sub_iff_add_le hk'p']
        rw[Nat.add_comm, ←Nat.succ_mul]
        exact hk'p
      }
      have hn:=isCycleOf_get_neg_translation hxz hk'' hk'p_lemma
      simp at hn
      rw[ihb']
      simp[hn, Nat.succ_mul, Nat.sub_sub]
    }
    | inr hk'' => {

      induction a with
      | zero => {
        simp at hk'p hk' hk''
        have hn:=isCycleOf_get_neg_translation hxz hk hk'p
        simp at hn
        simp
        exact hn
      }
      | succ a' iha => {
        have hx:x ≠ []:=by{intro hx; simp[hx] at hk}
        have hy:y ≠ []:=by{intro hy; simp[hy] at hxy; contradiction}
        have hz:z ≠ []:=by{intro hz; simp[hz] at hxz; contradiction}
        have hxy':=eq_nil_or_length_le_of_isCycleOf hxy
        have hxz':=eq_nil_or_length_le_of_isCycleOf hxz
        have hxy'':=length_dvd_of_isCycleOf hxy
        have hxz'':=length_dvd_of_isCycleOf hxz
        rw[Nat.dvd_iff_div_mul_eq] at hxy'' hxz''
        simp[hx] at hxy' hxz'
        have hk'_lemma:k + a' * y.length - (b' + 1) * z.length ≤ k + (a' + 1) * y.length - (b' + 1) * z.length:=by{
          apply Nat.sub_le_sub_right
          simp[Nat.succ_mul]
        }
        have h0:k + (a' + 1) * y.length - (b' + 1) * z.length ≥ x.length - z.length:=by{
          rw[Nat.succ_mul b', ←Nat.sub_sub]
          apply Nat.sub_le_sub_right
          exact hk''
        }
        cases lt_or_ge (k + a' * y.length) ((b' + 1) * z.length) with
        | inl hk'p' => {
          have h1:k + (a' + 1) * y.length - (b' + 1) * z.length < y.length:=by{
            rw[Nat.sub_lt_iff_lt_add hk'p]
            rw[Nat.succ_mul]
            rw[←Nat.add_assoc, Nat.add_comm]
            apply Nat.add_lt_add_left
            exact hk'p'
          }
          have h2:=Nat.lt_of_le_of_lt h0 h1
          have hyzx:y.length = x.length ∨ z.length = x.length:=by{
            rw[Nat.sub_lt_iff_lt_add hxz'] at h2
            match hyx:x.length / y.length, hzx:x.length / z.length with
            | 0, _ => simp[hyx] at hxy''; rw[Eq.comm] at hxy''; simp at hxy''; contradiction
            | _, 0 => simp[hzx] at hxz''; rw[Eq.comm] at hxz''; simp at hxz''; contradiction
            | 1, _ => simp[hyx] at hxy''; simp[hxy'']
            | _, 1 => simp[hzx] at hxz''; simp[hxz'']
            | txy + 2, txz + 2 => {
              apply False.elim
              apply Nat.not_le_of_lt h2
              have hy':y.length ≤ x.length / 2:=by{
                rw[Nat.le_div_iff_mul_le (by{simp})]
                rw[←hxy'', hyx]
                simp[Nat.add_assoc]
                rw[Nat.mul_comm, Nat.add_mul]
                simp
              }
              have hz':z.length ≤ x.length / 2:=by{
                rw[Nat.le_div_iff_mul_le (by{simp})]
                rw[←hxz'', hzx]
                simp[Nat.add_assoc]
                rw[Nat.mul_comm, Nat.add_mul]
                simp
              }
              have hyz':=Nat.add_le_add hy' hz'
              apply le_trans hyz'
              rw[←Nat.mul_two]
              apply Nat.div_mul_le_self
            }
          }
          have hyzx':y.length.gcd z.length = z.length ∨ y.length.gcd z.length = y.length:=by{
            simp[Nat.gcd_eq_left_iff_dvd, Nat.gcd_eq_right_iff_dvd]
            apply hyzx.imp
            · intro hyx; simp[hyx]; exact length_dvd_of_isCycleOf hxz
            · intro hzx; simp[hzx]; exact length_dvd_of_isCycleOf hxy
          }
          have hyx:(a' + 1) * y.length = (a' + 1) * (y.length / (y.length.gcd z.length)) * (y.length.gcd z.length):=by{rw[Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd _ _).left]}
          have hzx:(b' + 1) * z.length = (b' + 1) * (z.length / (y.length.gcd z.length)) * (y.length.gcd z.length):=by{rw[Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd _ _).right]}
          cases le_total ((a' + 1) * (List.length y / (List.length y).gcd (List.length z))) ((b' + 1) * (List.length z / (List.length y).gcd (List.length z))) with
          | inl hyzx'' => {
            have hyzx''':=Nat.mul_le_mul_right (y.length.gcd z.length) hyzx''
            rw[Nat.mul_assoc, Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd _ _).left, Nat.div_mul_cancel (Nat.gcd_dvd _ _).right] at hyzx'''
            have hyzx_lemma:k + (a' + 1) * List.length y - (b' + 1) * List.length z = k - ((b' + 1) * (List.length z / (List.length y).gcd (List.length z)) - (a' + 1) * (List.length y / (List.length y).gcd (List.length z))) * (y.length.gcd z.length):=by{
              rw[Nat.sub_mul, Nat.mul_assoc, Nat.mul_assoc]
              rw[Nat.div_mul_cancel (Nat.gcd_dvd _ _).left, Nat.div_mul_cancel (Nat.gcd_dvd _ _).right]
              rw[Nat.sub_sub_right]
              exact hyzx'''
            }
            have hyzx_hn_lemma:k ≥ ((b' + 1) * (List.length z / (List.length y).gcd (List.length z)) - (a' + 1) * (List.length y / (List.length y).gcd (List.length z))) * (List.length y).gcd (List.length z):=by{
              rw[Nat.sub_mul, Nat.mul_assoc, Nat.mul_assoc]
              rw[Nat.div_mul_cancel (Nat.gcd_dvd _ _).left, Nat.div_mul_cancel (Nat.gcd_dvd _ _).right]
              apply Nat.sub_le_of_le_add
              exact hk'p
            }
            cases hyzx' with
            | inl hyzx' => {
              have hyzx_hn:=isCycleOf_get_neg_translation hxz (k:=k) (a:=(b' + 1) * (List.length z / (List.length y).gcd (List.length z)) - (a' + 1) * (List.length y / (List.length y).gcd (List.length z))) hk (by{
                nth_rewrite 4 [←hyzx']
                exact hyzx_hn_lemma
              })
              simp[hyzx_lemma]
              simp[hyzx']
              simp[hyzx'] at hyzx_hn
              exact hyzx_hn
            }
            | inr hyzx' => {
              have hyzx_hn:=isCycleOf_get_neg_translation hxy (k:=k) (a:=(b' + 1) * (List.length z / (List.length y).gcd (List.length z)) - (a' + 1) * (List.length y / (List.length y).gcd (List.length z))) hk (by{
                nth_rewrite 4 [←hyzx']
                exact hyzx_hn_lemma
              })
              simp[hyzx_lemma]
              simp[hyzx']
              simp[hyzx'] at hyzx_hn
              exact hyzx_hn
            }
          }
          | inr hyzx'' => {
            have hyzx''':=Nat.mul_le_mul_right (y.length.gcd z.length) hyzx''
            rw[Nat.mul_assoc, Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd _ _).left, Nat.div_mul_cancel (Nat.gcd_dvd _ _).right] at hyzx'''
            have hyzx_lemma:k + (a' + 1) * List.length y - (b' + 1) * List.length z = k + ((a' + 1) * (List.length y / (List.length y).gcd (List.length z)) - (b' + 1) * (List.length z / (List.length y).gcd (List.length z))) * (y.length.gcd z.length):=by{
              rw[Nat.sub_mul, Nat.mul_assoc, Nat.mul_assoc]
              rw[Nat.div_mul_cancel (Nat.gcd_dvd _ _).left, Nat.div_mul_cancel (Nat.gcd_dvd _ _).right]
              rw[Nat.add_sub_assoc]
              exact hyzx'''
            }
            cases hyzx' with
            | inl hyzx' => {
              have hyzx_hp:=isCycleOf_get_pos_translation hxz (k:=k) (a:=(a' + 1) * (List.length y / (List.length y).gcd (List.length z)) - (b' + 1) * (List.length z / (List.length y).gcd (List.length z))) (by{
                nth_rewrite 4 [←hyzx']
                rw[←hyzx_lemma]
                exact hk'
              })
              simp[hyzx_lemma]
              simp[hyzx']
              simp[hyzx'] at hyzx_hp
              exact hyzx_hp
            }
            | inr hyzx' => {
              have hyzx_hp:=isCycleOf_get_pos_translation hxy (k:=k) (a:=(a' + 1) * (List.length y / (List.length y).gcd (List.length z)) - (b' + 1) * (List.length z / (List.length y).gcd (List.length z))) (by{
                nth_rewrite 4 [←hyzx']
                rw[←hyzx_lemma]
                exact hk'
              })
              simp[hyzx_lemma]
              simp[hyzx']
              simp[hyzx'] at hyzx_hp
              exact hyzx_hp
            }
          }
        }
        | inr hkp' => {
          have hkp'':b' * z.length ≤ k + a' * y.length:=by{
            apply (le_trans · hkp')
            rw[Nat.succ_mul]
            simp
          }
          cases lt_or_ge (k + a' * y.length - b' * z.length) x.length with
          | inl hk''' => {
            have ihb':=ihb hkp'' hk'''
            rw[ihb']
            have hn_lemma:k + a' * y.length - b' * z.length - 1 * z.length = k + a' * y.length - (b' + 1) * z.length:=by{rw[Nat.add_mul, ←Nat.sub_sub]}
            have hn:=isCycleOf_get_neg_translation hxz (k:=k + a' * y.length - b' * z.length) (a:=1) hk''' (by{
              apply Nat.le_sub_of_add_le
              rw[Nat.add_comm, ←Nat.add_mul]
              exact hkp'
            })
            rw[hn]
            have hp_lemma:k + a' * List.length y - (b' + 1) * List.length z + 1 * List.length y = k + (a' + 1) * y.length - (b' + 1) * z.length:=by{
              rw[Nat.succ_mul a', ←Nat.add_assoc, Nat.one_mul]
              rw[←Nat.sub_add_comm]
              exact hkp'
            }
            have hp:=isCycleOf_get_pos_translation hxy (k:=k + a' * y.length - (b' + 1) * z.length) (a:=1) (by{
              rw[hp_lemma]
              exact hk'
            })
            simp at hn_lemma
            simp[hn_lemma]
            simp at hp hp_lemma
            simp[hp_lemma] at hp
            exact hp
          }
          | inr hk''' => {
            have iha':=iha hkp' (Nat.lt_of_le_of_lt hk'_lemma hk') hk'''
            rw[iha']
            have hp_lemma:k + a' * List.length y - (b' + 1) * List.length z + 1 * List.length y = k + (a' + 1) * y.length - (b' + 1) * z.length:=by{
              rw[Nat.succ_mul a', ←Nat.add_assoc, Nat.one_mul]
              rw[←Nat.sub_add_comm]
              exact hkp'
            }
            have hp:=isCycleOf_get_pos_translation hxy (k:=k + a' * y.length - (b' + 1) * z.length) (a:=1) (by{
              rw[hp_lemma]
              exact hk'
            })
            simp at hp hp_lemma
            simp[hp_lemma] at hp
            exact hp
          }
        }
      }
    }
  }
}
theorem isCycleOf_not_nil_gcd_left{x y z:StrNat n h}(hx:x ≠ [])(hxy:x.isCycleOf y)(hxz:x.isCycleOf z):y.isCycleOf (x.take (Nat.gcd y.length z.length)):=by{
  have hy:y ≠ []:=by{intro hy; simp[hy] at hxy; contradiction}
  have hz:z ≠ []:=by{intro hz; simp[hz] at hxz; contradiction}
  have hxy':=eq_nil_or_length_le_of_isCycleOf hxy
  have hxz':=eq_nil_or_length_le_of_isCycleOf hxz
  simp[hx] at hxy' hxz'
  have hyzx:min (y.length.gcd z.length) x.length = y.length.gcd z.length:=by{
    simp
    apply Nat.le_trans Nat.gcd_le_max
    simp
    exact ⟨hxy', hxz'⟩
  }
  rw[isCycleOf_iff_offset_eq_and_dvd_and_take_eq]
  apply And.intro
  · {
    intro k
    have he:=Nat.extendEuclidean'Calc_bezout (x:=y.length) (y:=z.length)
    unfold Nat.extendEuclidean'Calc at he
    have hk:k < x.length:=by{
      apply Nat.lt_of_lt_of_le k.is_lt
      apply Nat.le_trans (Nat.sub_le _ _)
      exact hxy'
    }
    have hxy'':=isCycleOf_iff_replicate_div_flatten ▸ hxy
    have hxy''_lemma:=(Nat.eq_zero_or_eq_succ_pred (x.length / y.length)).resolve_left (by{
      intro hxy''_lemma
      simp[hxy''_lemma] at hxy''
      simp[hxy''] at hk
    })
    rw[hxy''_lemma, List.replicate_succ, List.flatten_cons] at hxy''
    have hlr_lemma{k:ℕ}(hk:k < x.length):x.get ⟨k, hk⟩ = (List.append y (List.replicate (List.length x / List.length y).pred y).flatten).get ⟨k, by{
      simp
      rw[Nat.add_comm, ←Nat.succ_mul]
      simp
      simp at hxy''_lemma
      rw[←hxy''_lemma]
      rw[Nat.div_mul_cancel (length_dvd_of_isCycleOf hxy)]
      exact hk
    }⟩:=by{
      simp at hxy''
      simp[hxy'']
    }
    have hl:y.get ⟨k.val, Nat.lt_of_lt_of_le k.is_lt (Nat.sub_le _ _)⟩ = x.get ⟨k.val, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le k.is_lt (Nat.sub_le _ _)) hxy'⟩:=by{
      rw[hlr_lemma]
      simp[Nat.lt_of_lt_of_le k.is_lt (Nat.sub_le _ _)]
    }
    have hr_lemma:k.val + y.length.gcd z.length < y.length:=by{
      have hk'':=Nat.add_lt_add_right k.is_lt (y.length.gcd x.length)
      simp[hyzx] at hk''
      rw[Nat.lt_sub_iff_add_lt] at hk''
      exact hk''
    }
    have hr:y.get ⟨k.val + (x.take (y.length.gcd z.length)).length, by{simp[hyzx]; exact hr_lemma}⟩ = x.get ⟨k.val + y.length.gcd z.length, Nat.lt_of_lt_of_le hr_lemma hxy'⟩:=by{
      rw[hlr_lemma]
      simp[hyzx, hr_lemma]
    }
    simp at hl hr
    simp[hl, hr]
    match hc:((List.length y).extendEuclidean' (List.length z)).2.2 with
    | true => {
      simp[hc] at he
      have hk':=k.is_lt
      simp[hyzx] at hk'
      have hkp_lemma:(y.length.extendEuclidean' z.length).1 * y.length ≥ (y.length.extendEuclidean' z.length).2.1 * z.length:=by{
        have hkp_lemma:=Nat.gcd_pos_of_pos_left z.length (List.length_pos_of_ne_nil hy)
        rw[←he] at hkp_lemma
        rw[Nat.sub_pos_iff_lt] at hkp_lemma
        exact Nat.le_of_lt hkp_lemma
      }
      have hk''_lemma:k.val + ((List.length y).extendEuclidean' (List.length z)).1 * List.length y - ((List.length y).extendEuclidean' (List.length z)).2.1 * List.length z = k.val + (y.length.gcd z.length):=by{
        rw[Nat.add_sub_assoc, he]
        exact hkp_lemma
      }
      have hkp:k + (y.length.extendEuclidean' z.length).1 * y.length ≥ (y.length.extendEuclidean' z.length).2.1 * z.length:=by{
        apply Nat.le_trans hkp_lemma
        simp
      }
      have hk'':k.val + ((List.length y).extendEuclidean' (List.length z)).1 * List.length y - ((List.length y).extendEuclidean' (List.length z)).2.1 * List.length z < x.length:=by{
        rw[hk''_lemma]
        apply (Nat.lt_of_lt_of_le · hxy')
        have hk'':=Nat.add_lt_add_right hk' (y.length.gcd z.length)
        rw[Nat.sub_add_cancel (Nat.gcd_le_left _ (List.length_pos_of_ne_nil hy))] at hk''
        exact hk''
      }
      have ih:=isCycleOf_get_bi_translation (k:=k.val) (a:=(y.length.extendEuclidean' z.length).1) (b:=(y.length.extendEuclidean' z.length).2.1) hxy hxz hk hkp hk''
      have ih_lemma:k.val + (y.length.extendEuclidean' z.length).1 * y.length - (y.length.extendEuclidean' z.length).2.1 * z.length = k.val + (y.length.gcd z.length):=by{
        simp[←he]
        rw[Nat.add_sub_assoc]
        exact hkp_lemma
      }
      simp[ih_lemma] at ih
      exact ih
    }
    | false => {
      simp[hc] at he
      have hk':=k.is_lt
      simp[hyzx] at hk'
      have hkp_lemma:(y.length.extendEuclidean' z.length).1 * y.length ≤ (y.length.extendEuclidean' z.length).2.1 * z.length:=by{
        have hkp_lemma:=Nat.gcd_pos_of_pos_left z.length (List.length_pos_of_ne_nil hy)
        rw[←he] at hkp_lemma
        rw[Nat.sub_pos_iff_lt] at hkp_lemma
        exact Nat.le_of_lt hkp_lemma
      }
      have hk''_lemma:k.val + ((List.length y).extendEuclidean' (List.length z)).2.1 * List.length z - ((List.length y).extendEuclidean' (List.length z)).1 * List.length y = k.val + (y.length.gcd z.length):=by{
        rw[Nat.add_sub_assoc, he]
        exact hkp_lemma
      }
      have hkp:k + ((List.length y).extendEuclidean' (List.length z)).2.1 * List.length z ≥ (y.length.extendEuclidean' z.length).1 * y.length:=by{
        apply Nat.le_trans hkp_lemma
        simp
      }
      have hk'':k.val + ((List.length y).extendEuclidean' (List.length z)).2.1 * List.length z - ((List.length y).extendEuclidean' (List.length z)).1 * List.length y < x.length:=by{
        rw[hk''_lemma]
        apply (Nat.lt_of_lt_of_le · hxy')
        have hk'':=Nat.add_lt_add_right hk' (y.length.gcd z.length)
        rw[Nat.sub_add_cancel (Nat.gcd_le_left _ (List.length_pos_of_ne_nil hy))] at hk''
        exact hk''
      }
      have ih:=isCycleOf_get_bi_translation (k:=k.val) (a:=(y.length.extendEuclidean' z.length).2.1) (b:=(y.length.extendEuclidean' z.length).1) hxz hxy hk hkp hk''
      have ih_lemma:k.val + ((List.length y).extendEuclidean' (List.length z)).2.1 * List.length z - ((List.length y).extendEuclidean' (List.length z)).1 * List.length y = k.val + (y.length.gcd z.length):=by{
        simp[←he]
        rw[Nat.add_sub_assoc]
        exact hkp_lemma
      }
      simp[ih_lemma] at ih
      exact ih
    }
  }
  · {
    apply And.intro
    · {
      simp[hyzx]
      exact Nat.gcd_dvd_left _ _
    }
    · {
      simp[hy]
      unfold isCycleOf at hxy
      simp[hx, hy] at hxy
      simp[hyzx]
      rw[←hxy.left]
      simp[hxy']
      rw[List.take_take]
      apply congrArg x.take
      simp
      apply Nat.gcd_le_left
      rw[List.length_pos_iff]
      exact hy
    }
  }
}

theorem isCycleOf_not_nil_gcd_right{x y z:StrNat n h}(hx:x ≠ [])(hxy:x.isCycleOf y)(hxz:x.isCycleOf z):z.isCycleOf (x.take (Nat.gcd y.length z.length)):=by{
  rw[Nat.gcd_comm]
  exact isCycleOf_not_nil_gcd_left hx hxz hxy
}
theorem isCycleOf_gcd{x y z:StrNat n h}(hxy:x.isCycleOf y)(hxz:x.isCycleOf z):x.isCycleOf (x.take (Nat.gcd y.length z.length)):=by{
  cases decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => exact isCycleOf_trans hxy (isCycleOf_not_nil_gcd_left hx hxy hxz)
}
theorem isShorterCycleOf_gcd{x:StrNat n h}{k0 k1:ℕ}(hk0:k0 < x.length)(hk1:k1 < x.length)(hxk0:x.isShorterCycleOf ⟨k0, hk0⟩)(hxk1:x.isShorterCycleOf ⟨k1, hk1⟩):x.isShorterCycleOf ⟨Nat.gcd k0 k1, Nat.lt_of_le_of_lt Nat.gcd_le_max (max_lt_iff.mpr ⟨hk0, hk1⟩)⟩:=by{
  unfold isShorterCycleOf at *
  simp at *
  have h:=isCycleOf_gcd hxk0 hxk1
  simp[Nat.le_of_lt hk0, Nat.le_of_lt hk1] at h
  exact h
}

@[simp] theorem replicate_succ_minimalPeriod{x:StrNat n h}{k:Nat}:minimalPeriod (h:=h) (List.replicate k.succ x).flatten = x.minimalPeriod:=by{
  rw[minimalPeriod_eq_iff]
  apply And.intro
  · exact isCycleOf_trans replicate_flatten_isCycleOf isCycleOf_minimalPeriod
  · {
    have hxm:=isCycleOf_trans (replicate_flatten_isCycleOf (k:=k.succ) (x:=x)) isCycleOf_minimalPeriod
    intro z hxz
    cases decEq x [] with
    | isTrue hx => simp[hx]
    | isFalse hx => {
      have hx':(List.replicate k.succ x).flatten ≠ []:=by{simp; exact hx}
      have hz:z ≠ []:=by{intro hz; simp[hz] at hxz; contradiction}
      have hzm:=isCycleOf_not_nil_gcd_right hx' hxm hxz
      have hzm':=eq_nil_or_length_le_of_isCycleOf hzm
      simp[hz] at hzm'
      have hzm'':=eq_nil_or_length_le_of_isCycleOf hxz
      simp[hx'] at hzm''
      have hxm':=eq_nil_or_length_le_of_isCycleOf hxm
      simp[hx'] at hxm'
      cases hzm' with
      | inl hzm' => {
        have hxm'':=isCycleOf_not_nil_gcd_left hx' hxm hxz
        rw[not_nil_minimalPeriod_isCycleOf_iff hx] at hxm''
        rw[←hxm''] at hzm
        have hzm''':=eq_nil_or_length_le_of_isCycleOf hzm
        exact hzm'''.resolve_left hz
      }
      | inr hzm' => exact Nat.le_trans hxm' hzm'
    }
  }
}
@[simp] theorem replicate_succ_minimalPeriod_minimalPeriod{x:StrNat n h}{k:Nat}:minimalPeriod (h:=h) (List.replicate k.succ x.minimalPeriod).flatten = x.minimalPeriod:=by{
  rw[replicate_succ_minimalPeriod]
  simp
}
theorem rateq_of_minimalPeriod(x:StrNat n h):x.toNat * (n ^ x.minimalPeriod.length - 1) = x.minimalPeriod.toNat * (n ^ x.length - 1):=by{
  have ⟨k, hk⟩:=isCycleOf_iff_exists_replicate_flatten ▸ isCycleOf_minimalPeriod (x:=x)
  induction k generalizing x with
  | zero => {
    simp at hk
    simp[hk]
  }
  | succ k' ih => {
    rw[List.replicate_succ, List.flatten_cons] at hk
    have hkn:=congrArg toNat hk
    have hk'':=append_toNat x.minimalPeriod (List.replicate k' x.minimalPeriod).flatten
    simp at hk''
    rw[hk''] at hkn
    have hkl:=congrArg List.length hk
    simp at hkl
    rw[←hkn, ←hkl]
    match k' with
    | 0 => simp[List.flatten]
    | k'' + 1 => {
      have ih':=ih (List.replicate (k'' + 1) x.minimalPeriod).flatten (by{simp})
      simp at ih'
      rw[Nat.add_mul, Nat.mul_right_comm, ih']
      repeat rw[Nat.mul_sub]
      simp
      rw[Nat.add_comm, ←Nat.add_sub_assoc]
      · {
        apply congrArg (· - x.minimalPeriod.toNat)
        rw[Nat.sub_mul]
        rw[Nat.sub_add_cancel]
        · {rw[Nat.mul_assoc, ←Nat.pow_add']}
        · {rw[Nat.mul_right_comm]; apply Nat.le_mul_of_pos_right; apply Nat.pow_pos; exact n_pos h}
      }
      · {apply Nat.le_mul_of_pos_right; apply Nat.pow_pos; exact n_pos h}
    }
  }
}

def toCycleDecimal(x:StrNat n h)(k:ℕ):Digit n:=
  -- 从右往左
  if hx:x = [] then ⟨0, n_pos h⟩
  else x.get ⟨x.length - k % x.length - 1, by{
    rw[Nat.sub_sub]
    apply Nat.sub_lt_self
    · simp
    · {
      apply Nat.succ_le_of_lt
      apply Nat.mod_lt
      apply List.length_pos_iff.mpr
      exact hx
    }
  }⟩
def cycleDecimalEq(x y:StrNat n h):Prop:=
  x.toCycleDecimal = y.toCycleDecimal
theorem cycleDecimalEq_iff_def{x y:StrNat n h}:x.cycleDecimalEq y = ∀k, x.toCycleDecimal k = y.toCycleDecimal k:=by{
  simp[cycleDecimalEq]
  exact funext_iff
}
theorem cycleDecimal_symm{x y:StrNat n h}(hxy:x.cycleDecimalEq y):y.cycleDecimalEq x:=hxy.symm
theorem cycleDecimal_trans{x y z:StrNat n h}(hxy:x.cycleDecimalEq y)(hyz:y.cycleDecimalEq z):x.cycleDecimalEq z:=hxy.trans hyz
theorem isCycleOf_get{x y:StrNat n h}{k m:ℕ}(hxy:x.isCycleOf y)(hk:k < y.length)(hm:m * y.length + k < x.length):x.get ⟨m * y.length + k, hm⟩ = y.get ⟨k, hk⟩:=by{
  have hs:=isCycleOf_iff_replicate_div_flatten ▸ hxy
  have hx:x ≠ []:=by{rw[List.ne_nil_iff_length_pos]; exact Nat.zero_lt_of_lt hm}
  have hy:y ≠ []:=by{rw[List.ne_nil_iff_length_pos]; exact Nat.zero_lt_of_lt hk}
  induction ht:x.length / y.length generalizing x m with
  | zero => {
    simp[Nat.div_eq_zero_iff] at ht
    simp[hy] at ht
    have hxy':=eq_nil_or_length_le_of_isCycleOf hxy
    simp[hx] at hxy'
    have hxy':=Nat.not_lt_of_ge hxy'
    contradiction
  }
  | succ t' iht => {
    unfold isCycleOf at hxy
    simp[hx, hy] at hxy
    have htd:=List.take_append_drop y.length x
    rw[hxy.left] at htd
    induction m with
    | zero => {
      simp at hm
      have ihm:List.get y ⟨k, hk⟩ = List.get (x.take y.length) ⟨k, hxy.left.symm ▸ hk⟩:=by{simp[hxy.left]}
      rw[ihm]
      simp
    }
    | succ m' ihm => {
      have iht':=iht (x:=List.drop y.length x) (m:=m') hxy.right (by{
        simp
        rw[Nat.lt_sub_iff_add_lt, Nat.add_right_comm, ←Nat.succ_mul]
        exact hm
      }) (by{rw[←isCycleOf_iff_replicate_div_flatten]; exact hxy.right}) (by{
        rw[List.ne_nil_iff_length_pos]
        simp
        rw[Nat.succ_mul, Nat.add_right_comm, ←Nat.lt_sub_iff_add_lt] at hm
        exact Nat.zero_lt_of_lt hm
      }) (by{
        rw[←htd] at ht
        simp at ht
        rw[Nat.add_div_left _ (Nat.zero_lt_of_lt hk)] at ht
        simp at ht
        simp
        exact ht
      })
      rw[←iht']
      simp[Nat.succ_mul, Nat.add_right_comm]
      simp[Nat.add_comm]
    }
  }
}

theorem isCycleOf_not_nil_isCycleOf_minimalPeriod{x y:StrNat n h}(hx:x ≠ [])(hxy:x.isCycleOf y):y.isCycleOf x.minimalPeriod:=by{
  have hxm:=minimalPeriod_eq_iff ▸ (rfl:x.minimalPeriod = x.minimalPeriod)
  have hxym:=isCycleOf_gcd hxy hxm.left
  have hxm':=hxm.right _ hxym
  simp at hxm'
  have hxm'':=Nat.gcd_le_right y.length (List.length_pos_of_ne_nil (by{simp; rw[minimalPeriod_eq_nil_iff]; exact hx}):x.minimalPeriod.length > 0)
  have hxm''':=le_antisymm hxm'.left hxm''
  rw[Eq.comm] at hxm'''
  rw[Nat.gcd_eq_right_iff_dvd] at hxm'''
  rw[isCycleOf_iff_offset_eq_and_dvd_and_take_eq]
  simp[hxm''']
  have hy:y ≠ []:=by{intro hy; simp[hy] at hxy; contradiction}
  have hym:=hxm.right _ hxy
  have hxy':=isCycleOf_iff_replicate_div_flatten ▸ hxy
  have hxy'_lemma:=(Nat.eq_zero_or_eq_sub_one_add_one (n:=x.length / y.length)).resolve_left (by{intro hxy'_lemma; simp[hxy'_lemma] at hxy'; contradiction})
  rw[hxy'_lemma, List.replicate_succ, List.flatten_cons] at hxy'
  have hxy'':=(eq_nil_or_length_le_of_isCycleOf hxy).resolve_left hx
  have hxyt{k:ℕ}(hk:k < y.length):y.get ⟨k, hk⟩ = x.get ⟨k, Nat.lt_of_lt_of_le hk hxy''⟩:=by{
    have hxyt{k:ℕ}(hk:k < x.length):x.get ⟨k, hk⟩ = (List.append y (List.replicate (List.length x / List.length y - 1) y).flatten).get ⟨k, by{simp; rw[Nat.add_comm, ←Nat.succ_mul]; simp; rw[←hxy'_lemma]; rw[Nat.div_mul_cancel (length_dvd_of_isCycleOf hxy)]; exact hk}⟩:=by{simp[hxy']}
    simp at hxyt
    simp[hxyt, hk]
  }
  apply And.intro
  · {
    intro k
    have hxyt0:=hxyt (k:=k.val) (Nat.lt_of_lt_of_le k.is_lt (Nat.sub_le _ _))
    have hxyt1:=hxyt (k:=k.val + x.minimalPeriod.length) (by{
      have hk:=Nat.add_lt_add_right k.is_lt x.minimalPeriod.length
      rw[Nat.sub_add_cancel hym] at hk
      exact hk
    })
    simp at hxyt0 hxyt1
    simp[hxyt0, hxyt1]
    have hp:=isCycleOf_get_pos_translation hxm.left (k:=k.val) (a:=1) (Nat.lt_of_lt_of_le (by{
      simp
      have hk:=Nat.add_lt_add_right k.is_lt x.minimalPeriod.length
      rw[Nat.sub_add_cancel hym] at hk
      exact hk
    }) hxy'')
    simp at hp
    exact hp
  }
  · {
    simp[hy]
    have hyx:y = x.take y.length:=by{
      rw[←hxy']
      simp
    }
    rw[hyx, List.take_take]
    simp[hym]
    apply take_eq_of_not_nil_isCycleOf hx hxm.left
  }
}
theorem isCycleOf_not_nil_minimalPeriod{x y:StrNat n h}(hx:x ≠ [])(hxy:x.isCycleOf y):y.minimalPeriod = x.minimalPeriod:=by{
  rw[minimalPeriod_eq_iff]
  simp[isCycleOf_not_nil_isCycleOf_minimalPeriod hx hxy]
  intro z hyz
  have hxm:=minimalPeriod_eq_iff ▸ (Eq.refl x.minimalPeriod)
  have hxz:=isCycleOf_trans hxy hyz
  exact hxm.right _ hxz
}
theorem cycleEq_of_not_nil_isCycleOf{x y:StrNat n h}(hx:x ≠ [])(hxy:x.isCycleOf y):x.cycleEq y:=by{
  unfold cycleEq
  rw[isCycleOf_not_nil_minimalPeriod hx hxy]
}
theorem minimalPeriod_get{x:StrNat n h}{k m:ℕ}(hk:k < x.minimalPeriod.length)(hm:m * x.minimalPeriod.length + k < x.length):x.get ⟨m * x.minimalPeriod.length + k, hm⟩ = x.minimalPeriod.get ⟨k, hk⟩:=
  isCycleOf_get isCycleOf_minimalPeriod hk hm
theorem cycleDecimalEq_minimalPeriod{x:StrNat n h}:x.minimalPeriod.cycleDecimalEq x:=by{
  cases decEq x [] with
  | isTrue hx => simp[hx, cycleDecimalEq]
  | isFalse hx => {
    have hxm:=isCycleOf_iff_replicate_div_flatten ▸ isCycleOf_minimalPeriod (x:=x)
    unfold cycleDecimalEq
    apply funext
    intro k
    simp[toCycleDecimal, hx]
    have h_lemma_0:x.minimalPeriod.length > 0:=by{simp[List.length_pos_iff]; rw[minimalPeriod_eq_nil_iff]; exact hx}
    have h_lemma_1:x.length > 0:=by{simp[List.length_pos_iff]; exact hx}
    have h_lemma_2:k % x.minimalPeriod.length < x.minimalPeriod.length:=by{apply Nat.mod_lt; exact h_lemma_0}
    have h_lemma_3:x.length / x.minimalPeriod.length * x.minimalPeriod.length = x.length:=by{
      have h_lemma_3:=congrArg List.length hxm
      simp at h_lemma_3
      exact h_lemma_3
    }
    have h_lemma_4:k % x.length < x.length:=by{apply Nat.mod_lt; exact h_lemma_1}
    have ih:=minimalPeriod_get (x:=x) (k:=x.minimalPeriod.length - k % x.minimalPeriod.length - 1) (m:=(x.length / x.minimalPeriod.length - k % x.length / x.minimalPeriod.length - 1)) (by{
      rw[Nat.sub_sub]
      apply Nat.sub_lt
      · rw[List.length_pos_iff]; simp; rw[minimalPeriod_eq_nil_iff]; exact hx
      · simp
    }) (by{
      rw[Nat.sub_sub x.minimalPeriod.length _ 1]
      rw[←Nat.add_sub_assoc]
      · {
        rw[Nat.sub_mul, Nat.sub_mul]
        simp
        rw[Nat.sub_add_cancel]
        · {
          rw[h_lemma_3]
          rw[Nat.sub_sub]
          apply Nat.sub_lt h_lemma_1
          rw[Nat.add_succ]
          simp
        }
        · {
          apply Nat.le_sub_of_add_le
          rw[Nat.add_comm, ←Nat.succ_mul]
          apply Nat.mul_le_mul_right
          apply Nat.succ_le_of_lt
          apply Nat.div_lt_of_lt_mul
          rw[Nat.mul_comm, h_lemma_3]
          exact h_lemma_4
        }
      }
      · exact h_lemma_2
    })
    simp at ih
    have h_lemma_5:(List.length x / List.length x.minimalPeriod - k % List.length x / List.length x.minimalPeriod - 1) * List.length x.minimalPeriod +
      (List.length x.minimalPeriod - k % List.length x.minimalPeriod - 1) = x.length - k % x.length - 1:=by{
        rw[Nat.sub_sub x.minimalPeriod.length]
        rw[←Nat.add_sub_assoc]
        · {
          simp[Nat.sub_mul]
          rw[Nat.sub_add_cancel]
          · {
            simp[h_lemma_3]
            rw[Nat.sub_sub, Nat.sub_sub]
            apply congrArg
            rw[Nat.add_succ]
            simp
            have h_lemma_5:k % x.length % x.minimalPeriod.length = k % x.minimalPeriod.length:=by{
              rw[←h_lemma_3]
              simp
            }
            rw[←h_lemma_5]
            rw[Nat.mul_comm, Nat.div_add_mod]
          }
          · {
            apply Nat.le_sub_of_add_le
            rw[Nat.add_comm, ←Nat.succ_mul]
            apply Nat.mul_le_mul_right
            apply Nat.succ_le_of_lt
            apply Nat.div_lt_of_lt_mul
            rw[Nat.mul_comm, h_lemma_3]
            exact h_lemma_4
          }
        }
        · apply Nat.succ_le_of_lt; exact h_lemma_2
      }
    simp[h_lemma_5] at ih
    exact ih.symm
  }
}
theorem cycleDecimalEq_not_nil_isCycleOf{x y:StrNat n h}(hx:x ≠ [])(hxy:x.isCycleOf y):x.cycleDecimalEq y:=by{
  have h1:=cycleDecimalEq_minimalPeriod (x:=x)
  have h2:=cycleDecimalEq_minimalPeriod (x:=y)
  have h3:=isCycleOf_not_nil_minimalPeriod hx hxy
  rw[h3] at h2
  exact cycleDecimal_trans (cycleDecimal_symm h1) h2
}
theorem replicate_flatten_isCycleOf_take_of_offset{x:StrNat n h}{m:ℕ}(hmk:∀k, x.toCycleDecimal k = x.toCycleDecimal (k + m)):isCycleOf (h:=h) (List.replicate m x).flatten ((List.replicate m x).flatten.take m):=by{
  cases decEq x [] with
  | isTrue hx => simp[hx]; rw[List.nil_replicate_flatten]; simp
  | isFalse hx => {
    rw[isCycleOf_iff_offset_eq_and_dvd_and_take_eq]
    simp
    have hmx:m ≤ m * x.length:=by{
      apply Nat.le_mul_of_pos_right
      apply List.length_pos_of_ne_nil
      exact hx
    }
    simp[hmx]
    simp[eq_or_ne]
    intro k
    have hg:=List.replicate_flatten_get (by{
      have hk:=k.is_lt
      simp at hk
      exact Nat.lt_of_lt_of_le hk (Nat.sub_le _ _)
    }:k.val < m * x.length)
    have hg':=List.replicate_flatten_get (by{
      have hk:=k.is_lt
      simp[hmx] at hk
      rw[Nat.lt_sub_iff_add_lt] at hk
      exact hk
    }:k.val + m < m * x.length)
    simp at hg hg'
    simp[hg, hg']
    have hmk':=hmk (x.length - (k.val + m) % x.length - 1)
    unfold toCycleDecimal at hmk'
    simp[hx] at hmk'
    simp[Nat.sub_sub] at hmk'
    simp[Nat.add_comm _ 1] at hmk'
    simp[←Nat.sub_sub] at hmk'
    simp[Nat.sub_sub_eq_min] at hmk'
    have hmk'_lemma_0:(k.val + m) % x.length ≤ x.length - 1:=by{
      apply Nat.le_of_lt_succ
      simp
      rw[Nat.sub_add_cancel]
      · apply Nat.mod_lt; apply List.length_pos_of_ne_nil; exact hx
      · apply Nat.succ_le_of_lt; apply List.length_pos_of_ne_nil; exact hx
    }
    simp[hmk'_lemma_0] at hmk'
    have hmk'_lemma_1:List.length x - 1 - (List.length x - 1 - (↑k + m) % List.length x + m) % List.length x = k.val % x.length:=by{
      rw[Nat.sub_eq_iff_eq_add]
      · {
        rw[←Nat.sub_eq_iff_eq_add']
        · {
          have hmk'_lemma_2:(List.length x - 1 - (↑k + m) % List.length x + m) % List.length x = (List.length x - 1 - k.val % x.length) % List.length x:=by{
            rw[Nat.mod_eq_mod_iff]
            have hkm:k.val % x.length + m % x.length = (k.val + m) % x.length ∨ k.val % x.length + m % x.length = (k.val + m) % x.length + x.length:=by{
              cases lt_or_ge (k.val % x.length + m % x.length) x.length with
              | inl hkmx => {
                apply Or.inl
                rw[Nat.add_mod]
                rw[Nat.mod_eq_of_lt hkmx]
              }
              | inr hkmx => {
                have hkmx':k.val % x.length + m % x.length < 2 * x.length:=by{
                  rw[Nat.two_mul]
                  apply Nat.add_lt_add
                  · apply Nat.mod_lt; apply List.length_pos_of_ne_nil; exact hx
                  · apply Nat.mod_lt; apply List.length_pos_of_ne_nil; exact hx
                }
                have hkmx'':(k.val % x.length + m % x.length) / x.length = 1:=by{
                  apply le_antisymm
                  · {
                    apply Nat.le_of_lt_succ
                    rw[Nat.div_lt_iff_lt_mul]
                    · exact hkmx'
                    · apply List.length_pos_of_ne_nil; exact hx
                  }
                  · {
                    rw[Nat.le_div_iff_mul_le]
                    · simp; exact hkmx
                    · apply List.length_pos_of_ne_nil; exact hx
                  }
                }
                rw[←Nat.div_add_mod (k.val % x.length + m % x.length) x.length]
                simp[hkmx'', hx]
                rw[Nat.add_comm]
              }
            }
            cases hkm with
            | inl hkm => {
              rw[←hkm, ←Nat.sub_sub]
              rw[←Nat.sub_add_comm]
              · {
                use 0, m / x.length
                simp
                rw[Nat.add_sub_assoc]
                · {
                  simp
                  rw[Nat.sub_eq_iff_eq_add]
                  · rw[Nat.mul_comm, Nat.div_add_mod]
                  · apply Nat.mod_le
                }
                · apply Nat.mod_le
              }
              · {
                rw[Nat.le_sub_iff_add_le]
                · {
                  rw[Nat.add_comm, hkm]
                  apply Nat.le_pred_of_lt
                  simp
                  apply Nat.mod_lt
                  apply List.length_pos_of_ne_nil
                  exact hx
                }
                · {
                  apply Nat.le_pred_of_lt
                  simp
                  apply Nat.mod_lt
                  apply List.length_pos_of_ne_nil
                  exact hx
                }
              }
            }
            | inr hkm => {
              have h_lemma:List.length x - 1 - (↑k + m) % List.length x + m = x.length - 1 + x.length - k.val % x.length - m % x.length + m:=by{
                simp
                rw[Nat.sub_sub _ (k.val % x.length)]
                rw[hkm]
                rw[Nat.add_comm ((k.val + m) % x.length) x.length]
                rw[←Nat.sub_sub]
                rw[Nat.add_sub_cancel]
              }
              rw[h_lemma]
              use 0, m / x.length + 1
              rw[Nat.sub_add_comm]
              · {
                simp
                rw[←Nat.sub_add_comm (m:=m)]
                · {
                  rw[Nat.add_sub_assoc (Nat.mod_le _ _)]
                  have hm:m - m % x.length = m / x.length * x.length:=by{
                    rw[Nat.sub_eq_iff_eq_add (Nat.mod_le _ _)]
                    rw[Nat.mul_comm, Nat.div_add_mod]
                  }
                  rw[hm]
                  rw[Nat.succ_mul, Nat.add_comm (m / x.length * x.length) x.length]
                  repeat rw[←Nat.add_assoc]
                }
                · {
                  apply Nat.le_of_lt
                  apply Nat.lt_of_lt_of_le (Nat.mod_lt _ (by{apply List.length_pos_of_ne_nil;exact hx}))
                  simp
                }
              }
              · {
                apply Nat.le_pred_of_lt
                simp
                apply Nat.mod_lt
                apply List.length_pos_of_ne_nil
                exact hx
              }
            }
          }
          rw[hmk'_lemma_2]
          symm
          apply Nat.mod_eq_of_lt
          apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          apply Nat.pred_lt_self
          simp
          rw[List.length_pos_iff]
          exact hx
        }
        · {
          apply Nat.le_of_lt_succ
          simp
          rw[Nat.sub_add_cancel]
          · apply Nat.mod_lt; apply List.length_pos_of_ne_nil; exact hx
          · apply Nat.succ_le_of_lt; apply List.length_pos_of_ne_nil; exact hx
        }
      }
      · {
        apply Nat.le_of_lt_succ
        simp
        rw[Nat.sub_add_cancel]
        · apply Nat.mod_lt; apply List.length_pos_of_ne_nil; exact hx
        · apply Nat.succ_le_of_lt; apply List.length_pos_of_ne_nil; exact hx
      }
    }
    simp[hmk'_lemma_1] at hmk'
    rw[hmk']
  }

}
theorem minimal_offset_of_minimalPeriod{x:StrNat n h}:∀m, m > 0 → (∀k, x.toCycleDecimal k = x.toCycleDecimal (k + m)) → x.minimalPeriod.length ≤ m:=by{
  cases decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => {
    intro m hm hmk
    have hx':(List.replicate m x).flatten ≠ []:=by{match m with | _ + 1 => simp; exact hx}
    have hmk':=replicate_flatten_isCycleOf_take_of_offset hmk
    have hmkm:minimalPeriod (h:=h) (List.replicate m x).flatten = x.minimalPeriod:=by{
      have hmkm:=replicate_flatten_isCycleOf (k:=m) (x:=x)
      have hmkm':=isCycleOf_not_nil_minimalPeriod hx' hmkm
      exact hmkm'.symm
    }
    rw[minimalPeriod_eq_iff] at hmkm
    have hmkm':=hmkm.right _ hmk'
    simp at hmkm'
    exact hmkm'.left
  }
}
theorem toCycleDecimal_offset{x:StrNat n h}:∀k, x.toCycleDecimal k = x.toCycleDecimal (k + x.length):=by{
  unfold toCycleDecimal
  simp
}
theorem minimalPeriod_length_eq_of_not_nil_cycleDecimalEq{x y:StrNat n h}(hx:x ≠ [])(hy:y ≠ [])(hxy:x.cycleDecimalEq y):x.minimalPeriod.length = y.minimalPeriod.length:=by{
  have hxx:=cycleDecimalEq_minimalPeriod (x:=x)
  have hyy:=cycleDecimalEq_minimalPeriod (x:=y)
  have hxy':=cycleDecimal_trans hxx (cycleDecimal_trans hxy (cycleDecimal_symm hyy))
  unfold cycleDecimalEq at hxy' hxy hxx hyy
  apply le_antisymm
  · {
    apply minimal_offset_of_minimalPeriod
    · {
      apply List.length_pos_of_ne_nil
      simp
      rw[minimalPeriod_eq_nil_iff]
      exact hy
    }
    · {
      simp[hxy, ←hyy]
      exact toCycleDecimal_offset
    }
  }
  · {
    apply minimal_offset_of_minimalPeriod
    · {
      apply List.length_pos_of_ne_nil
      simp
      rw[minimalPeriod_eq_nil_iff]
      exact hx
    }
    · {
      simp[←hxy, ←hxx]
      exact toCycleDecimal_offset
    }
  }
}
theorem not_nil_cycleDecimalEq_iff_cycleEq{x y:StrNat n h}(hx:x ≠ [])(hy:y ≠ []):x.cycleDecimalEq y = x.cycleEq y:=by{
  simp
  apply Iff.intro
  · {
    intro hxy
    unfold cycleEq
    have hxy':=cycleDecimal_trans cycleDecimalEq_minimalPeriod (cycleDecimal_trans hxy (cycleDecimal_symm cycleDecimalEq_minimalPeriod))
    have hxy'_lemma:=minimalPeriod_length_eq_of_not_nil_cycleDecimalEq hx hy hxy
    apply List.forall_get_eq
    · {
      unfold cycleDecimalEq at hxy'
      intro k
      have hxy'':=congrFun hxy' (x.minimalPeriod.length - k.val - 1)
      simp[toCycleDecimal, hx, hy, ←hxy'_lemma] at hxy''
      have h_lemma:List.length x.minimalPeriod - (List.length x.minimalPeriod - ↑k - 1) % List.length x.minimalPeriod - 1 = k.val:=by{
        rw[Nat.sub_sub, Nat.sub_sub, Nat.add_comm _ 1, Nat.add_comm _ 1, ←Nat.sub_sub, ←Nat.sub_sub]
        rw[Nat.sub_eq_iff_eq_add]
        · {
          rw[←Nat.sub_eq_iff_eq_add']
          · {
            symm
            apply Nat.mod_eq_of_lt
            apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            apply Nat.pred_lt_self
            simp
            apply List.length_pos_of_ne_nil
            simp
            rw[minimalPeriod_eq_nil_iff]
            exact hx
          }
          · apply Nat.le_pred_of_lt; simp
        }
        · {
          apply Nat.le_pred_of_lt
          simp
          apply Nat.mod_lt
          apply List.length_pos_of_ne_nil
          simp
          rw[minimalPeriod_eq_nil_iff]
          exact hx
        }
      }
      simp[h_lemma] at hxy''
      simp
      exact hxy''
    }
    · exact hxy'_lemma
  }
  · {
    intro h
    apply cycleDecimal_trans (cycleDecimal_symm cycleDecimalEq_minimalPeriod)
    apply cycleDecimal_symm
    apply cycleDecimal_trans (cycleDecimal_symm cycleDecimalEq_minimalPeriod)
    unfold cycleEq at h
    simp[h]
    rfl
  }
}
theorem cycleDecimalEq_symm_iff{x y:StrNat n h}:(x.cycleDecimalEq y) = (y.cycleDecimalEq x):=
  propext ⟨cycleDecimal_symm, cycleDecimal_symm⟩
theorem cycleDecimalEq_nil_iff{x:StrNat n h}:(x.cycleDecimalEq []) = (x.toNat = 0):=by{
  rw[toNat_eq_zero_iff_forall_get]
  unfold cycleDecimalEq
  rw[funext_iff]
  simp[toCycleDecimal]
  cases decEq x [] with
  | isTrue hx => simp[hx]; intro k; simp[hx] at k; exact k.elim0
  | isFalse hx => {
    simp[hx]
    apply Iff.intro
    · {
      intro ho ⟨k, hk⟩
      have ho':=ho (x.length - 1 - k)
      simp[Nat.sub_sub] at ho'
      simp[Nat.add_comm _ 1] at ho'
      simp[←Nat.sub_sub] at ho'
      simp[Nat.sub_sub_eq_min] at ho'
      have hk':k ≤ x.length - 1:=Nat.le_pred_of_lt hk
      simp[hk'] at ho'
      exact ho'
    }
    · {
      intro h k
      have h':=h ⟨x.length - k % x.length - 1, by{rw[Nat.sub_sub, Nat.add_comm, ←Nat.sub_sub]; apply Nat.lt_of_le_of_lt (Nat.sub_le _ _); apply Nat.pred_lt_self; simp; apply List.length_pos_of_ne_nil; exact hx}⟩
      exact h'
    }
  }
}
@[inline] instance cycleDecimalEq.decidable:DecidableRel (cycleDecimalEq (h:=h)):=by{
  intro x y
  cases decEq y [] with
  | isTrue hy => simp[hy]; rw[cycleDecimalEq_nil_iff]; exact instDecidableEqNat _ _
  | isFalse hy => cases decEq x [] with
    | isTrue hx => simp[hx]; rw[cycleDecimalEq_symm_iff]; rw[cycleDecimalEq_nil_iff]; apply instDecidableEqNat
    | isFalse hx => rw[not_nil_cycleDecimalEq_iff_cycleEq hx hy]; infer_instance
}
theorem toCycleDecimalSucc_eq_rotate{x:StrNat n h}{k:ℕ}:x.toCycleDecimal k.succ = toCycleDecimal (h:=h) (List.rotate x (x.length - 1)) k:=by{
  cases decEq x [] with
  | isTrue hx => simp[hx, toCycleDecimal]
  | isFalse hx => {
    have hx':List.rotate x (List.length x - 1) ≠ []:=by{
      simp[List.rotate_eq_nil_iff]
      exact hx
    }
    unfold toCycleDecimal
    simp[hx, hx']
    have hxl:=List.eq_nil_or_concat x
    simp[hx] at hxl
    have ⟨x', a, hxl'⟩:=hxl
    cases Nat.eq_zero_or_eq_succ_pred ((k + 1) % x.length) with
    | inl hk => {
      have hk':k % x.length = x.length.pred:=by{
        simp[hxl']
        simp[hxl'] at hk
        rw[Nat.succ_mod_succ_eq_zero_iff] at hk
        exact hk
      }
      simp[hk', hk]
      simp[hxl']
    }
    | inr hk => {
      let r:=((k + 1) % x.length).pred
      have hk:(k + 1) % List.length x = r.succ:=hk
      have hk':k % x.length = r:=Nat.mod_eq_of_succ_mod_eq_succ hk
      simp[hk']
      simp[hk]
      simp[hxl']
      simp[Nat.sub_sub]
      have hg_lemma:x'.length - (r + 1) < x'.length:=by{
        have hg_lemma:x'.length > 0:=by{
          simp[hxl'] at hk
          apply Nat.ne_zero_iff_zero_lt.mp
          intro h
          simp[h] at hk
          simp[Nat.mod_one] at hk
        }
        apply Nat.sub_lt_of_pos_le
        · simp
        · {
          have hg_lemma':=Nat.mod_lt (k + 1) (y:=x.length) (by{simp[hxl']})
          rw[hk] at hg_lemma'
          simp[hxl'] at hg_lemma'
          exact Nat.succ_le_of_lt hg_lemma'
        }
      }
      have hgl:(x' ++ [a]).get ⟨x'.length - (r + 1), Nat.lt_trans hg_lemma (by{simp})⟩ = x'.get ⟨x'.length - (r + 1), hg_lemma⟩:=by{
        simp[List.getElem_append]
        simp[hg_lemma]
      }
      have hgr:(a :: x').get ⟨x'.length - r, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by{simp})⟩ = x'.get ⟨x'.length - (r + 1), hg_lemma⟩:=by{
        simp[List.getElem_cons]
        simp[Nat.sub_sub]
        have hg_lemma':x'.length - r ≠ 0:=by{
          intro hg_lemma'
          simp[Nat.sub_eq_zero_iff_le] at hg_lemma'
          have hg_lemma'':=Nat.not_le_of_gt (Nat.mod_lt (k + 1) (y:=x.length) (by{simp[List.length_pos_iff]; exact hx}))
          simp[hk] at hg_lemma''
          simp[hxl'] at hg_lemma''
          exact Nat.not_le_of_gt hg_lemma'' hg_lemma'
        }
        simp[hg_lemma']
      }
      simp at hgl hgr
      rw[hgl, hgr]
    }
  }
}

theorem ratEq_of_cycleEq{x y:StrNat n h}(hxy:x.cycleEq y):x.toNat * (n ^ y.length - 1) = y.toNat * (n ^ x.length - 1):=by{
  unfold cycleEq at hxy
  have hx:=isCycleOf_iff_replicate_div_flatten ▸ isCycleOf_minimalPeriod (x:=x)
  have hy:=isCycleOf_iff_replicate_div_flatten ▸ isCycleOf_minimalPeriod (x:=y)
  have hx':=rateq_of_minimalPeriod x
  have hy':=rateq_of_minimalPeriod y
  induction htx:x.length / x.minimalPeriod.length generalizing x with
  | zero => simp[htx] at hx; simp[hx] at hxy; rw[Eq.comm] at hxy; simp[minimalPeriod_eq_nil_iff] at hxy; simp[hx, hxy]
  | succ tx ih => {
    rw[htx] at hx
    match htx':tx with
    | 0 => simp at hx; simp[hx, ←hxy] at hy'; exact hy'.symm
    | tx' + 1 => {
      have ih'_lemma:minimalPeriod (h:=h) (List.replicate (tx' + 1) x.minimalPeriod).flatten = x.minimalPeriod:=by{rw[replicate_succ_minimalPeriod_minimalPeriod]}
      have hx'':x ≠ []:=by{intro hx; simp[hx] at htx}
      have hx':x.minimalPeriod ≠ []:=by{simp; exact hx''}
      have hxl:x.length > 0:=List.length_pos_of_ne_nil hx''
      have hx'l:x.minimalPeriod.length > 0:=List.length_pos_of_ne_nil hx'
      have hy'':y.minimalPeriod ≠ []:=hxy ▸ hx'
      have hy'l:y.minimalPeriod.length > 0:=List.length_pos_of_ne_nil hy''
      have hy:y ≠ []:=by{simp at hy''; exact hy''}
      have hyl:y.length > 0:=List.length_pos_of_ne_nil hy
      have ih':=ih (x:=(List.replicate (tx' + 1) x.minimalPeriod).flatten) (by{rw[ih'_lemma]; exact hxy}) (by{
        repeat rw[ih'_lemma]
        simp[Nat.mul_div_cancel _ hx'l]
      }) (by{
        apply rateq_of_minimalPeriod
      }) (by{
        repeat rw[ih'_lemma]
        simp[Nat.mul_div_cancel _ hx'l]
      })
      rw[←hx]
      simp
      rw[List.replicate_succ, List.flatten_cons]
      have hat:=append_toNat x.minimalPeriod (List.replicate (tx' + 1) x.minimalPeriod).flatten
      simp at hat
      simp[hat]
      simp at ih'
      rw[Nat.add_mul, Nat.mul_right_comm, ih']
      rw[Nat.mul_assoc, Nat.sub_mul, ←Nat.pow_add, ←Nat.succ_mul]
      simp
      rw[Nat.mul_sub, Nat.mul_sub,Nat.mul_sub]
      simp
      rw[Nat.add_comm]
      symm
      rw[Nat.sub_eq_iff_eq_add]
      · {
        rw[Nat.add_assoc _ _ y.toNat]
        simp[←hxy, Nat.mul_sub] at hy'
        rw[Nat.sub_eq_iff_eq_add] at hy'
        · {
          rw[←hy']
          rw[Nat.sub_add_cancel]
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_right
          · exact n_pos h
          · rw[Nat.succ_mul]; simp
        }
        · apply Nat.le_mul_of_pos_right; apply Nat.pow_pos; exact n_pos h
      }
      · apply Nat.le_mul_of_pos_right; apply Nat.pow_pos; exact n_pos h
    }
  }
}

@[simp] theorem unit_minimalPeriod{x:Digit n}:minimalPeriod (h:=h) [x] = [x]:=by{
  unfold minimalPeriod
  have h:Fin.find (isShorterCycleOf [x]) = none:=by{
    simp[Fin.find_eq_none_iff]
    intro k
    match k with | ⟨0, hk⟩ => {
      simp[isShorterCycleOf]
      rw[isCycleOf]
      simp
      exact h
    }
  }
  simp[h]
}

theorem toNat_eq_zero_iff_eq_nil_or_minimalPeriod_eq_zero{x:StrNat n h}:(x.toNat = 0) = (x = [] ∨ x.minimalPeriod = [⟨0, n_pos h⟩]):=by{
  cases decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => {
    match x with
    | a::x' => {
      induction x' generalizing a with
      | nil => {
        simp
        rw[List.cons_eq_cons]
        simp
        apply Iff.intro
        · intro h; rw[←Fin.val_eq_val]; simp; exact h
        · intro h; rw[←Fin.val_eq_val] at h; simp at h; exact h
      }
      | cons a' x'' ih => {
        simp
        simp at ih
        apply Iff.intro
        · {
          intro ⟨hl, hr⟩
          rw[minimalPeriod_eq_iff]
          apply And.intro
          · {
            unfold isCycleOf
            simp
            rw[←Fin.val_eq_val]
            simp
            apply And.intro hr
            rw[Nat.mul_eq_zero] at hl
            simp[Nat.ne_zero_of_lt (n_pos h)] at hl
            have hl':=(ih a').mp hl
            rw[minimalPeriod_eq_iff] at hl'
            exact hl'.left
          }
          · {
            simp[Nat.succ_le_iff, List.length_pos_iff]
            intro z hz hzn
            simp[hzn] at hz
          }
        }
        · {
          intro hm
          simp[minimalPeriod_eq_iff] at hm
          have ⟨hml, hmr⟩:=hm
          unfold isCycleOf at hml
          simp at hml
          simp[hml.left]
          have hm':minimalPeriod (h:=h) (a'::x'') = [⟨0, n_pos h⟩]:=by{
            rw[minimalPeriod_eq_iff]
            apply And.intro hml.right
            simp
            simp[Nat.succ_le_iff, List.length_pos_iff]
            intro z hz hzn
            simp[hzn] at hz
          }
          have hm'':=(ih a').mpr hm'
          simp[hm'']
        }
      }
    }
  }
}

theorem toNat_eq_pow_pred_iff_eq_nil_or_minimalPeriod_eq_last{x:StrNat n h}:(x.toNat = n ^ x.length - 1) = (x = [] ∨ x.minimalPeriod = [⟨n - 1, by{apply Nat.pred_lt_self; simp; exact n_pos h}⟩]):=by{
  cases decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => {
    match x with
    | a::x' => {
      induction x' generalizing a with
      | nil => {
        simp
        rw[List.cons_eq_cons]
        simp
        apply Iff.intro
        · intro h; rw[←Fin.val_eq_val]; simp; exact h
        · intro h; rw[←Fin.val_eq_val] at h; simp at h; exact h
      }
      | cons a' x'' ih => {
        simp
        simp at ih
        apply Iff.intro
        · {
          intro hlr
          rw[minimalPeriod_eq_iff]
          have h_lemma:(n ^ (x''.length + 1 + 1) - 1) % n = (n - 1) % n:=by{
            simp[Nat.mod_eq_iff]
            apply Or.inr
            apply And.intro
            · apply Nat.pred_lt_self; simp; exact n_pos h
            · {
              use n ^ (x''.length + 1) - 1
              rw[←Nat.add_sub_assoc (Nat.succ_le_of_lt (n_pos h))]
              rw[←Nat.mul_succ]
              simp
              rw[Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pow_pos (n_pos h)))]
              rw[Nat.mul_comm, ←Nat.pow_succ]
            }
          }
          apply And.intro
          · {
            have h1:a.val = n - 1:=by{
              have hlr:=congrArg (· % n) hlr
              simp at hlr
              rw[Nat.mod_eq_of_lt a.is_lt] at hlr
              simp[h_lemma] at hlr
              exact hlr
            }
            unfold isCycleOf
            simp
            rw[←Fin.val_eq_val]
            simp
            apply And.intro h1
            have h2:n * (toNat (h:=h) x'') + a'.val = n ^ (x''.length + 1) - 1:=by{
              rw[h1] at hlr
              have h2:=Nat.div_add_mod (n ^ (x''.length + 1 + 1) - 1) n
              simp[h_lemma] at h2
              nth_rewrite 1 [←hlr] at h2
              rw[Nat.mul_add_div (n_pos h)] at h2
              have h3:(n - 1) / n = 0:=by{rw[Nat.div_eq_zero_iff]; apply Or.inr; apply Nat.pred_lt_self; simp; exact n_pos h}
              simp[h3] at h2
              have h4:n ^ (x''.length + 1 + 1) - 1 = n * (n ^ (x''.length + 1) - 1) + (n - 1):=by{
                rw[←Nat.add_sub_assoc (Nat.succ_le_of_lt (n_pos h))]
                rw[←Nat.mul_succ]
                simp
                rw[Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pow_pos (n_pos h)))]
                rw[Nat.mul_comm, ←Nat.pow_succ]
              }
              have h2:=h2.trans h4
              simp at h2
              apply (Nat.mul_left_cancel · h2)
              exact n_pos h
            }
            have ih':=(ih _).mp h2
            rw[minimalPeriod_eq_iff] at ih'
            exact ih'.left
          }
          · {
            simp[Nat.succ_le_iff, List.length_pos_iff]
            intro z hz hzn
            simp[hzn] at hz
          }
        }
        · {
          intro hm
          simp[minimalPeriod_eq_iff] at hm
          have ⟨hml, hmr⟩:=hm
          unfold isCycleOf at hml
          simp at hml
          simp[hml.left]
          have hm':minimalPeriod (h:=h) (a'::x'') = [⟨n - 1, by{apply Nat.pred_lt_self; simp; exact n_pos h}⟩]:=by{
            rw[minimalPeriod_eq_iff]
            apply And.intro hml.right
            simp
            simp[Nat.succ_le_iff, List.length_pos_iff]
            intro z hz hzn
            simp[hzn] at hz
          }
          have hm'':=(ih a').mpr hm'
          simp[hm'']
          rw[←Nat.add_sub_assoc (Nat.succ_le_of_lt (n_pos h))]
          rw[←Nat.mul_succ]
          simp
          rw[Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pow_pos (n_pos h)))]
          rw[Nat.mul_comm, ←Nat.pow_succ]
        }
      }
    }
  }
}

theorem replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred{x:StrNat n h}{k:ℕ}:toNat (h:=h) (List.replicate k x).flatten = x.toNat * ((n ^ (List.replicate k x).flatten.length - 1)/(n ^ x.length - 1)) := by{
  induction k with
  | zero => simp; rw[List.flatten_nil]; simp
  | succ k' ih => {
    cases decEq x [] with
    | isTrue hx => {
      simp[hx]
      rw[List.flatten_replicate_nil]
      simp
    }
    | isFalse hx => {
      simp at ih
      have h':=append_toNat x (List.replicate k' x).flatten
      simp at h'
      rw[List.replicate_succ, List.flatten_cons, h']
      simp
      rw[Nat.pow_add, ih]
      rw[Nat.add_comm, Nat.mul_assoc, ←Nat.mul_succ]
      simp
      apply congrArg
      apply Nat.mul_right_cancel (m:=n ^ x.length - 1) (by{rw[Nat.lt_sub_iff_add_lt]; simp[Nat.pow_gt_one_iff]; exact ⟨n_gt1 h, List.length_pos_of_ne_nil hx⟩})
      rw[Nat.succ_mul]
      rw[Nat.mul_right_comm]
      rw[Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[←Nat.pow_add, Nat.add_comm x.length, ←Nat.succ_mul]
      rw[Nat.div_mul_cancel Nat.pow_pred_dvd_pow_mul_pred]
      rw[Nat.sub_mul]
      simp
      rw[←Nat.add_sub_assoc (Nat.pow_pos (n_pos h))]
      simp
      rw[Nat.sub_add_cancel]
      · rw[Nat.succ_mul, Nat.pow_add]
      · apply Nat.le_mul_of_pos_left; exact Nat.pow_pos (n_pos h)
    }
  }
}

theorem minimalPeriod_ratEq_of_ratEq{x y:StrNat n h}(hxy:x.toNat * (n ^ y.length - 1) = y.toNat * (n ^ x.length - 1)):x.minimalPeriod.toNat * (n ^ y.minimalPeriod.length - 1) = y.minimalPeriod.toNat * (n ^ x.minimalPeriod.length - 1):=by{
  cases decEq x [] with
  | isTrue hx => simp[hx]
  | isFalse hx => cases decEq y [] with
    | isTrue hy => simp[hy]
    | isFalse hy => {
      have hxm:x.minimalPeriod ≠ []:=by{simp; exact hx}
      have hym:y.minimalPeriod ≠ []:=by{simp; exact hy}
      have hx':=isCycleOf_iff_replicate_div_flatten ▸ isCycleOf_minimalPeriod (x:=x)
      have hy':=isCycleOf_iff_replicate_div_flatten ▸ isCycleOf_minimalPeriod (x:=y)
      rw[←hx', ←hy'] at hxy
      repeat rw[replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred] at hxy
      simp at hxy
      repeat rw[Nat.mul_assoc] at hxy
      have hx'':=Nat.div_mul_right_comm (Nat.pow_pred_dvd_pow_mul_pred (x:=x.minimalPeriod.length) (k:=x.length / x.minimalPeriod.length) (n:=n))
      have hy'':=Nat.div_mul_right_comm (Nat.pow_pred_dvd_pow_mul_pred (x:=y.minimalPeriod.length) (k:=y.length / y.minimalPeriod.length) (n:=n))
      simp[hx'', hy''] at hxy
      rw[Nat.mul_comm (n ^ (List.length y / List.length y.minimalPeriod * List.length y.minimalPeriod) - 1)] at hxy
      rw[←Nat.mul_div_assoc, ←Nat.mul_div_assoc] at hxy
      · {
        rw[Nat.div_eq_iff_eq_mul_right] at hxy
        · {
          rw[←Nat.mul_div_assoc] at hxy
          · {
            rw[Nat.eq_div_iff_mul_eq_left] at hxy
            · {
              repeat rw[←Nat.mul_assoc] at hxy
              repeat rw[Nat.mul_right_comm _ _ (n ^ y.minimalPeriod.length - 1)] at hxy
              have hxy':=Nat.mul_right_cancel (by{rw[Nat.lt_sub_iff_add_lt]; simp[Nat.pow_gt_one_iff]; apply And.intro (n_gt1 h); apply Nat.mul_pos; apply Nat.div_pos; exact (eq_nil_or_length_le_of_isCycleOf (isCycleOf_minimalPeriod (x:=y))).resolve_left hy; exact List.length_pos_of_ne_nil hym; exact List.length_pos_of_ne_nil hym}) hxy
              have hxy'':=Nat.mul_right_cancel (by{rw[Nat.lt_sub_iff_add_lt]; simp[Nat.pow_gt_one_iff]; apply And.intro (n_gt1 h); apply Nat.mul_pos; apply Nat.div_pos; exact (eq_nil_or_length_le_of_isCycleOf (isCycleOf_minimalPeriod (x:=x))).resolve_left hx; exact List.length_pos_of_ne_nil hxm; exact List.length_pos_of_ne_nil hxm}) hxy'
              rw[←hxy'', Nat.mul_comm]
            }
            · apply Nat.ne_zero_iff_zero_lt.mpr; rw[Nat.lt_sub_iff_add_lt]; simp; simp[Nat.pow_gt_one_iff]; exact ⟨n_gt1 h, List.length_pos_of_ne_nil hym⟩
            · apply Nat.dvd_mul_left_of_dvd; apply Nat.dvd_mul_left_of_dvd; apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred
          }
          · apply Nat.dvd_mul_left_of_dvd; apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred
        }
        · rw[Nat.lt_sub_iff_add_lt]; simp; simp[Nat.pow_gt_one_iff]; exact ⟨n_gt1 h, List.length_pos_of_ne_nil hxm⟩
        · apply Nat.dvd_mul_left_of_dvd; apply Nat.dvd_mul_right_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred
      }
      · apply Nat.dvd_mul_left_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred
      · apply Nat.dvd_mul_right_of_dvd; apply Nat.pow_pred_dvd_pow_mul_pred
    }
}

theorem cycleEq_of_not_nil_ratEq{x y:StrNat n h}(hx:x ≠ [])(hy:y ≠ [])(hxy:x.toNat * (n ^ y.length - 1) = y.toNat * (n ^ x.length - 1)):x.cycleEq y:=by{
  have hg:(n ^ x.length - 1).gcd (n ^ y.length - 1) = n ^ (x.length.gcd y.length) - 1:=Nat.pow_pred_gcd
  have hxy':=congrArg (· / (n ^ x.length - 1).gcd (n ^ y.length - 1)) hxy
  simp at hxy'
  have hg_lemma:((n ^ x.length - 1) / (n ^ x.length - 1).gcd (n ^ y.length - 1)).gcd ((n ^ y.length - 1) / (n ^ x.length - 1).gcd (n ^ y.length - 1)) = 1:=by{
    rw[Nat.gcd_div_gcd_div_gcd_of_pos_left]
    rw[Nat.lt_sub_iff_add_lt]
    simp[Nat.pow_gt_one_iff]
    exact ⟨n_gt1 h, List.length_pos_of_ne_nil hx⟩
  }
  repeat rw[Nat.mul_div_assoc] at hxy'
  · {
    have hg':=Nat.dvd_refl (x.toNat * ((n ^ List.length y - 1) / (n ^ List.length x - 1).gcd (n ^ List.length y - 1)))
    have hgl:((n ^ List.length x - 1) / (n ^ List.length x - 1).gcd (n ^ List.length y - 1)) ∣ x.toNat:=by{
      nth_rw 1 [hxy'] at hg'
      have hgl:=Nat.dvd_trans (Nat.dvd_mul_left _ _) hg'
      rw[←Nat.dvd_mul_gcd_iff_dvd_mul] at hgl
      simp[hg_lemma] at hgl
      exact hgl
    }
    have hgr:((n ^ List.length y - 1) / (n ^ List.length x - 1).gcd (n ^ List.length y - 1)) ∣ y.toNat:=by{
      nth_rw 2 [hxy'] at hg'
      have hgl:=Nat.dvd_trans (Nat.dvd_mul_left _ _) hg'
      rw[←Nat.dvd_mul_gcd_iff_dvd_mul] at hgl
      simp[Nat.gcd_comm, hg_lemma] at hgl
      exact hgl
    }
    have hg'':x.toNat / (((n ^ List.length x - 1) / (n ^ List.length x - 1).gcd (n ^ List.length y - 1))) = y.toNat / (((n ^ List.length y - 1) / (n ^ List.length x - 1).gcd (n ^ List.length y - 1))):=by{
      rw[Nat.div_eq_iff_eq_mul_left]
      · {
        rw[Nat.div_mul_right_comm hgr]
        rw[Nat.eq_div_iff_mul_eq_left]
        · exact hxy'.symm
        · apply Nat.ne_zero_iff_zero_lt.mpr; apply Nat.div_pos; apply Nat.gcd_le_right; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; exact ⟨n_gt1 h, List.length_pos_of_ne_nil hy⟩; apply Nat.gcd_pos_of_pos_right; apply Nat.lt_pred_of_succ_lt; simp[Nat.pow_gt_one_iff]; exact ⟨n_gt1 h, List.length_pos_of_ne_nil hy⟩
        · apply Nat.dvd_mul_right_of_dvd; exact hgr
      }
      · apply Nat.div_pos; apply Nat.gcd_le_left; apply Nat.lt_pred_iff_succ_lt.mpr; simp[Nat.pow_gt_one_iff]; exact ⟨n_gt1 h, List.length_pos_of_ne_nil hx⟩; apply Nat.gcd_pos_of_pos_left; apply Nat.lt_pred_iff_succ_lt.mpr; simp[Nat.pow_gt_one_iff]; exact ⟨n_gt1 h, List.length_pos_of_ne_nil hx⟩
      · exact hgl
    }
    let d:=x.toNat / ((n ^ List.length x - 1) / (n ^ List.length x - 1).gcd (n ^ List.length y - 1))
    have hdx:d = x.toNat / ((n ^ List.length x - 1) / (n ^ List.length x - 1).gcd (n ^ List.length y - 1)):=rfl
    have hdy:d = y.toNat / ((n ^ List.length y - 1) / (n ^ List.length x - 1).gcd (n ^ List.length y - 1)):=hg'' ▸ hdx
    let t:=(ofNat' (h:=h) d).concatZeroTo (x.length.gcd y.length)
    have htl_lemma':d ≤ (n ^ x.length - 1).gcd (n ^ y.length - 1):=by{
      unfold d
      apply Nat.div_le_of_le_mul
      rw[Nat.div_mul_cancel]
      · apply Nat.le_pred_of_lt; simp; apply toNat_lt_pow
      · apply Nat.gcd_dvd_left
    }
    have htl_lemma:Nat.log d n ≤ (x.length.gcd y.length):=by{
      rw[Nat.pow_pred_gcd] at htl_lemma'
      have htl_lemma'':=Nat.log_mono (n:=n) htl_lemma'
      rw[Nat.log_pow_pred] at htl_lemma''
      · exact htl_lemma''
      · exact n_gt1 h
    }
    have htl:t.length = (x.length.gcd y.length):=by{
      unfold t
      rw[concatZeroTo_length]
      simp[htl_lemma]
    }
    have hgl':=Nat.div_dvd_of_dvd hgl
    have hgr':=Nat.div_dvd_of_dvd hgr
    rw[←hdx] at hgl'
    rw[←hdy] at hgr'
    have hx':x = (List.replicate (x.length / (x.length.gcd y.length)) t).flatten:=by{
      apply eq_of_toNat_length_eq
      · {
        simp[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
        unfold t
        simp[htl_lemma]
        rw[Nat.div_mul_cancel]
        · {
          unfold d
          rw[Nat.pow_pred_gcd]
          rw[Nat.div_mul_cancel]
          rw[←Nat.pow_pred_gcd]
          exact hgl
        }
        · apply Nat.gcd_dvd_left
      }
      · {
        simp
        unfold t
        simp[htl_lemma]
        rw[Nat.div_mul_cancel]
        apply Nat.gcd_dvd_left
      }
    }
    have hy':y = (List.replicate (y.length / (x.length.gcd y.length)) t).flatten:=by{
      apply eq_of_toNat_length_eq
      · {
        simp[StrNat.replicate_flatten_toNat_eq_toNat_mul_pow_pred_div_pow_pred]
        unfold t
        simp[htl_lemma]
        rw[Nat.div_mul_cancel]
        · {
          rw[hdy]
          rw[Nat.pow_pred_gcd]
          rw[Nat.div_mul_cancel]
          rw[←Nat.pow_pred_gcd]
          exact hgr
        }
        · apply Nat.gcd_dvd_right
      }
      · {
        simp
        unfold t
        simp[htl_lemma]
        rw[Nat.div_mul_cancel]
        apply Nat.gcd_dvd_right
      }
    }
    have hx''_lemma:x.length / x.length.gcd y.length > 0:=by{
      apply Nat.div_pos
      · apply Nat.gcd_le_left; exact List.length_pos_of_ne_nil hx
      · apply Nat.gcd_pos_of_pos_left; exact List.length_pos_of_ne_nil hx
    }
    have hy''_lemma:y.length / x.length.gcd y.length > 0:=by{
      apply Nat.div_pos
      · apply Nat.gcd_le_right; exact List.length_pos_of_ne_nil hy
      · apply Nat.gcd_pos_of_pos_left; exact List.length_pos_of_ne_nil hx
    }
    have hx'':x.isCycleOf t:=by{rw[hx'];apply replicate_flatten_isCycleOf}
    have hy'':y.isCycleOf t:=by{rw[hy'];apply replicate_flatten_isCycleOf}
    have hx''':x.minimalPeriod = t.minimalPeriod:=by{
      rw[hx']
      match hk:x.length / x.length.gcd y.length with
      | 0 => simp[hk] at hx''_lemma
      | _ + 1 => apply replicate_succ_minimalPeriod
    }
    have hy''':y.minimalPeriod = t.minimalPeriod:=by{
      rw[hy']
      match hk:y.length / x.length.gcd y.length with
      | 0 => simp[hk] at hy''_lemma
      | _ + 1 => apply replicate_succ_minimalPeriod
    }
    unfold cycleEq
    rw[hx''', hy''']
  }
  · apply Nat.gcd_dvd_left
  · apply Nat.gcd_dvd_right
}

end StrNat
