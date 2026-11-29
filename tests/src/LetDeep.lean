set_option autoImplicit false

universe u

inductive T : Type where
  | a : T
  | b : T

inductive Eq' {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq' a a

theorem idp {p : Prop} (h : p) : p := h

theorem prime (p q r s : T) : Eq' T.a T.a :=
  let x := T.a
  @idp (Eq' x T.a) (Eq'.refl T.a)

theorem witness (p q r s : T) : Eq' T.a T.a :=
  let x := T.a
  @idp (Eq' x T.a) (Eq'.refl T.a)
