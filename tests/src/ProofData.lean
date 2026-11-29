set_option autoImplicit false

universe u

inductive T : Type where
  | a : T
  | b : T

inductive Eq' {α : Sort u} : α → α → Prop where
  | refl (a : α) : Eq' a a

theorem idp {p : Prop} (h : p) : p := h

theorem prime (h1 h2 : Eq' T.a T.a) : Eq' h1 h2 :=
  @idp (Eq' h1 h2) (Eq'.refl h1)

theorem witness (h1 h2 : Eq' T.a T.a) : Eq' h1 h2 :=
  @idp (Eq' h1 h2) (Eq'.refl h1)
