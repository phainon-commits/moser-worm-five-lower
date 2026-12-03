import ChainArithmetic

open Set

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- A chain from its start to its final vertex, with all vertex abscissas weakly ordered. -/
inductive Ascending (K : Set Plane) (d : Plane) : Plane → Plane → List Plane → Prop
  | stop (a : Plane) (ha : a ∈ K) : Ascending K d a a []
  | next {a b z : Plane} {xs : List Plane} (ha : a ∈ K)
      (hab : abscissa d a ≤ abscissa d b) (rest : Ascending K d b z xs) :
      Ascending K d a z (b :: xs)

theorem Ascending.start_mem {K : Set Plane} {d a z : Plane} {xs : List Plane}
    (h : Ascending K d a z xs) : a ∈ K := by
  cases h with
  | stop _ ha | next ha _ _ => exact ha

theorem Ascending.start_le_end {K : Set Plane} {d a z : Plane} {xs : List Plane}
    (h : Ascending K d a z xs) : abscissa d a ≤ abscissa d z := by
  induction h with
  | stop => exact le_rfl
  | next _ ht _ ih => exact ht.trans ih

/-- Two chains sampled at the same weakly increasing sequence of abscissas. -/
inductive Joint (K : Set Plane) (d : Plane) :
    Plane × Plane → Plane × Plane → List (Plane × Plane) → Prop
  | stop (a : Plane × Plane) (ha : a.1 ∈ K) (hb : a.2 ∈ K)
      (hx : abscissa d a.1 = abscissa d a.2) : Joint K d a a []
  | next {a b z : Plane × Plane} {xs : List (Plane × Plane)}
      (ha : a.1 ∈ K) (hb : a.2 ∈ K) (hx : abscissa d a.1 = abscissa d a.2)
      (hab : abscissa d a.1 ≤ abscissa d b.1) (rest : Joint K d b z xs) :
      Joint K d a z (b :: xs)

/-- Signed consecutive cross sum, without closing the open chain. -/
def turnSum (p : Plane) : List Plane → ℝ
  | [] => 0
  | q :: qs => cross p q + turnSum q qs

/-- A weakly ordered pair admits a common refinement preserving both signed cross sums. -/
theorem synchronize {K : Set Plane} (hK : Convex ℝ K) {d a b z w : Plane}
    {l r : List Plane} (hl : Ascending K d a z l) (hr : Ascending K d b w r)
    (hstart : abscissa d a = abscissa d b) (hend : abscissa d z = abscissa d w) :
    ∃ xs, Joint K d (a,b) (z,w) xs ∧
      turnSum a (xs.map Prod.fst) = turnSum a l ∧
      turnSum b (xs.map Prod.snd) = turnSum b r := by
  have main (n : ℕ) :
      ∀ {a b z w : Plane} {l r : List Plane}, l.length + r.length = n →
        Ascending K d a z l → Ascending K d b w r →
        abscissa d a = abscissa d b → abscissa d z = abscissa d w →
        ∃ xs, Joint K d (a,b) (z,w) xs ∧
          turnSum a (xs.map Prod.fst) = turnSum a l ∧
          turnSum b (xs.map Prod.snd) = turnSum b r := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b z w l r hlen hl hr hx hz
      cases hl with
      | stop a ha =>
        cases hr with
        | stop b hb =>
          exact ⟨[], Joint.stop (a,b) ha hb hx, rfl, rfl⟩
        | @next b c w rs hb hbc ht =>
          have hsame : abscissa d a = abscissa d c :=
            le_antisymm (hx ▸ hbc) (ht.start_le_end.trans hz.symm.le)
          have hlt : ([] : List Plane).length + rs.length < n := by
            simp at hlen ⊢
            omega
          obtain ⟨xs,hxs,hp,hq⟩ :=
            ih _ hlt rfl (Ascending.stop a ha) ht hsame hz
          refine ⟨(a,c)::xs,Joint.next ha hb hx le_rfl hxs,?_,?_⟩
          · simpa only [List.map_cons, turnSum, cross_self, zero_add] using hp
          · simp [turnSum, hq]
      | @next a c z ls ha hac ht =>
        cases hr with
        | stop b hb =>
          have hsame : abscissa d c = abscissa d b :=
            le_antisymm (ht.start_le_end.trans hz.le) (hx ▸ hac)
          have hlt : ls.length + ([] : List Plane).length < n := by
            simp at hlen ⊢
            omega
          obtain ⟨xs,hxs,hp,hq⟩ :=
            ih _ hlt rfl ht (Ascending.stop b hb) hsame hz
          refine ⟨(c,b)::xs,Joint.next ha hb hx hac hxs,?_,?_⟩
          · simp [turnSum, hp]
          · simpa only [List.map_cons, turnSum, cross_self, zero_add] using hq
        | @next b e w rs hb hbe hs =>
          rcases lt_trichotomy (abscissa d c) (abscissa d e) with hc | he | hc
          · obtain ⟨t,_,_,hm,hx'⟩ :=
              edge_interpolate hK hb hs.start_mem (hx ▸ hac) hc.le (hx ▸ hac.trans_lt hc)
            let m := (1-t) • b + t • e
            change m ∈ K at hm
            change abscissa d m = abscissa d c at hx'
            have keep := Ascending.next hm (hx' ▸ hc.le) hs
            have hlt : ls.length + (e :: rs).length < n := by
              simp at hlen ⊢
              omega
            obtain ⟨xs,hxs,hp,hq⟩ := ih _ hlt rfl ht keep hx'.symm hz
            refine ⟨(c,m)::xs,Joint.next ha hb hx hac hxs,?_,?_⟩
            · simp [turnSum, hp]
            · simp only [List.map_cons, turnSum, hq]
              rw [← add_assoc, cross_insert_affine b e t]
          · have hlt : ls.length + rs.length < n := by
              simp at hlen ⊢
              omega
            obtain ⟨xs,hxs,hp,hq⟩ := ih _ hlt rfl ht hs he hz
            exact ⟨(c,e)::xs,Joint.next ha hb hx hac hxs,by simp [turnSum,hp],by simp [turnSum,hq]⟩
          · obtain ⟨t,_,_,hm,hx'⟩ :=
              edge_interpolate hK ha ht.start_mem (hx.symm ▸ hbe) hc.le (hx.symm ▸ hbe.trans_lt hc)
            let m := (1-t) • a + t • c
            change m ∈ K at hm
            change abscissa d m = abscissa d e at hx'
            have keep := Ascending.next hm (hx' ▸ hc.le) ht
            have hlt : (c :: ls).length + rs.length < n := by
              simp at hlen ⊢
              omega
            obtain ⟨xs,hxs,hp,hq⟩ := ih _ hlt rfl keep hs hx' hz
            refine ⟨(m,e)::xs,Joint.next ha hb hx (hx' ▸ (hx.symm ▸ hbe)) hxs,?_,?_⟩
            · simp only [List.map_cons, turnSum, hp]
              rw [← add_assoc, cross_insert_affine a c t]
            · simp [turnSum, hq]
  exact main _ rfl hl hr hstart hend

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.synchronize


