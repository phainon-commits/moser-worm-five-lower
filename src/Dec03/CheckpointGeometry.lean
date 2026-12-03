import CheckpointFinal329
open MoserWorm MoserWorm.GlobalStrict.Four WormCoverage WormCoverage.GlobalData WormCoverage.Historical
namespace FifthStrict.Endpoint

def NativeInside (p : Placement) (b : Box) := inBox nativeReal (nativeCoord p) 0 b

def EarlyCutsAt (p : Placement) (w : ℂ ≃ᵢ ℂ) : Prop :=
  (∀ part i b, OnArchive part → part.at i b .highCut → ProjectionBands.accepted b = false →
     NativeInside p b → U4 < normArea5 p w) ∧
  (∀ part i b, OnArchive part → part.at i b .prior2483 → NativeInside p b → U4 < normArea5 p w) ∧
  (∀ part i b, OnArchive part → part.at i b .prior4052 → NativeInside p b → U4 < normArea5 p w)

theorem candidate_at (p : Placement) (w : ℂ ≃ᵢ ℂ) (e : EarlyCutsAt p w)
    (part : Partition.inPart (nativeCoord p)) (small : normArea5 p w ≤ U4) :
    HistoricalExactCandidate (nativeCoord p) := by
  have first := exact_from_archived_partition (nativeCoord p) part (U4 < normArea5 p w)
    (fun q h i b atQ hit => by
      cases ok : ProjectionBands.accepted b with
      | false => exact e.1 q i b h atQ ok hit
      | true => exact lt_of_lt_of_le (by norm_num [U4,U4Q]) (ProjectionBands.lower b ok p w hit))
    (fun q h i b atQ hit => e.2.1 q i b h atQ hit)
    (fun q h i b atQ hit => e.2.2 q i b h atQ hit)
  exact first.resolve_left (not_lt_of_ge small)

def HasClear (bs : List Box) (p : Placement) : Prop :=
  Continuation.ClosedHere p ∨ NativeInside p Historical329.raw ∨ ∃ b ∈ bs, NativeInside p b

def AllClear (bs : List Box) : Prop :=
  ∀ b ∈ bs, ∀ p w, NativeInside p b → U4 < normArea5 p w

def AllRows (rows : List Row) : Prop :=
  ∀ r ∈ rows, ∀ p w, holdsSome nativeReal (nativeCoord p) r.cuts → U4 < normArea5 p w

def RestRows (rows : List Row) (p : Placement) (w : ℂ ≃ᵢ ℂ) : Prop :=
  (∀ r ∈ FrozenFiveAreaOrdinary, r ∉ Ordinary.localRows → r ∉ rows →
    holdsSome nativeReal (nativeCoord p) r.cuts → U4 < normArea5 p w) ∧
  (∀ r ∈ FrozenFiveAreaExceptional, ∀ c ∈ r.tree.proofBoxes, NativeInside p c → U4 < normArea5 p w)

theorem rows_append {a b : List Row} (ha : AllRows a) (hb : AllRows b) : AllRows (a++b) :=
  fun r mem => (List.mem_append.mp mem).elim (ha r) (hb r)

theorem boxes_append {a b : List Box} (ha : AllClear a) (hb : AllClear b) : AllClear (a++b) :=
  fun r mem => (List.mem_append.mp mem).elim (ha r) (hb r)

theorem cleared (bs : List Box) (checked : AllClear bs) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (h : HasClear bs p) : U4 < normArea5 p w := by
  rcases h with a | b | ⟨b,list,hit⟩
  · exact Continuation.closed_above p w a
  · exact Historical329.entire p w b
  · exact checked b list p w hit

theorem every_from_rest (bs : List Box) (rows : List Row) (known : AllClear bs) (knownRows : AllRows rows)
    (hist : ∀ p w, ¬ HasClear bs p → EarlyCutsAt p w)
    (transport : ∀ p w, ¬ HasClear bs p → HistoricalExactCandidate (nativeCoord p) →
      normArea5 p w ≤ U4 → FrozenFiveAreaContains (nativeCoord p))
    (unresolved : ∀ p w, ¬ HasClear bs p → RestRows rows p w)
    (g : FivePose) : U4 < area5 g := by
  by_contra! small
  obtain ⟨p,w,ang,eq⟩ := normalize_five g
  have cap := eq.trans_le small
  have openPose : ¬ HasClear bs p := fun h => (not_lt_of_ge cap) (cleared bs known p w h)
  have hit := candidate_at p w (hist p w openPose) (Partition.small_pose_in_part p w ang cap) cap
  have found := transport p w openPose hit cap
  have options := unresolved p w openPose
  apply (not_lt_of_ge cap)
  apply frozenFiveAreaExclusion (nativeCoord p) (U4 < normArea5 p w) _ options.2 found
  intro r list mem
  by_cases prev : r ∈ Ordinary.localRows
  · exact Ordinary.local_semantics p w r prev mem
  by_cases passed : r ∈ rows
  · exact knownRows r passed p w mem
  exact options.1 r list prev passed mem

theorem separation_for_scope (bs : List Box) (rows : List Row) (known : AllClear bs) (knownRows : AllRows rows)
    (hist : ∀ p w, ¬ HasClear bs p → EarlyCutsAt p w)
    (transport : ∀ p w, ¬ HasClear bs p → HistoricalExactCandidate (nativeCoord p) →
      normArea5 p w ≤ U4 → FrozenFiveAreaContains (nativeCoord p))
    (unresolved : ∀ p w, ¬ HasClear bs p → RestRows rows p w) :
    U4 - Tight.tight ≤ mu5 - mu4 := by
  have h5 := le_mu5 U4 (fun g => (every_from_rest bs rows known knownRows hist transport unresolved g).le)
  have h4 := (mu4_le Upper.upperPose).trans Tight.actual_tight
  linarith
#print axioms candidate_at
#print axioms separation_for_scope
end FifthStrict.Endpoint
