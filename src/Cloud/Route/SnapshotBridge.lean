import CropIntegerSnapshot
open WormCoverage WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.SnapshotBridge
/-- A finite decoded shard, with the same parser as historical lookup. -/
def decoded (s : Snapshot) (part : Nat) : List CropIntegerSnapshot.Entry :=
  (((s.shardRows[part]?).getD "").splitOn "|").filterMap (rowIn (atoms s) part)

theorem find_filterMap {α β γ : Type} (f : α → Option β) (g : β → Option γ) (xs : List α) :
    xs.findSome? (fun x => (f x).bind g) = (xs.filterMap f).findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.findSome?_cons, hx, ih]
    | some y => cases hy : g y <;> simp [List.findSome?_cons, hx, hy, ih]

theorem lookup_decoded (s : Snapshot) (k : Endpoint.Key) :
    s.lookup k = CropIntegerSnapshot.ledger (decoded s k.1) k := by
  unfold Snapshot.lookup CropIntegerSnapshot.ledger decoded
  exact find_filterMap (rowIn (atoms s) k.1)
    (fun item => if item.1 = k then some item.2 else none) _
end FifthStrict.CloudRoute.SnapshotBridge
