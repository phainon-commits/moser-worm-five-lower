import Dec03.WriteStep19
open WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem changes_frozen : passes (applyTimeline archivedFiveAreaTimeline (fun _ => none)) [] := pass19

theorem raw_untouched_or_frozen (k : Key) (b : Box) (x : Nat → ℝ)
    (hit : lateResult k = some b) (inside : inBox nativeReal x 0 b) :
    (changes[k]? = none ∧ stationaryView.lookup k = some b) ∨ FrozenFiveAreaContains x := by
  rcases finish_written changes_frozen stationaryView.lookup k b hit with old | ⟨a,h⟩
  · exact .inl old
  · exact .inr (resolve_sound a b h x inside)

theorem linked_to_frozen (x : Nat → ℝ) (mem : member x linkedFinal) : FrozenFiveAreaContains x := by
  obtain ⟨k,b,hit,inside⟩ := mem
  rcases finish_written changes_frozen linkedStationary k b hit with old | ⟨a,h⟩
  · exact untouched_linked x k b old.1 hit inside
  · exact resolve_sound a b h x inside

#print axioms changes_frozen
#print axioms raw_untouched_or_frozen
#print axioms linked_to_frozen
end FifthStrict.Endpoint
