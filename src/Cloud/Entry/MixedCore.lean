import Cloud.Entry.LandingKeys
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudEntry

theorem checked (part : Nat) (b : Box) (d : DirectRoute.IntegerPacket)
    (ok : DirectRoute.integerCheck (reachableShard part)
      DirectRoute.actualPins d b = true) : SemanticRoute.Enters reachableHybrid b := by
  intro p w inside
  rcases DirectRoute.integer_sound _ _ DirectRoute.actualPins_ok d b ok p w inside with h | ⟨k,c,h,mem⟩
  · exact .inl h
  · exact .inr ⟨k,c,reachable_scoped h,mem⟩

theorem join (b l r : Box) (axis : Nat) (eq : closedChildren b axis = (l,r))
    (left : SemanticRoute.Enters reachableHybrid l)
    (right : SemanticRoute.Enters reachableHybrid r) : SemanticRoute.Enters reachableHybrid b := by
  intro p w h
  have openC := closedChildren_cover (nativeCoord p) b axis h
  rw [eq] at openC
  exact openC.elim (left p w) (right p w)
end FifthStrict.CloudEntry
