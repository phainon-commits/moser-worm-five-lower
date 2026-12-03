import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 7, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨35777385932611072,[0, 6, 10, 1, 11, 7, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28367933261271808,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7124582147496960,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨643786085788672,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨143906610759424,[10, 1, 11, 8, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (783,632,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,632,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨35777385932611072,[0, 6, 10, 1, 11, 7, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28367933261271808,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7124582147496960,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨643786085788672,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨143906610759424,[10, 1, 11, 8, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (783,632,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,632,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,632,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨35777385932611072,[0, 6, 10, 1, 11, 7, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28367933261271808,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7124582147496960,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨643786085788672,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨143906610759424,[10, 1, 11, 8, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (783,632,4,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,632,4,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (783,632,5,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,632,5,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨35777385932611072,[0, 6, 10, 1, 11, 7, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28367933261271808,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7124582147496960,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨643786085788672,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨143906610759424,[10, 1, 11, 8, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 0, 6, 10, 1, 7, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR01RRR : native3View.lookup (783,632,6,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,632,6,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,632,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨35777385932611072,[0, 6, 10, 1, 11, 7, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28367933261271808,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7124582147496960,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨643786085788672,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨143906610759424,[10, 1, 11, 8, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 6, 1, 7, 4, 8, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) .done (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done))

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨35777385932611072,[0, 6, 10, 1, 11, 7, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28367933261271808,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7124582147496960,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨643786085788672,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨143906610759424,[10, 1, 11, 8, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 6, 10, 1, 7, 4, 8, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨35777385932611072,[0, 6, 10, 1, 11, 7, 8, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28367933261271808,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7124582147496960,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨643786085788672,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨143906610759424,[10, 1, 11, 8, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (783,632,7,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,632,7,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 6, 10, 1, 4, 8, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,632,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨19147860163024128,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨8351729470784512,[9, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨40303099678546176,[2, 6, 1, 8, 5]⟩,.terminal⟩,⟨⟨4254904725573120,[2, 6, 1, 4, 8]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)))))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨19147860163024128,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨8351729470784512,[9, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨40303099678546176,[2, 6, 1, 8, 5]⟩,.terminal⟩,⟨⟨4254904725573120,[2, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR03RLR : native3View.lookup (783,642,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,642,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨19147860163024128,[2, 10, 1, 4, 8]⟩,.terminal⟩,⟨⟨8351729470784512,[9, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨40303099678546176,[2, 6, 1, 8, 5]⟩,.terminal⟩,⟨⟨4254904725573120,[2, 6, 1, 4, 8]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) .done .done)))))))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,642,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR04LL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR04LLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR04LLL : native3View.lookup (783,647,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,647,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR04LLR : native3View.lookup (783,647,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,647,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR04LRL : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR04LRL : native3View.lookup (783,647,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,647,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR04LRR : native3View.lookup (783,647,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,647,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,647,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05LL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR05LLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR05LLL : native3View.lookup (783,647,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,647,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,0) (.branch (0,1) (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done) .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,8842797190035550),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,647,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06LL : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06LLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR06LLL : native3View.lookup (783,659,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,659,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR06LLR : native3View.lookup (783,659,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,659,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨6210912750658560,[12, 9, 6, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43059376242501376,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5975152434654208,[6, 10, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9223267689868800,[2, 6, 1, 4, 12]⟩,.terminal⟩,⟨⟨2960841587853568,[2, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4628043332391424,[4, 9, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR06RLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨6210912750658560,[12, 9, 6, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43059376242501376,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5975152434654208,[6, 10, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9223267689868800,[2, 6, 1, 4, 12]⟩,.terminal⟩,⟨⟨2960841587853568,[2, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4628043332391424,[4, 9, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done))) .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR06RLR : native3View.lookup (783,659,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,659,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨6210912750658560,[12, 9, 6, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43059376242501376,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5975152434654208,[6, 10, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9223267689868800,[2, 6, 1, 4, 12]⟩,.terminal⟩,⟨⟨2960841587853568,[2, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4628043332391424,[4, 9, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,659,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR07LLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR07LLL : native3View.lookup (783,659,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,659,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR07LLR : native3View.lookup (783,659,4,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,659,4,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨6210912750658560,[12, 9, 6, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43059376242501376,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5975152434654208,[6, 10, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9223267689868800,[2, 6, 1, 4, 12]⟩,.terminal⟩,⟨⟨2960841587853568,[2, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4628043332391424,[4, 9, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨6210912750658560,[12, 9, 6, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43059376242501376,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5975152434654208,[6, 10, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9223267689868800,[2, 6, 1, 4, 12]⟩,.terminal⟩,⟨⟨2960841587853568,[2, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4628043332391424,[4, 9, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,659,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR08LL : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def boxR08LLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 8, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

theorem exactR08LLR : native3View.lookup (783,659,5,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,659,5,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨6210912750658560,[12, 9, 6, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43059376242501376,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5975152434654208,[6, 10, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9223267689868800,[2, 6, 1, 4, 12]⟩,.terminal⟩,⟨⟨2960841587853568,[2, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4628043332391424,[4, 9, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1076360310941548,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨6210912750658560,[12, 9, 6, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43059376242501376,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5975152434654208,[6, 10, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨9223267689868800,[2, 6, 1, 4, 12]⟩,.terminal⟩,⟨⟨2960841587853568,[2, 6, 10, 1, 7, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4628043332391424,[4, 9, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,659,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 8, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 1, 7, 8, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (783,660,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 8, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR09RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 7, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR09RRR : native3View.lookup (783,660,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,660,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 8, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR10LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 7, 8]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR10LRR : native3View.lookup (783,660,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,2,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 4 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,660,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 8, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (783,660,3,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,3,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR11LRR : native3View.lookup (783,660,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,4,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 4 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 8, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR11RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR11RRL : native3View.lookup (783,660,5,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,5,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR11RRR : native3View.lookup (783,660,6,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,6,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,660,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 8, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (783,660,7,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,7,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 8]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 8, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR12RRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (783,660,8,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,660,8,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,660,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 1, 7, 8, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (783,661,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,661,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR13LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (783,661,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,661,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨19153250018959360,[9, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨1819164575501056,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨51085179443467520,[9, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,661,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR14L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR14LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR14LLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (783,661,2,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,661,2,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨19153250018959360,[9, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨1819164575501056,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨51085179443467520,[9, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR14RL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR14RLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 7, 8, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (783,661,3,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,661,3,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨19153250018959360,[9, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨1819164575501056,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨51085179443467520,[9, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,661,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15L : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15LL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15LLL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (783,661,4,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,661,4,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (783,661,5,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,661,5,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def boxR15LRL : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (783,661,6,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,661,6,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (783,661,7,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,661,7,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨19153250018959360,[9, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨1819164575501056,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨51085179443467520,[9, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,661,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B003
