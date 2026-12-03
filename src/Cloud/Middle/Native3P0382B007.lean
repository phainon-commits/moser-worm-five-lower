import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR00LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

theorem exactR00LLL : native3View.lookup (382,972,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,972,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

theorem exactR00LRL : native3View.lookup (382,972,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,972,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,3537118876014220),(14958332363542030,16318180760227669),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,972,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,3537118876014220),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,3537118876014220),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR01LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(0,3537118876014220),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def boxR01LRL : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

theorem exactR01LRL : native3View.lookup (382,997,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,997,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,3537118876014220),(16318180760227669,17678029156913308),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(1076360310941548,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,997,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(1768559438007110,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,538180155470774)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(1768559438007110,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,538180155470774)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(1768559438007110,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(0,538180155470774)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(1768559438007110,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(0,538180155470774)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(1768559438007110,3537118876014220),(17678029156913308,19037877553598947),(5381801554707742,6458161865649291),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,538180155470774)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,1000,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR03LL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR03LLL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,12238635570170752),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR03RL : Box := [(4716158501352293,7074237752028440),(120262041784483484,123799160660497704),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR03RRL : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,14958332363542030),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

theorem exactR03RRL : native3View.lookup (382,1023,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1023,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,1023,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,1023,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR05L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR05LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR05LRL : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(19037877553598947,20397725950284586),(4305441243766194,5381801554707742),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

theorem exactR05LRL : native3View.lookup (382,1024,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1024,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(0,3537118876014220),(20397725950284586,21757574346970226),(4305441243766194,5381801554707742),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨36570234406525184,[0, 2, 3, 4]⟩,.terminal⟩,⟨⟨30555171074474496,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨4932188556928256,[0, 2, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,1024,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR06L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,5381801554707742),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,1024,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR07L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,1025,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR08L : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR08LL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(0,3537118876014220),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR08LLL : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(0,3537118876014220),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

theorem exactR08LLL : native3View.lookup (382,1025,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1025,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(7074237752028440,9432317002704587),(134410517288540364,137947636164554584),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(7074237752028440,9432317002704587),(137947636164554584,141484755040568805),(0,3537118876014220),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def boxR08LRL : Box := [(7074237752028440,9432317002704587),(137947636164554584,141484755040568805),(0,3537118876014220),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) (.branch (1,3) .done .done) .done))) .done) .done))

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(7074237752028440,9432317002704587),(137947636164554584,141484755040568805),(0,3537118876014220),(20397725950284586,21757574346970226),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(19037877553598947,21757574346970226),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,1076360310941548)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,1025,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR09L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨17827930114543872,[7, 0, 8, 2, 5, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12633339912537600,[7, 0, 9, 8, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7201469561735168,[8, 10, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨5061847893097984,[7, 0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16736764121667584,[8, 3, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨12596242434345728,[8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,1378,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨55461758246298624,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨556652266320128,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨16039183525309184,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(6458161865649291,7534522176590839),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 3 6 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (0,3) .done .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,1397,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR11LLL : native3View.lookup (382,1400,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1400,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR11LLR : native3View.lookup (382,1400,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1400,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(0,2719696793371278),(1076360310941548,2152720621883097)]

def boxR11RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR11RRL : native3View.lookup (382,1400,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1400,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(7534522176590839,8610882487532388),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

theorem exactR11RRR : native3View.lookup (382,1400,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1400,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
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

theorem source_R11 : hybridView.lookup (382,1400,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR12LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨1206087377040128,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33240398243471616,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨798140281799680,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17096106565955840,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5467389961737728,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9277797402355200,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 11 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨4971674205567744,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (382,1467,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1467,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨1206087377040128,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33240398243471616,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨798140281799680,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17096106565955840,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5467389961737728,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9277797402355200,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 11 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨4971674205567744,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨1206087377040128,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33240398243471616,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨798140281799680,[8, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17096106565955840,[5, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5467389961737728,[7, 0, 8, 2, 3, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9277797402355200,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 7 true (.side 11 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨4971674205567744,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,1467,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨38493554964704512,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨142186110132480,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18993421121092096,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14428431841998848,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨38493554964704512,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨142186110132480,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18993421121092096,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14428431841998848,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR13RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (382,1586,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1586,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨38493554964704512,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨142186110132480,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18993421121092096,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14428431841998848,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,1586,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨38493554964704512,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨142186110132480,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18993421121092096,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14428431841998848,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨38493554964704512,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨142186110132480,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18993421121092096,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14428431841998848,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (382,1586,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1586,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨38493554964704512,[6, 4, 7, 0, 9, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨142186110132480,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18993421121092096,[2, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14428431841998848,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,1586,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15RL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR15RLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (382,1600,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1600,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (382,1600,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1600,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,1600,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B007
