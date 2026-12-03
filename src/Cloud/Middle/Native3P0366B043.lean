import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B043
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-2039772595028460),(2152720621883097,2690900777353871)]

def boxR00L : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(5919981710178516,6458161865649291),(0,1359848396685639),(6458161865649291,8610882487532388),(-2719696793371279,-2039772595028460),(2152720621883097,2690900777353871)]

def boxR00LL : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(5919981710178516,6458161865649291),(0,1359848396685639),(6458161865649291,7534522176590839),(-2719696793371279,-2039772595028460),(2152720621883097,2690900777353871)]

def boxR00LLL : Box := [(9432317002704587,10611356628042660),(130873398412526144,132641957850533254),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(5919981710178516,6458161865649291),(0,1359848396685639),(6458161865649291,7534522176590839),(-2719696793371279,-2039772595028460),(2152720621883097,2690900777353871)]

theorem exactR00LLL : native3View.lookup (366,8136,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8136,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(9432317002704587,10611356628042660),(132641957850533254,134410517288540364),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(5919981710178516,6458161865649291),(0,1359848396685639),(6458161865649291,7534522176590839),(-2719696793371279,-2039772595028460),(2152720621883097,2690900777353871)]

theorem exactR00LLR : native3View.lookup (366,8136,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8136,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(5919981710178516,6458161865649291),(0,1359848396685639),(7534522176590839,8610882487532388),(-2719696793371279,-2039772595028460),(2152720621883097,2690900777353871)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(5919981710178516,6458161865649291),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-2039772595028460),(2152720621883097,2690900777353871)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨35091427812237568,[12, 0, 9, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨2560093357992960,[12, 0, 9, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨18848472143990528,[12, 0, 9, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨15557600723706880,[12, 0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,8136,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,10611356628042660),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2039772595028460,-1359848396685640),(2152720621883097,2690900777353871)]

def boxR01L : Box := [(9432317002704587,10611356628042660),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(5919981710178516,6458161865649291),(0,1359848396685639),(6458161865649291,8610882487532388),(-2039772595028460,-1359848396685640),(2152720621883097,2690900777353871)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,10611356628042660),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(4759469388399736,5439393586742556),(5919981710178516,6458161865649291),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(-2039772595028460,-1359848396685640),(2152720621883097,2690900777353871)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨7598926625938176,[12, 0, 9, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨25882141097623808,[12, 0, 9, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨38576526314365952,[12, 0, 9, 2, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,8143,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR02LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR02LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR02LRR : native3View.lookup (366,8153,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8153,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,8153,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR03LRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR03LRL : native3View.lookup (366,8153,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8153,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR03LRR : native3View.lookup (366,8153,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8153,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,8153,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR04LRL : native3View.lookup (366,8176,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8176,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR04LRR : native3View.lookup (366,8176,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8176,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR04RRL : native3View.lookup (366,8176,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8176,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR04RRR : native3View.lookup (366,8176,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8176,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,8176,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR05RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,8176,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨29642398790946560,[2, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19455592987593216,[8, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12428015921097728,[9, 2, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10531586338290432,[7, 0, 9, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR06LRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR06LRL : native3View.lookup (366,8184,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8184,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨29642398790946560,[2, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19455592987593216,[8, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12428015921097728,[9, 2, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10531586338290432,[7, 0, 9, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨29642398790946560,[2, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19455592987593216,[8, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12428015921097728,[9, 2, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10531586338290432,[7, 0, 9, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,8184,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR07LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR07LRL : native3View.lookup (366,8190,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8190,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR07LRR : native3View.lookup (366,8190,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8190,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR07RRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done))) .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR07RRR : native3View.lookup (366,8190,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8190,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,8190,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR08LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR08LRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR08LRL : native3View.lookup (366,8190,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8190,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR08LRR : native3View.lookup (366,8190,4,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8190,4,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR08RRL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.rotate 8 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,8190,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR09LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR09LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR09LRR : native3View.lookup (366,8193,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8193,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (2,1) (.branch (0,3) (.branch (2,0) .done .done) .done) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,8193,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10LRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR10LRR : native3View.lookup (366,8193,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8193,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR10RRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

theorem exactR10RRR : native3View.lookup (366,8193,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8193,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,8193,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 12, 0, 9, 2, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,8193,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR12LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (366,8204,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8204,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (366,8204,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8204,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

def boxR12RRL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(0,2152720621883097),(-1359848396685640,0),(0,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (366,8204,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8204,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,8204,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR13LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (366,8204,3,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8204,3,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR13RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (366,8204,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8204,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(0,2719696793371278),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,8204,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-679924198342820,0),(0,1076360310941548)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-679924198342820,0),(0,1076360310941548)]

def boxR14LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-679924198342820,0),(0,1076360310941548)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-679924198342820,0),(0,1076360310941548)]

def boxR14LRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,1359848396685639),(4305441243766194,6458161865649291),(-679924198342820,0),(0,1076360310941548)]

theorem exactR14LRL : native3View.lookup (366,8213,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,8213,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(-679924198342820,0),(0,1076360310941548)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,8213,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(-679924198342820,0),(0,1076360310941548)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(-679924198342820,0),(0,1076360310941548)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(-679924198342820,0),(0,1076360310941548)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,8213,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B043
