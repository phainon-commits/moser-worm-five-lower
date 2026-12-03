import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B059
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR00LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR00LLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,1359848396685639),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR00LLR : native3View.lookup (382,7581,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR00LRL : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,1359848396685639),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR00LRR : native3View.lookup (382,7581,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,2,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,7581,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01LLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,0) (.branch (0,1) .done .done) .done) .done))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR01LLR : native3View.lookup (382,7581,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01LRL : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR01LRL : native3View.lookup (382,7581,4,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,4,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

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

def boxR01R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR01RLL : native3View.lookup (382,7581,5,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,5,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR01RLR : native3View.lookup (382,7581,6,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,6,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR01RRL : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR01RRL : native3View.lookup (382,7581,7,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,7,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR01RRR : native3View.lookup (382,7581,8,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7581,8,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,7581,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,7581,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,7581,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR04LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR04LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04LLL : native3View.lookup (382,7584,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7584,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04LLR : native3View.lookup (382,7584,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7584,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR04LRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04LRL : native3View.lookup (382,7584,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7584,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04LRR : native3View.lookup (382,7584,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7584,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))) .done)

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04RLR : native3View.lookup (382,7584,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7584,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR04RRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04RRL : native3View.lookup (382,7584,5,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7584,5,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR04RRR : native3View.lookup (382,7584,6,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7584,6,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,7584,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,7584,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,7584,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(9518938776799473,10198862975142293),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,7584,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR08LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR08LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR08LLR : native3View.lookup (382,7585,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7585,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR08LRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR08LRL : native3View.lookup (382,7585,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7585,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

theorem exactR08LRR : native3View.lookup (382,7585,2,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7585,2,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR08RLR : native3View.lookup (382,7585,3,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7585,3,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR08RRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR08RRL : native3View.lookup (382,7585,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7585,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR08RRR : native3View.lookup (382,7585,5,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7585,5,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,7585,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,7585,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR10RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def boxR10RRL : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

theorem exactR10RRL : native3View.lookup (382,7585,6,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7585,6,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,1076360310941548)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,7585,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR11RRL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR11RRR : native3View.lookup (382,7606,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,7606,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR12LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (382,7606,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR12LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (382,7606,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (382,7606,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,3,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR12RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (382,7606,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR12RRR : native3View.lookup (382,7606,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,5,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,7606,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR13RRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR13RRL : native3View.lookup (382,7606,6,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,6,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR13RRR : native3View.lookup (382,7606,7,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,7,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,7606,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,7606,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (382,7606,8,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7606,8,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,7606,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B059
