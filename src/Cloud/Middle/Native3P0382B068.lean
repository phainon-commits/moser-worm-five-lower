import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B068
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR00LL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,8145,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 3, 1, 11, 4, 7]⟩,(.cut 3 9 true (.side 5 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,8145,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR02RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR02RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (382,8145,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,8145,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR03LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (382,8145,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (382,8145,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (382,8145,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,3,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,3) (.branch (0,1) (.branch (2,1) .done (.branch (0,0) .done .done)) .done) .done) .done))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR03RRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (382,8145,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR03RRR : native3View.lookup (382,8145,5,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,5,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (382,8145,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR04LLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04LLL : native3View.lookup (382,8145,6,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,6,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04LRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (382,8145,7,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,7,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04LRR : native3View.lookup (382,8145,8,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,8,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR04RRL : Box := [(11790396253380733,14148475504056880),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04RRL : native3View.lookup (382,8145,9,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8145,9,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(11790396253380733,14148475504056880),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(5381801554707742,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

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

theorem source_R04 : hybridView.lookup (382,8145,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,8148,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,8149,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR07LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (2,1) .done .done)) .done)) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,8151,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,8151,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR09RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (382,8151,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8151,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR09RRL : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (382,8151,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8151,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,15638256561884849),(4305441243766194,5381801554707742),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,8151,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,8152,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,8152,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,6799241983428195),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(6799241983428195,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

theorem exactR12LLR : native3View.lookup (382,8152,0,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8152,0,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(15638256561884849,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,8152,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨2016732818009088,[4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨52296092486898176,[9, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14802051528851456,[9, 2, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942717204169216,[9, 2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,8222,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR14LL : Box := [(9432317002704587,11790396253380733),(134410517288540364,137947636164554584),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨2016732818009088,[4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨52296092486898176,[9, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14802051528851456,[9, 2, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942717204169216,[9, 2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,11790396253380733),(137947636164554584,141484755040568805),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(8842797190035550,10611356628042660),(16318180760227669,17678029156913308),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨2016732818009088,[4, 7, 0, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨52296092486898176,[9, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14802051528851456,[9, 2, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2942717204169216,[9, 2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,8222,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

def boxR15RRL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 3, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6458161865649291),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR15RRR : native3View.lookup (382,8227,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,8227,0,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,8227,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B068
