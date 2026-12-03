import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B057
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,7454,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(0,2719696793371278),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(0,1359848396685639),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,7454,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR02RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,7457,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR03LLL : native3View.lookup (382,7457,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7457,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03LRL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR03RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) (.branch (1,0) .done .done) .done)

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR03RLR : native3View.lookup (382,7457,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7457,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,7457,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,7466,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,1359848396685639),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR05LLL : native3View.lookup (382,7466,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7466,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR05LRL : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(0,1359848396685639),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR05LRR : native3View.lookup (382,7466,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7466,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 4 9 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,7466,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06LLL : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06LLL : native3View.lookup (382,7476,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7476,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06RLL : native3View.lookup (382,7476,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7476,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR06RLR : native3View.lookup (382,7476,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7476,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,7476,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,7476,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR08RL : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,1359848396685639),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR08RLL : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,1359848396685639),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,1359848396685639),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR08RRL : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,2152720621883097)]

theorem exactR08RRL : native3View.lookup (382,7483,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7483,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,7483,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(10611356628042660,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(10611356628042660,11790396253380733),(127336279536511924,130873398412526144),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR09RL : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,1359848396685639),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR09RLL : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,1359848396685639),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,1359848396685639),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR09RRL : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(8842797190035550,10611356628042660),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,7484,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨24954917714921984,[10, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 1 6 true (.side 11 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨46307060315929344,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨795616007076608,[0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def boxR10RLL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (382,7493,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7493,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨24954917714921984,[10, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 1 6 true (.side 11 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨46307060315929344,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨795616007076608,[0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨24954917714921984,[10, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 1 6 true (.side 11 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨46307060315929344,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨795616007076608,[0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,7493,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,10611356628042660),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR11LL : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨5990830497231104,[11, 4, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨1668481851088384,[11, 4, 7, 0, 9, 8, 3, 10, 1]⟩,.terminal⟩,⟨⟨21744574252542976,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨33737116382177536,[11, 4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨8916591054887936,[4, 0, 8, 5, 1, 11]⟩,.terminal⟩] (.branch (2,0) (.branch (2,3) (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done) .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR11LRL : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨5990830497231104,[11, 4, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨1668481851088384,[11, 4, 7, 0, 9, 8, 3, 10, 1]⟩,.terminal⟩,⟨⟨21744574252542976,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨33737116382177536,[11, 4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨8916591054887936,[4, 0, 8, 5, 1, 11]⟩,.terminal⟩] (.branch (2,0) (.branch (2,3) (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨5990830497231104,[11, 4, 12, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨1668481851088384,[11, 4, 7, 0, 9, 8, 3, 10, 1]⟩,.terminal⟩,⟨⟨21744574252542976,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨33737116382177536,[11, 4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨8916591054887936,[4, 0, 8, 5, 1, 11]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,7499,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(10611356628042660,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR12L : Box := [(10611356628042660,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR12LL : Box := [(10611356628042660,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(10611356628042660,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR12LRL : Box := [(10611356628042660,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(10611356628042660,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR12RL : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR12RLL : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(4305441243766194,5381801554707742),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(5381801554707742,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

theorem exactR12RLR : native3View.lookup (382,7500,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7500,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR12RRL : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

theorem exactR12RRR : native3View.lookup (382,7500,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7500,1,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (382,7500,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(10611356628042660,11790396253380733),(127336279536511924,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR13L : Box := [(10611356628042660,11790396253380733),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR13RL : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR13RLL : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(2719696793371278,4079545190056917),(4305441243766194,5381801554707742),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

theorem exactR13RLR : native3View.lookup (382,7500,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7500,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(10611356628042660,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (382,7500,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR14L : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR14LL : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR14LLL : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(4305441243766194,5381801554707742),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(5381801554707742,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

theorem exactR14LLR : native3View.lookup (382,7500,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7500,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR14LRL : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(4305441243766194,5381801554707742),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(5381801554707742,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

theorem exactR14LRR : native3View.lookup (382,7500,4,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7500,4,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(4305441243766194,6458161865649291),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,3) (.branch (0,1) (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done .done)) .done) .done) .done))

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,7500,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(10611356628042660,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR15L : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR15LL : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR15LRL : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,2152720621883097)]

theorem exactR15LRL : native3View.lookup (382,7500,5,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,7500,5,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(10611356628042660,11790396253380733),(134410517288540364,137947636164554584),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR15RL : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR15RLL : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(0,1359848396685639),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def boxR15RRL : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(6458161865649291,7534522176590839),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(10611356628042660,11790396253380733),(137947636164554584,141484755040568805),(7074237752028440,8842797190035550),(5439393586742556,6799241983428195),(4843621399236968,5381801554707742),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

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

theorem source_R15 : hybridView.lookup (382,7500,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B057
