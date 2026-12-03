import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B054
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (366,9142,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9142,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,9142,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,5439393586742556),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR01RL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR01RLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

theorem exactR01RLL : native3View.lookup (366,9212,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9212,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4, 7]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)))

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨62984888226189568,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨530241636361472,[1, 4, 7, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨8542464175376896,[10, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,9212,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR02L : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR02LL : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨62984888226189568,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨530241636361472,[1, 4, 7, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨8542464175376896,[10, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,11790396253380733),(113187804032455044,120262041784483484),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,9212,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR03L : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

def boxR03LLL : Box := [(9432317002704587,11790396253380733),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

theorem exactR03LLL : native3View.lookup (366,9212,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9212,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(9432317002704587,11790396253380733),(123799160660497704,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-679924198342820,0),(1076360310941548,2152720621883097)]

theorem exactR03LLR : native3View.lookup (366,9212,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9212,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨62984888226189568,[1, 4, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨530241636361472,[1, 4, 7, 12, 0, 9, 2, 10]⟩,.terminal⟩,⟨⟨8542464175376896,[10, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(5305678314021330,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,9212,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR04RL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR04RLL : Box := [(11790396253380733,14148475504056880),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(11790396253380733,14148475504056880),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR04RLR : native3View.lookup (366,9226,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9226,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (366,9226,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR05L : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR05RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR05RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR05RLL : native3View.lookup (366,9226,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9226,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR05RLR : native3View.lookup (366,9226,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9226,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (366,9226,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR06RL : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,9226,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR07LLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR07LLL : native3View.lookup (366,9226,3,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9226,3,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(11790396253380733,14148475504056880),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR07LLR : native3View.lookup (366,9226,4,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9226,4,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,9226,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(0,2719696793371278),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR08RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR08RLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR08RLL : native3View.lookup (366,9229,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9229,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(2719696793371278,5439393586742556),(10763603109415485,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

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

theorem source_R08 : hybridView.lookup (366,9229,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR09RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,9229,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR10LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(10763603109415485,11839963420357033),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,9229,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR11LLL : native3View.lookup (366,9231,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9231,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,7074237752028440),(13598483966856391,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR11LLR : native3View.lookup (366,9231,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9231,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR11RLL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR11RLL : native3View.lookup (366,9231,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9231,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,9231,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR12LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR12LLL : native3View.lookup (366,9231,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9231,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR12LLR : native3View.lookup (366,9231,4,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9231,4,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR12RLL : native3View.lookup (366,9231,5,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9231,5,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR12RLR : native3View.lookup (366,9231,6,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9231,6,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,9231,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR13LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,13598483966856391),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(13598483966856391,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 3 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,9231,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR14LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR14LLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,8159090380113834),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

theorem exactR14LLL : native3View.lookup (366,9231,7,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9231,7,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def boxR14RL : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(0,7074237752028440),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(11839963420357033,12916323731298582),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-1359848396685640,0),(1076360310941548,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,9231,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR15LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR15LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(0,2719696793371278),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (366,9245,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9245,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

def boxR15LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(0,2719696793371278),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR15LRL : native3View.lookup (366,9245,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9245,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-1359848396685640,0),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (366,9245,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9245,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777),(-1359848396685640,0),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,9245,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B054
