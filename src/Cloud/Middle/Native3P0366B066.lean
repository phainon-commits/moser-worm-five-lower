import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0366B066
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RLL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,3537118876014220),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 6, 4, 12]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,0) (.branch (0,1) .done .done) .done))

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (366,9931,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01RLL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (366,9931,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9931,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (366,9931,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RLL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (366,9932,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9932,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (366,9932,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LLL : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (366,9937,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9937,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(152096111668611465,155633230544625685),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (366,9937,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LRL : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04LRR : native3View.lookup (366,9940,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9940,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (366,9940,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 1, 4, 12]⟩,(.cut 3 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR05RL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RRL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (366,9942,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9942,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 12]⟩,(.cut 1 8 true (.side 8 true) (.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (366,9942,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LLL : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (366,9945,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9945,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (366,9945,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9945,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LRL : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR06LRL : native3View.lookup (366,9945,2,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9945,2,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (366,9945,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9945,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (366,9945,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(0,7074237752028440),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RRL : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (366,9951,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9951,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(0,7074237752028440),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (366,9951,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RL : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RLL : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR08RLL : native3View.lookup (366,9951,1,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9951,1,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,4305441243766194)]

def boxR08RRL : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (366,9951,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9951,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(14148475504056880,16506554754733027),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,6799241983428195),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (366,9951,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,17678029156913308),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (366,9958,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LLL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨28671671740810496,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨43385922297117440,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (366,9966,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9966,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR10LRL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨28671671740810496,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨43385922297117440,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (366,9966,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,21222713256085320),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLL : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,21222713256085320),(16318180760227669,19037877553598947),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨28671671740810496,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨43385922297117440,[0, 8, 3, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,21222713256085320),(19037877553598947,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(21222713256085320,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,14148475504056880),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (366,9966,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR12RLL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 3, 1, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLR : native3View.lookup (366,9972,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9972,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (366,9972,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RLL : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (366,9972,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9972,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(14148475504056880,16506554754733027),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (366,9972,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4, 12, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR14RLR : native3View.lookup (366,9973,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9973,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(0,3537118876014220),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRR : native3View.lookup (366,9973,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9973,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (366,9973,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RLL : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (366,9973,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9973,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (366,9973,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(366,9973,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(16506554754733027,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(13598483966856391,14958332363542030),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (1,0) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (366,9973,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0366B066
