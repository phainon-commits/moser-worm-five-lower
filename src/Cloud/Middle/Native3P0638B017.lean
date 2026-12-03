import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0638B017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨7836972597865984,[5, 0, 2, 7, 3, 1]⟩,.terminal⟩,⟨⟨21607870759708672,[5, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨12360755144583424,[0, 7, 1, 5, 4]⟩,.terminal⟩,⟨⟨30251995535769856,[7, 1, 11, 5, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,6458161865649291),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def boxR00RL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def boxR00RRL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(0,1076360310941548)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

theorem exactR00RRR : native3View.lookup (638,3434,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3434,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (638,3434,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨60645334639314432,[0, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨11412259398613504,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (638,3435,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02L : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨40400414798542336,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨697451541147136,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨623470114696704,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨30336257583541760,[0, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02RL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def boxR02RLL : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,6458161865649291),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done) .done)

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

theorem exactR02RLR : native3View.lookup (638,3463,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3463,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(14148475504056880,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(0,1359848396685639),(0,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (638,3463,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,7074237752028440),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR03LLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,3537118876014220),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (638,3471,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3471,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (638,3471,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR04LLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(0,3537118876014220),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (638,3471,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3471,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (638,3471,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR05LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR05LLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (638,3471,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3471,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (638,3471,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (638,3471,3,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3471,3,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 6]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5381801554707742,5919981710178516),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (638,3471,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,15327515129394953),(265283915701066510,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(14148475504056880,15327515129394953),(265283915701066510,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(14148475504056880,15327515129394953),(265283915701066510,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (638,3481,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,15327515129394953),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(14148475504056880,15327515129394953),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR08LL : Box := [(14148475504056880,15327515129394953),(265283915701066510,268821034577080730),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(14148475504056880,15327515129394953),(265283915701066510,268821034577080730),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(14148475504056880,15327515129394953),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (638,3481,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(15327515129394953,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(15327515129394953,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR09LL : Box := [(15327515129394953,16506554754733027),(261746796825052290,265283915701066510),(0,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR09LLL : Box := [(15327515129394953,16506554754733027),(261746796825052290,265283915701066510),(0,3537118876014220),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(15327515129394953,16506554754733027),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (638,3482,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3482,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(15327515129394953,16506554754733027),(265283915701066510,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(15327515129394953,16506554754733027),(261746796825052290,268821034577080730),(0,7074237752028440),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (638,3482,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(15327515129394953,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(15327515129394953,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR10LL : Box := [(15327515129394953,16506554754733027),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR10LLL : Box := [(15327515129394953,16506554754733027),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (638,3482,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3482,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(15327515129394953,16506554754733027),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(15327515129394953,16506554754733027),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(15327515129394953,16506554754733027),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (638,3482,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,7074237752028440),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,7074237752028440),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR11LL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,3537118876014220),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR11LRL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (638,3484,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3484,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨21712556385141504,[1, 5, 6, 0, 2, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨50345037652786432,[5, 0, 2, 7, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,7074237752028440),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (638,3484,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR12LL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR12LLL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (638,3484,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3484,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨21712556385141504,[1, 5, 6, 0, 2, 3]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨50345037652786432,[5, 0, 2, 7, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) (.branch (0,0) .done .done) .done) .done))

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (638,3484,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,3537118876014220),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR13LRL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 3, 4, 5, 6, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (638,3491,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3491,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,11790396253380733),(265283915701066510,268821034577080730),(0,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (638,3491,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(0,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR14LL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(0,3537118876014220),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR14LRL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (638,3491,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3491,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (638,3491,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3491,2,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(9432317002704587,11790396253380733),(265283915701066510,268821034577080730),(0,7074237752028440),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (638,3491,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR15LL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR15LLL : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 11, 4, 5, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (638,3491,3,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(638,3491,3,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(9432317002704587,11790396253380733),(261746796825052290,265283915701066510),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 4, 5, 6]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,11790396253380733),(265283915701066510,268821034577080730),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(5919981710178516,6458161865649291),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (638,3491,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0638B017
