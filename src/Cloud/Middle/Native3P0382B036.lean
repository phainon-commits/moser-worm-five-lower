import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR00L : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (382,4036,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4036,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (382,4036,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4036,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,4036,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR01RLL : native3View.lookup (382,4036,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4036,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) (.branch (2,0) (.branch (0,1) .done (.branch (0,3) (.branch (2,1) .done .done) .done)) .done) .done) .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,4036,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR02LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (382,4054,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4054,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (382,4054,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4054,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨1613480518590464,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1859540711073536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24921024220259840,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨30793211157324288,[6, 4, 7, 0, 8, 2, 5, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6308725106932736,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6561612323747072,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨1613480518590464,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1859540711073536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24921024220259840,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨30793211157324288,[6, 4, 7, 0, 8, 2, 5, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6308725106932736,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6561612323747072,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,4054,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR03LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(16318180760227669,17678029156913308),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (382,4054,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4054,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(17678029156913308,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨1613480518590464,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1859540711073536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24921024220259840,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨30793211157324288,[6, 4, 7, 0, 8, 2, 5, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6308725106932736,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6561612323747072,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done (.branch (1,0) (.branch (2,3) (.branch (1,3) .done .done) .done) .done))

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨1613480518590464,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1859540711073536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24921024220259840,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨30793211157324288,[6, 4, 7, 0, 8, 2, 5, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6308725106932736,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6561612323747072,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨1613480518590464,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1859540711073536,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨24921024220259840,[6, 4, 7, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨30793211157324288,[6, 4, 7, 0, 8, 2, 5, 1]⟩,(.cut 2 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6308725106932736,[8, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6561612323747072,[6, 4, 7, 12, 0, 9, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done (.branch (2,3) (.branch (1,0) (.branch (1,3) .done .done) .done) .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,4054,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR04L : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (2,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (1,1) (.branch (2,3) .done .done) .done)) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,4061,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR05L : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨30676471659912704,[6, 4, 7, 0, 9, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18441662550599680,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16352750194246400,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5411451202673408,[3, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨1175258430495744,[8, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,4062,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR06LL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR06LLL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (382,4063,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] (.branch (2,0) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,4063,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR07LL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR07LRL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (382,4063,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (382,4063,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,2,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(0,3537118876014220),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (382,4063,3,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,3,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RRR : native3View.lookup (382,4063,4,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,4,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,4063,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR08LL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (382,4063,6,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,6,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (382,4063,7,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,7,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (382,4063,8,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,8,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (382,4063,9,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,9,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done) .done) .done))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,4063,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR09LL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR09LLL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (382,4063,10,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,10,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,9518938776799473),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (382,4063,11,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,11,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (382,4063,12,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4063,12,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,4063,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨17227810634516480,[6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1977383749597952,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17535067667009536,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18059087620060928,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15120591349386496,[1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨900414980319232,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1237238037037312,[0, 8, 3, 1, 6, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(130873398412526144,132641957850533254),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨17227810634516480,[6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1977383749597952,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17535067667009536,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18059087620060928,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15120591349386496,[1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨900414980319232,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1237238037037312,[0, 8, 3, 1, 6, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(4716158501352293,9432317002704587),(130873398412526144,132641957850533254),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(4716158501352293,9432317002704587),(130873398412526144,132641957850533254),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨17227810634516480,[6, 4, 7, 12, 0, 9, 8, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1977383749597952,[2, 3, 1, 6, 4, 7, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17535067667009536,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18059087620060928,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15120591349386496,[1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨900414980319232,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1237238037037312,[0, 8, 3, 1, 6, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(130873398412526144,132641957850533254),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (382,4067,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4067,0,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (382,4067,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR11LRL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11LRR : native3View.lookup (382,4069,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4069,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,4069,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,4069,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR13LLL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (382,4069,2,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4069,2,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (382,4069,3,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4069,3,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,4069,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (382,4069,4,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4069,4,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (382,4069,5,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4069,5,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,4069,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,4069,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B036
