import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B035
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR00L : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,4011,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨29017330031096064,[4, 7, 0, 8, 2, 3, 1]⟩,.terminal⟩,⟨⟨43040264006831872,[4, 7, 0, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9687242798473936),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,4011,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR02L : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨4168448196472064,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨760080360153344,[7, 0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨21043080000850432,[6, 4, 7, 0, 9, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22129918731275264,[3, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨23452182732669696,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨503884016507136,[3, 1, 11, 6, 4, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,4012,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,4023,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,8842797190035550),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR04LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,8842797190035550),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4079545190056917,4759469388399736),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨40177530372673024,[7, 0, 8, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30911482319390976,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨968581345863936,[7, 0, 9, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,8842797190035550),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4759469388399736,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR04LLR : native3View.lookup (382,4026,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4026,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,8842797190035550),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨40177530372673024,[7, 0, 8, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30911482319390976,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨968581345863936,[7, 0, 9, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(8842797190035550,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR04RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(8842797190035550,10611356628042660),(10878787173485113,11558711371827932),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(8842797190035550,10611356628042660),(11558711371827932,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10225422953944710),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨40177530372673024,[7, 0, 8, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30911482319390976,[7, 0, 8, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨968581345863936,[7, 0, 9, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,4026,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(10225422953944710,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(10225422953944710,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(10225422953944710,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(10225422953944710,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 7 .terminal)⟩] (.branch (0,1) .done (.branch (2,0) (.branch (2,1) (.branch (1,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done) .done) .done))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(10225422953944710,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,4028,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨22159319238379264,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19130003645383168,[6, 4, 7, 12, 0, 9, 8, 3, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨16738805624649728,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6854819681161728,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6018923916571392,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1155721931782656,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨22159319238379264,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19130003645383168,[6, 4, 7, 12, 0, 9, 8, 3, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨16738805624649728,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6854819681161728,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6018923916571392,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1155721931782656,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨22159319238379264,[8, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19130003645383168,[6, 4, 7, 12, 0, 9, 8, 3, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨16738805624649728,[7, 0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6854819681161728,[6, 4, 7, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6018923916571392,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1155721931782656,[4, 7, 0, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (382,4032,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4032,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (382,4032,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,4033,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR08L : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (382,4033,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4033,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (382,4033,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,4033,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,4033,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (382,4033,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4033,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (382,4033,2,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4033,2,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R11 : hybridView.lookup (382,4033,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR12L : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (382,4033,3,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4033,3,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,4033,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR13L : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 7]⟩,.terminal⟩] (.branch (2,0) (.branch (2,1) .done .done) .done)

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (382,4036,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,4036,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (382,4036,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(5439393586742556,8159090380113834),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,4036,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(0,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,4036,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B035
