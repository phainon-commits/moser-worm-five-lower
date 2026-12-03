import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,1076360310941548)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(0,2719696793371278),(8610882487532388,10763603109415485),(0,1359848396685639),(0,1076360310941548)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,1076360310941548)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,3318,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR01L : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR01LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,3490,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR02L : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR02LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,129104838974519034),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR02LRL : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(7074237752028440,9432317002704587),(129104838974519034,130873398412526144),(12379916066049770,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨61230622652940288,[11, 4, 12, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨10826971384987648,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,3490,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR03L : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,3490,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,10763603109415485),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR04L : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR04LL : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR04LLL : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(7074237752028440,9432317002704587),(130873398412526144,132641957850533254),(12379916066049770,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨61230622652940288,[11, 4, 12, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨10826971384987648,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def boxR04LRL : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(7074237752028440,9432317002704587),(132641957850533254,134410517288540364),(12379916066049770,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(8610882487532388,9687242798473936),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨61230622652940288,[11, 4, 12, 0, 9, 2, 1]⟩,.terminal⟩,⟨⟨10826971384987648,[4, 0, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(9518938776799473,10878787173485113),(7534522176590839,8610882487532388),(6799241983428195,8159090380113834),(9687242798473936,10763603109415485),(0,1359848396685639),(3229080932824645,3767261088295419)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,3490,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(0,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(0,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨61722289531636992,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨693242381408768,[4, 0, 2, 10, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6709849974117632,[2, 10, 1, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2932212150764544,[8, 10, 11, 6, 4, 7, 0]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,3505,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR06L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR06LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR06LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (382,3637,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (382,3637,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 7 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨3146279395520512,[7, 0, 8, 5, 3, 1, 4]⟩,.terminal⟩,⟨⟨9008472108357888,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨59902842534049536,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR06RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR06RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (382,3637,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

theorem exactR06RLR : native3View.lookup (382,3637,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨3146279395520512,[7, 0, 8, 5, 3, 1, 4]⟩,.terminal⟩,⟨⟨9008472108357888,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨59902842534049536,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,3637,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR07LLL : native3View.lookup (382,3637,4,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,4,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07LLR : native3View.lookup (382,3637,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨3146279395520512,[7, 0, 8, 5, 3, 1, 4]⟩,.terminal⟩,⟨⟨9008472108357888,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨59902842534049536,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (382,3637,6,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,6,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (382,3637,7,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,7,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨3146279395520512,[7, 0, 8, 5, 3, 1, 4]⟩,.terminal⟩,⟨⟨9008472108357888,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨59902842534049536,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,3637,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR08L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR08LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(0,2152720621883097)]

theorem exactR08LLL : native3View.lookup (382,3637,9,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,9,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨3146279395520512,[7, 0, 8, 5, 3, 1, 4]⟩,.terminal⟩,⟨⟨9008472108357888,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨59902842534049536,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 11, 4, 7]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,3637,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR09LLL : native3View.lookup (382,3637,10,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,10,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09LLR : native3View.lookup (382,3637,11,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3637,11,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨3146279395520512,[7, 0, 8, 5, 3, 1, 4]⟩,.terminal⟩,⟨⟨9008472108357888,[4, 7, 0, 8, 3, 1]⟩,.terminal⟩,⟨⟨59902842534049536,[7, 0, 8, 2, 5, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,3637,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR10L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR10LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR10LLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (382,3640,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR10LRL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (382,3640,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LRR : native3View.lookup (382,3640,2,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,2,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,3640,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR11LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR11LRL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (382,3640,3,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,3,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR11LRR : native3View.lookup (382,3640,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,4,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(10878787173485113,12238635570170752),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(12238635570170752,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (382,3640,5,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,5,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (382,3640,6,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,6,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (382,3640,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR12LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR12LRL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,9518938776799473),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (382,3640,7,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,7,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(9518938776799473,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (382,3640,8,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,8,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,3640,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,3537118876014220),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LRL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,9518938776799473),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (382,3640,9,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,9,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(9518938776799473,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR13LRR : native3View.lookup (382,3640,10,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,10,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(0,7074237752028440),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 9 true (.side 3 true) (.cut 3 7 true (.side 11 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,3640,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR14LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR14LLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LLL : native3View.lookup (382,3640,11,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,11,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR14LLR : native3View.lookup (382,3640,12,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,12,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (382,3640,13,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,13,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (382,3640,14,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,14,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(5439393586742556,8159090380113834),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (382,3640,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR15L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR15LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def boxR15LLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,9518938776799473),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (382,3640,15,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,15,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(9518938776799473,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (382,3640,16,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,3640,16,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(10878787173485113,13598483966856391),(7534522176590839,8072702332061613),(8159090380113834,10878787173485113),(9149062643003162,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,3640,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B013
