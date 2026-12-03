import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B022
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨1046385962732544,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14842582962392832,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38915127841433600,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17253497271368960,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,817,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-8610882487532389,-6458161865649292)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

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

theorem source_R01 : hybridView.lookup (848,820,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (848,820,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (848,820,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02RLL : native3View.lookup (848,820,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (848,820,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (848,820,4,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,4,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02RRR : native3View.lookup (848,820,5,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,5,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,820,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (848,820,6,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,6,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (848,820,7,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,7,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (848,820,8,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,820,8,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,820,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(0,679924198342819),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,820,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨49315532779089408,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12307593463301888,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5518497647258368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4915970148278272,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨49315532779089408,[8, 5, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12307593463301888,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5518497647258368,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4915970148278272,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,821,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (848,824,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,824,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨23812858409613056,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17184842379389952,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16055116728061952,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15004776520862976,[7, 1, 11, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,824,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LRL : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR07LRL : native3View.lookup (848,824,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,824,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨23812858409613056,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17184842379389952,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16055116728061952,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15004776520862976,[7, 1, 11, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,824,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨23812858409613056,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17184842379389952,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16055116728061952,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15004776520862976,[7, 1, 11, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨23812858409613056,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17184842379389952,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16055116728061952,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15004776520862976,[7, 1, 11, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (1,1) .done .done))) .done))))

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(68384298269608258,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨23812858409613056,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17184842379389952,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16055116728061952,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15004776520862976,[7, 1, 11, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,3) .done .done))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,824,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (848,826,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,826,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (848,826,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,826,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨1659798438514432,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15082516766105088,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16958369899096064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38356908934212352,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨1659798438514432,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15082516766105088,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16958369899096064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38356908934212352,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,826,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨1659798438514432,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15082516766105088,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16958369899096064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38356908934212352,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨1659798438514432,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15082516766105088,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16958369899096064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38356908934212352,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,826,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨1046385962732544,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14842582962392832,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38915127841433600,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17253497271368960,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,829,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (848,829,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,829,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,73100456770960552),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨1046385962732544,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14842582962392832,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38915127841433600,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17253497271368960,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,829,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (848,831,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,831,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨1659798438514432,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15082516766105088,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16958369899096064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38356908934212352,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done)

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨1659798438514432,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15082516766105088,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16958369899096064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38356908934212352,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨1659798438514432,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15082516766105088,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16958369899096064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38356908934212352,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,831,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (848,832,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (848,832,1,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,1,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (848,832,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,2,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (848,832,3,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,3,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (848,832,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (848,832,5,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,5,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (848,832,6,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,6,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (848,832,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (848,832,7,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,7,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (848,832,8,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,832,8,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR15RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 5 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (848,832,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B022
