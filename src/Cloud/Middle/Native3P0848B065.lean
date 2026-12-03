import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B065
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨28069870191665920,[2, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨20003152973560576,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨5167387492440064,[6, 2, 10, 1, 3, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17608016670121984,[6, 2, 10, 1, 3, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1209166710139392,[2, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (1,3) (.branch (0,1) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done) .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨28069870191665920,[2, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨20003152973560576,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨5167387492440064,[6, 2, 10, 1, 3, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17608016670121984,[6, 2, 10, 1, 3, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1209166710139392,[2, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,1826,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR01LLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (848,1831,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1831,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (848,1831,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1831,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (2,0) .done .done) .done) .done)))) .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (848,1831,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1831,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,1831,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(14148475504056880,28296951008113761),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(14148475504056880,21222713256085320),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(21222713256085320,28296951008113761),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,1831,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(0,3537118876014220),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (848,1835,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1835,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (848,1835,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1835,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,1835,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (848,1835,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1835,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (848,1835,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1835,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,1835,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR05L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR05LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) .done .done)))

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR05RL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR05RLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR05RLL : native3View.lookup (848,1865,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1865,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR05RLR : native3View.lookup (848,1865,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1865,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR05RRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR05RRL : native3View.lookup (848,1865,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1865,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR05RRR : native3View.lookup (848,1865,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1865,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (848,1865,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR06RL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR06RLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR06RRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(6799241983428195,8159090380113834),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,1865,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR07LLL : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR07LLL : native3View.lookup (848,1879,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1879,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR07LRL : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR07LRL : native3View.lookup (848,1879,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1879,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RLL : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR07RLL : native3View.lookup (848,1879,2,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1879,2,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR07RLR : native3View.lookup (848,1879,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1879,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR07RRL : native3View.lookup (848,1879,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1879,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR07RRR : native3View.lookup (848,1879,5,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1879,5,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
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

theorem source_R07 : hybridView.lookup (848,1879,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,1879,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR09RLL : native3View.lookup (848,1882,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1882,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR09RLR : native3View.lookup (848,1882,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1882,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR09RRL : native3View.lookup (848,1882,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1882,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR09RRR : native3View.lookup (848,1882,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1882,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (848,1882,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR10LLL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR10LLL : native3View.lookup (848,1889,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1889,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]

theorem exactR10LLR : native3View.lookup (848,1889,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1889,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RLL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR10RLL : native3View.lookup (848,1889,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1889,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR10RLR : native3View.lookup (848,1889,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1889,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR10RRL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR10RRL : native3View.lookup (848,1889,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1889,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR10RRR : native3View.lookup (848,1889,5,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1889,5,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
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

theorem source_R10 : hybridView.lookup (848,1889,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)))) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def boxR11RL : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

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

theorem source_R11 : hybridView.lookup (848,1889,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (0,3) .done .done) .done)) .done))

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR12LRL : native3View.lookup (848,1890,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1890,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR12RLL : native3View.lookup (848,1890,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1890,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR12RLR : native3View.lookup (848,1890,2,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1890,2,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR12RRL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR12RRL : native3View.lookup (848,1890,3,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1890,3,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (848,1890,4,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1890,4,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (848,1890,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(21222713256085320,28296951008113761),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR13RLL : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR13RLL : native3View.lookup (848,1890,6,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1890,6,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,21222713256085320),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR13RLR : native3View.lookup (848,1890,7,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1890,7,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(21222713256085320,28296951008113761),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (848,1890,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 11, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(14148475504056880,28296951008113761),(5439393586742556,6799241983428195),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,1890,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

theorem exactR15LRL : native3View.lookup (848,1893,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1893,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR15RLL : native3View.lookup (848,1893,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1893,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR15RLR : native3View.lookup (848,1893,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1893,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR15RRL : native3View.lookup (848,1893,3,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1893,3,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR15RRR : native3View.lookup (848,1893,4,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,1893,4,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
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

theorem source_R15 : hybridView.lookup (848,1893,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B065
