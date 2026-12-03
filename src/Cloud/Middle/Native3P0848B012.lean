import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B012
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨1325070104854016,[3, 4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16827505222123520,[9, 6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨32704033565540352,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨903245134231040,[6, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16962410647584256,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3335329363594752,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (848,516,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,516,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨1325070104854016,[3, 4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16827505222123520,[9, 6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨32704033565540352,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨903245134231040,[6, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16962410647584256,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3335329363594752,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (848,516,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨1325070104854016,[3, 4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16827505222123520,[9, 6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨32704033565540352,[9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨903245134231040,[6, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16962410647584256,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3335329363594752,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,516,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(0,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(0,3537118876014220),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (848,522,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,522,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,522,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (848,522,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,522,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (848,522,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR04LRL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨68351451229767424,[8, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3706142808160512,[6, 2, 7, 10, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (848,523,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,523,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR04RRL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,5305678314021330),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨68351451229767424,[8, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3706142808160512,[6, 2, 7, 10, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (848,523,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,523,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,523,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR05LLL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR05LLL : native3View.lookup (848,524,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,524,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(8842797190035550,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR05LRL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05LRL : native3View.lookup (848,524,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,524,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(8842797190035550,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR05LRR : native3View.lookup (848,524,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,524,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR05RLL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(8842797190035550,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,8842797190035550),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (848,524,3,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,524,3,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(8842797190035550,10611356628042660),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (848,524,4,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,524,4,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,524,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR06LRL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨35250045128859136,[2, 1, 3, 8, 5, 12, 0, 9, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨28864863416284416,[6, 2, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨7942685492784384,[2, 1, 11, 8, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (848,525,0,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,525,0,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,525,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨30103822247073280,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨41953771790854656,[2, 1, 11, 3, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,3) (.branch (1,1) (.branch (0,0) (.branch (1,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done) .done) .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,526,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (848,527,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,527,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,527,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,527,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (848,527,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,527,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-10763603109415486,-10225422953944712),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,527,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨34002972501236224,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3636148709150464,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨49380113133568,[8, 4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨34369092714407680,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,528,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨34002972501236224,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3636148709150464,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨49380113133568,[8, 4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨34369092714407680,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,528,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13L : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨34002972501236224,[2, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3636148709150464,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨49380113133568,[8, 4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨34369092714407680,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,528,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (848,532,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,532,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,532,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (848,532,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,532,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(0,1359848396685639),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,532,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B012
