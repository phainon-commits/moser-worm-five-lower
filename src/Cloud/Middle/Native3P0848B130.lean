import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B130
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (848,3639,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3639,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (848,3639,3,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3639,3,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (848,3639,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3639,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] (.branch (2,0) (.branch (2,3) .done .done) .done)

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

theorem source_R00 : hybridView.lookup (848,3639,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨11305268639306240,[2, 1, 3, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1255882329596416,[2, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5984234755423744,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18884981781834752,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16431026460457984,[2, 1, 11, 3, 4, 5, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18196200071308800,[3, 5, 0, 9, 6, 2, 10, 1]⟩,(.rotate 1 .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,3642,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,0)]

def boxR02RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR02RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (848,3642,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨11305268639306240,[2, 1, 3, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1255882329596416,[2, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5984234755423744,[6, 2, 7, 10, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18884981781834752,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16431026460457984,[2, 1, 11, 3, 4, 5, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18196200071308800,[3, 5, 0, 9, 6, 2, 10, 1]⟩,(.rotate 1 .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (848,3642,0,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3642,0,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (848,3642,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,3643,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR05RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (848,3643,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (0,1) .done .done) .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,3643,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR07LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07LLL : native3View.lookup (848,3643,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3643,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR07LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR07LRL : native3View.lookup (848,3643,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3643,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,3643,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (848,3645,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3645,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,3645,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,3645,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) (.branch (0,0) (.branch (2,0) .done .done) .done) .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (848,3645,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3645,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (848,3645,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR11LLL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (848,3645,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3645,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11LRL : native3View.lookup (848,3645,3,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3645,3,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,3645,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done)) .done) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,3645,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR13LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (848,3647,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3647,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (848,3647,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3647,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (848,3647,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR14LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (848,3647,2,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3647,2,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (848,3647,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3647,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14LRL : native3View.lookup (848,3647,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3647,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14LRR : native3View.lookup (848,3647,5,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3647,5,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (848,3647,6,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3647,6,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (848,3647,7,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3647,7,0),boxR14RRR,exactR14RRR,hit⟩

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

theorem source_R14 : hybridView.lookup (848,3647,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (848,3649,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3649,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (848,3649,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3649,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (848,3649,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3649,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (848,3649,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3649,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (848,3649,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3649,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR15RRR : native3View.lookup (848,3649,5,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,3649,5,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (848,3649,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B130
