import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B559
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (768,30452,6,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30452,6,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (768,30452,7,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30452,7,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,30452,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def boxR01LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 10, 1, 8]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def boxR01LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

theorem exactR01LRR : native3View.lookup (768,30459,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done .done))) .done) .done)))

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def boxR01RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

theorem exactR01RRL : native3View.lookup (768,30459,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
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

theorem source_R01 : hybridView.lookup (768,30459,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (768,30459,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (768,30459,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (768,30459,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,30459,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (768,30459,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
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

theorem source_R02 : hybridView.lookup (768,30459,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (768,30459,7,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,7,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (768,30459,8,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,8,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR03RLR : native3View.lookup (768,30459,9,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,9,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

theorem source_R03 : hybridView.lookup (768,30459,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR04LLL : native3View.lookup (768,30459,10,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,10,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR04LLR : native3View.lookup (768,30459,11,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,11,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (768,30459,12,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,12,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (768,30459,13,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,13,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR04RLR : native3View.lookup (768,30459,14,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,14,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR04RRR : native3View.lookup (768,30459,15,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30459,15,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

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

theorem source_R04 : hybridView.lookup (768,30459,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨24215722586396416,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18017773144906752,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2399478512461056,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15182863173369856,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12241756620793856,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR05LLR : native3View.lookup (768,30464,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30464,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨24215722586396416,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18017773144906752,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2399478512461056,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15182863173369856,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12241756620793856,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨24215722586396416,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18017773144906752,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2399478512461056,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15182863173369856,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12241756620793856,[7, 1, 3, 5, 4, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (0,0) .done (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done))) .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,30464,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨40315918891347456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨355401429924096,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17156550819162368,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1633428561225728,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10274762161540352,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2321532174727936,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR06LLR : native3View.lookup (768,30465,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30465,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨40315918891347456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨355401429924096,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17156550819162368,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1633428561225728,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10274762161540352,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2321532174727936,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨40315918891347456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨355401429924096,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17156550819162368,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1633428561225728,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10274762161540352,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2321532174727936,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR06RLR : native3View.lookup (768,30465,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30465,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨40315918891347456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨355401429924096,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17156550819162368,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1633428561225728,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10274762161540352,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2321532174727936,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,30465,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨40315918891347456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨355401429924096,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17156550819162368,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1633428561225728,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10274762161540352,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2321532174727936,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR07LLR : native3View.lookup (768,30465,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30465,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨40315918891347456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨355401429924096,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17156550819162368,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1633428561225728,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10274762161540352,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2321532174727936,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨40315918891347456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨355401429924096,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17156550819162368,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1633428561225728,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10274762161540352,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2321532174727936,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (768,30465,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30465,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨40315918891347456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨355401429924096,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17156550819162368,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨1633428561225728,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10274762161540352,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2321532174727936,[2, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,30465,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def boxR08RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

theorem exactR08RLL : native3View.lookup (768,30468,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

theorem exactR08RLR : native3View.lookup (768,30468,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def boxR08RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

theorem exactR08RRL : native3View.lookup (768,30468,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

theorem exactR08RRR : native3View.lookup (768,30468,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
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

theorem source_R08 : hybridView.lookup (768,30468,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (768,30468,4,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,4,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (768,30468,5,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,5,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (768,30468,6,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,6,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (768,30468,7,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,7,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (768,30468,8,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,8,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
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

theorem source_R09 : hybridView.lookup (768,30468,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)))

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR10LLR : native3View.lookup (768,30468,9,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,9,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (768,30468,10,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,10,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (768,30468,11,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,11,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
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

theorem source_R10 : hybridView.lookup (768,30468,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (768,30468,12,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,12,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (768,30468,13,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30468,13,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,30468,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR12RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def boxR12RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

theorem exactR12RLL : native3View.lookup (768,30471,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

theorem exactR12RLR : native3View.lookup (768,30471,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def boxR12RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

theorem exactR12RRL : native3View.lookup (768,30471,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

theorem exactR12RRR : native3View.lookup (768,30471,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,30471,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (768,30471,4,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,4,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,30471,5,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,5,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,30471,6,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,6,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,30471,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR14LLR : native3View.lookup (768,30471,7,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,7,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (768,30471,8,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,8,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (768,30471,9,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,9,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (768,30471,10,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,10,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 5 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (768,30471,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (768,30471,11,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,11,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (768,30471,12,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,12,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (768,30471,13,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,13,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (768,30471,14,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,14,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,30471,15,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30471,15,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (768,30471,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B559
