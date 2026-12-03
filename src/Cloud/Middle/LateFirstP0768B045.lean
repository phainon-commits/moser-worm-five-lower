import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B045
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,-651786878806911)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (768,30211,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨49885937989435648,[6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4229466369414400,[6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17942189679077888,[6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨49885937989435648,[6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4229466369414400,[6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17942189679077888,[6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,30224,7,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨47551319194700032,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨7277945436086784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨13446674984259584,[0, 6, 2, 7, 1, 11, 12, 4]⟩,.terminal⟩,⟨⟨3781654422881536,[11, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (768,30237,21,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨51430405430014464,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨16099477464986624,[0, 6, 2, 7, 1, 11, 12, 4]⟩,.terminal⟩,⟨⟨4527711142926848,[11, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,30237,25,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨41184943618063360,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨30872650419864576,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,30243,20,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨2120118837381888,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨8327272896898304,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨48232529985276928,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13377672318370816,[0, 9, 6, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,30243,24,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-2794393496790)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨24092740097697280,[6, 2, 7, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨11383093334811392,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9501799802472704,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨27079960802946560,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,30243,25,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-72697465472984)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨16936407478728704,[11, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14469582602208768,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨40651603956990464,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,30243,27,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨23855089323369984,[11, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨9271447457067776,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9525890731238912,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨29405166526251264,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,30243,31,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨45298365807797760,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12670454138078464,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5819519315375104,[2, 1, 3, 4, 0, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8269254776676608,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9418152720738551,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨45298365807797760,[6, 2, 7, 1, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12670454138078464,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5819519315375104,[2, 1, 3, 4, 0, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8269254776676608,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (768,30244,30,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8110994458109310,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (768,30257,10,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR11L : Box := [(73100456770960552,73689976583629588),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR11LL : Box := [(73100456770960552,73689976583629588),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15978218661056262),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨39092625953751296,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨32964968084176640,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(73100456770960552,73689976583629588),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR11LRL : Box := [(73100456770960552,73689976583629588),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨39092625953751296,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨32964968084176640,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit

def boxR11LRR : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR11LRRL : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR11LRRLL : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15978218661056262),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR11LRRLLL : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15978218661056262),(-8072702332061615,-7803612254326228),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR11LRRLLLL : Box := [(73100456770960552,73395216677295070),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15978218661056262),(-8072702332061615,-7803612254326228),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR11LRRLLLLL : Box := [(73100456770960552,73395216677295070),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15978218661056262),(-8072702332061615,-7803612254326228),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-3399620991714099),(-4305441243766195,-3229080932824647)]

def ruleR11LRRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LRRLLLLL : EfficientHigh.check ruleR11LRRLLLLL boxR11LRRLLLLL = true := by decide +kernel

theorem areaR11LRRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRLLLLL boxR11LRRLLLLL).symm.trans geometryR11LRRLLLLL) hit

def boxR11LRRLLLLR : Box := [(73100456770960552,73395216677295070),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15978218661056262),(-8072702332061615,-7803612254326228),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11LRRLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR11LRRLLLLR : EfficientHigh.check ruleR11LRRLLLLR boxR11LRRLLLLR = true := by decide +kernel

theorem areaR11LRRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRLLLLR boxR11LRRLLLLR).symm.trans geometryR11LRRLLLLR) hit

theorem areaR11LRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRLLLL 7 hit with left | right
  · exact areaR11LRRLLLLL p w left
  · exact areaR11LRRLLLLR p w right

def boxR11LRRLLLR : Box := [(73395216677295070,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15978218661056262),(-8072702332061615,-7803612254326228),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11LRRLLLR : FullHigh.Rule := .corner [⟨⟨39092625953751296,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨32964968084176640,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11LRRLLLR : EfficientHigh.check ruleR11LRRLLLR boxR11LRRLLLR = true := by decide +kernel

theorem areaR11LRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRLLLR boxR11LRRLLLR).symm.trans geometryR11LRRLLLR) hit

theorem areaR11LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRLLL 0 hit with left | right
  · exact areaR11LRRLLLL p w left
  · exact areaR11LRRLLLR p w right

def boxR11LRRLLR : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-16318180760227671,-15978218661056262),(-7803612254326228,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11LRRLLR : FullHigh.Rule := .corner [⟨⟨39092625953751296,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨32964968084176640,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11LRRLLR : EfficientHigh.check ruleR11LRRLLR boxR11LRRLLR = true := by decide +kernel

theorem areaR11LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRLLR boxR11LRRLLR).symm.trans geometryR11LRRLLR) hit

theorem areaR11LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRLL 4 hit with left | right
  · exact areaR11LRRLLL p w left
  · exact areaR11LRRLLR p w right

def boxR11LRRLR : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(10611356628042660,12379916066049770),(-15978218661056262,-15638256561884852),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11LRRLR : FullHigh.Rule := .corner [⟨⟨39092625953751296,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨32964968084176640,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11LRRLR : EfficientHigh.check ruleR11LRRLR boxR11LRRLR = true := by decide +kernel

theorem areaR11LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRLR boxR11LRRLR).symm.trans geometryR11LRRLR) hit

theorem areaR11LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRL 3 hit with left | right
  · exact areaR11LRRLL p w left
  · exact areaR11LRRLR p w right

def boxR11LRRR : Box := [(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(12379916066049770,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR11LRRR : EfficientHigh.check ruleR11LRRR boxR11LRRR = true := by decide +kernel

theorem areaR11LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRR boxR11LRRR).symm.trans geometryR11LRRR) hit

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRR 2 hit with left | right
  · exact areaR11LRRL p w left
  · exact areaR11LRRR p w right

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73689976583629588,74279496396298625),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨39092625953751296,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨32964968084176640,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (768,30290,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12L : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-16318180760227671,-15978218661056262),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨51874057783414784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨20183536254513152,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12RL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12RLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-8072702332061615,-7803612254326228),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12RLLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,12379916066049770),(-16318180760227671,-15978218661056262),(-8072702332061615,-7803612254326228),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12RLLL : EfficientHigh.check ruleR12RLLL boxR12RLLL = true := by decide +kernel

theorem areaR12RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLLL boxR12RLLL).symm.trans geometryR12RLLL) hit

def boxR12RLLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(12379916066049770,14148475504056880),(-16318180760227671,-15978218661056262),(-8072702332061615,-7803612254326228),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12RLLR : EfficientHigh.check ruleR12RLLR boxR12RLLR = true := by decide +kernel

theorem areaR12RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLLR boxR12RLLR).symm.trans geometryR12RLLR) hit

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLL 2 hit with left | right
  · exact areaR12RLLL p w left
  · exact areaR12RLLR p w right

def boxR12RLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16318180760227671,-15978218661056262),(-7803612254326228,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨51874057783414784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨20183536254513152,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-15978218661056262,-15638256561884852),(-8072702332061615,-7534522176590841),(-15978218661056262,-15638256561884852),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨51874057783414784,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨20183536254513152,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (768,30291,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15978218661056262),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15978218661056262),(-8610882487532389,-8072702332061615),(-15638256561884852,-15298294462713442),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨19975872196667392,[0, 9, 6, 2, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨12555903404976128,[0, 9, 6, 2, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨39525818436284416,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15978218661056262),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346195509989891795),(3537118876014220,5305678314021330),(-16318180760227671,-15978218661056262),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit

def boxR13LRR : Box := [(71921417145622478,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15978218661056262),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13LRRL : Box := [(71921417145622478,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15978218661056262),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873)]

def ruleR13LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13LRRL : EfficientHigh.check ruleR13LRRL boxR13LRRL = true := by decide +kernel

theorem areaR13LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRRL boxR13LRRL).symm.trans geometryR13LRRL) hit

def boxR13LRRR : Box := [(71921417145622478,73100456770960552),(346195509989891795,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15978218661056262),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098)]

def ruleR13LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13LRRR : EfficientHigh.check ruleR13LRRR boxR13LRRR = true := by decide +kernel

theorem areaR13LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRRR boxR13LRRR).symm.trans geometryR13LRRR) hit

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRR 8 hit with left | right
  · exact areaR13LRRL p w left
  · exact areaR13LRRR p w right

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15978218661056262,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15978218661056262,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-15298294462713442),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨19975872196667392,[0, 9, 6, 2, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨12555903404976128,[0, 9, 6, 2, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨39525818436284416,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15978218661056262,-15638256561884852),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15978218661056262,-15808237611470557),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR13RRLL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15978218661056262,-15808237611470557),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873)]

def ruleR13RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLL : EfficientHigh.check ruleR13RRLL boxR13RRLL = true := by decide +kernel

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLL boxR13RRLL).symm.trans geometryR13RRLL) hit

def boxR13RRLR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15978218661056262,-15808237611470557),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098)]

def boxR13RRLRL : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15978218661056262,-15808237611470557),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9619970279040092),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098)]

def ruleR13RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLRL : EfficientHigh.check ruleR13RRLRL boxR13RRLRL = true := by decide +kernel

theorem areaR13RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRL boxR13RRLRL).symm.trans geometryR13RRLRL) hit

def boxR13RRLRR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15978218661056262,-15808237611470557),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9619970279040092,-9552697759606245),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098)]

def ruleR13RRLRR : FullHigh.Rule := .corner [⟨⟨12784541833401600,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨20059090212503552,[0, 9, 6, 2, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨39213961992022784,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLRR : EfficientHigh.check ruleR13RRLRR boxR13RRLRR = true := by decide +kernel

theorem areaR13RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLRR boxR13RRLRR).symm.trans geometryR13RRLRR) hit

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRLR 6 hit with left | right
  · exact areaR13RRLRL p w left
  · exact areaR13RRLRR p w right

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 8 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-15808237611470557,-15638256561884852),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨19975872196667392,[0, 9, 6, 2, 1, 8, 5, 4]⟩,.terminal⟩,⟨⟨13384067640733184,[0, 9, 6, 2, 10, 1, 5, 4]⟩,.terminal⟩,⟨⟨38697654200527360,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (768,30299,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15638256561884852,-15298294462713442),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,0) (.branch (0,1) .done .done) .done) .done)))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-15298294462713442,-14958332363542032),(-9687242798473938,-9552697759606245),(-4759469388399738,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (768,30299,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-8072702332061615,-7803612254326228),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨3002435053031168,[9, 6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨9842611357569280,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨36979543553113856,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨22233004074213632,[9, 6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-7803612254326228,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,73100456770960552),(345753370130390018,346195509989891795),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR15RLLL : Box := [(70742377520284405,73100456770960552),(345753370130390018,346195509989891795),(7074237752028440,8842797190035550),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR15RLLLL : Box := [(70742377520284405,73100456770960552),(345753370130390018,345974440060140906),(7074237752028440,8842797190035550),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def boxR15RLLLLL : Box := [(70742377520284405,71921417145622478),(345753370130390018,345974440060140906),(7074237752028440,8842797190035550),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR15RLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15RLLLLL : EfficientHigh.check ruleR15RLLLLL boxR15RLLLLL = true := by decide +kernel

theorem areaR15RLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLLL boxR15RLLLLL).symm.trans geometryR15RLLLLL) hit

def boxR15RLLLLR : Box := [(71921417145622478,73100456770960552),(345753370130390018,345974440060140906),(7074237752028440,8842797190035550),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR15RLLLLR : FullHigh.Rule := .corner [⟨⟨18690731217736704,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18346916467527168,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨7412095722632192,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨27607850630031872,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR15RLLLLR : EfficientHigh.check ruleR15RLLLLR boxR15RLLLLR = true := by decide +kernel

theorem areaR15RLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLLR boxR15RLLLLR).symm.trans geometryR15RLLLLR) hit

theorem areaR15RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLLL 0 hit with left | right
  · exact areaR15RLLLLL p w left
  · exact areaR15RLLLLR p w right

def boxR15RLLLR : Box := [(70742377520284405,73100456770960552),(345974440060140906,346195509989891795),(7074237752028440,8842797190035550),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR15RLLLR : FullHigh.Rule := .corner [⟨⟨18690731217736704,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18346916467527168,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨7412095722632192,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨27607850630031872,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15RLLLR : EfficientHigh.check ruleR15RLLLR boxR15RLLLR = true := by decide +kernel

theorem areaR15RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLLR boxR15RLLLR).symm.trans geometryR15RLLLR) hit

theorem areaR15RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLLL 1 hit with left | right
  · exact areaR15RLLLL p w left
  · exact areaR15RLLLR p w right

def boxR15RLLR : Box := [(70742377520284405,73100456770960552),(345753370130390018,346195509989891795),(8842797190035550,10611356628042660),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR15RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR15RLLR : EfficientHigh.check ruleR15RLLR boxR15RLLR = true := by decide +kernel

theorem areaR15RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLR boxR15RLLR).symm.trans geometryR15RLLR) hit

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLL 2 hit with left | right
  · exact areaR15RLLL p w left
  · exact areaR15RLLR p w right

def boxR15RLR : Box := [(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-7803612254326228,-7669067215458535),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨18690731217736704,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18346916467527168,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨7412095722632192,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨27607850630031872,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-7669067215458535,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨18690731217736704,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨18346916467527168,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨7412095722632192,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨27607850630031872,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (768,30301,13,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B045
