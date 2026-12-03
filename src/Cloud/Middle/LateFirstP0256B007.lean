import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0256B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-11789080670903092,-8610882487532389),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 2, 5, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (256,12550,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-11530476053964134,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 8, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (256,12550,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,67205258644270184),(154748950825622130,155633230544625685),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-8610882487532389,-7774611594741752),(-18357953355256130,-17678029156913310),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-3266910449118617)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (256,12720,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,70742377520284405),(153864671106618575,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-6663174367598480),(-18017991256084720,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,-2719696793371279),(-7518236439762328,-4305441243766195)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (256,12732,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,71921417145622478),(153864671106618575,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16833538834514751),(-11301783264886261,-10763603109415486),(-16488161809813376,-16318180760227671),(-16140237414054769,-15069044353181680),(-2719696793371279,-1359848396685640),(-6047636061472349,-4305441243766195)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (256,12753,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,67205258644270184),(157401789982632795,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-13185413809033971,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15607224508652455),(-4540555085048788,-2719696793371279),(-6304816820353118,-4305441243766195)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 11, 6, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (256,12769,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16658142859399081,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16658142859399081,-16488161809813376),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨9263241860801280,[6, 4, 7, 8, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1125940625116928,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨21048666609763840,[6, 4, 7, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40619744942245888,[7, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16488161809813376,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16488161809813376,-16318180760227671),(-16145404664123229,-15607224508652455),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨9263241860801280,[6, 4, 7, 8, 2, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1125940625116928,[4, 8, 1, 6]⟩,.terminal⟩,⟨⟨21048666609763840,[6, 4, 7, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨40619744942245888,[7, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(66026219018932111,70742377520284405),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-16488161809813376,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (256,12777,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07LLLL : Box := [(66026219018932111,68384298269608258),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07LLLLL : Box := [(66026219018932111,68384298269608258),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11969261045082901),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 6, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LLLLL : EfficientHigh.check ruleR07LLLLL boxR07LLLLL = true := by decide +kernel

theorem areaR07LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLL boxR07LLLLL).symm.trans geometryR07LLLLL) hit

def boxR07LLLLR : Box := [(66026219018932111,68384298269608258),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-11969261045082901,-11022198358867218),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07LLLLR : EfficientHigh.check ruleR07LLLLR boxR07LLLLR = true := by decide +kernel

theorem areaR07LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLLR boxR07LLLLR).symm.trans geometryR07LLLLR) hit

theorem areaR07LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLLL 4 hit with left | right
  · exact areaR07LLLLL p w left
  · exact areaR07LLLLR p w right

def boxR07LLLR : Box := [(68384298269608258,70742377520284405),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 0]⟩,.terminal⟩] .done

theorem geometryR07LLLR : EfficientHigh.check ruleR07LLLR boxR07LLLR = true := by decide +kernel

theorem areaR07LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLLR boxR07LLLR).symm.trans geometryR07LLLR) hit

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLL 0 hit with left | right
  · exact areaR07LLLL p w left
  · exact areaR07LLLR p w right

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(159612489280141682,160054629139643460),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 1, 6, 0]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16658142859399081,-16488161809813376),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 1, 6, 0]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(159170349420639905,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(159170349420639905,160054629139643460),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07RLL : Box := [(66026219018932111,70742377520284405),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07RLLL : Box := [(66026219018932111,68384298269608258),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07RLLLL : Box := [(66026219018932111,68384298269608258),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11969261045082901),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07RLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 6, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RLLLL : EfficientHigh.check ruleR07RLLLL boxR07RLLLL = true := by decide +kernel

theorem areaR07RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLLLL boxR07RLLLL).symm.trans geometryR07RLLLL) hit

def boxR07RLLLR : Box := [(66026219018932111,68384298269608258),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-11969261045082901,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07RLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07RLLLR : EfficientHigh.check ruleR07RLLLR boxR07RLLLR = true := by decide +kernel

theorem areaR07RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLLLR boxR07RLLLR).symm.trans geometryR07RLLLR) hit

theorem areaR07RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLLL 4 hit with left | right
  · exact areaR07RLLLL p w left
  · exact areaR07RLLLR p w right

def boxR07RLLR : Box := [(68384298269608258,70742377520284405),(159170349420639905,159612489280141682),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 6, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RLLR : EfficientHigh.check ruleR07RLLR boxR07RLLR = true := by decide +kernel

theorem areaR07RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLLR boxR07RLLR).symm.trans geometryR07RLLR) hit

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLL 0 hit with left | right
  · exact areaR07RLLL p w left
  · exact areaR07RLLR p w right

def boxR07RLR : Box := [(66026219018932111,70742377520284405),(159612489280141682,160054629139643460),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07RLRL : Box := [(66026219018932111,68384298269608258),(159612489280141682,160054629139643460),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def boxR07RLRLL : Box := [(66026219018932111,68384298269608258),(159612489280141682,160054629139643460),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11969261045082901),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 6, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRLL : EfficientHigh.check ruleR07RLRLL boxR07RLRLL = true := by decide +kernel

theorem areaR07RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRLL boxR07RLRLL).symm.trans geometryR07RLRLL) hit

def boxR07RLRLR : Box := [(66026219018932111,68384298269608258),(159612489280141682,160054629139643460),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-11969261045082901,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR07RLRLR : EfficientHigh.check ruleR07RLRLR boxR07RLRLR = true := by decide +kernel

theorem areaR07RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRLR boxR07RLRLR).symm.trans geometryR07RLRLR) hit

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLRL 4 hit with left | right
  · exact areaR07RLRLL p w left
  · exact areaR07RLRLR p w right

def boxR07RLRR : Box := [(68384298269608258,70742377520284405),(159612489280141682,160054629139643460),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 6, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRR : EfficientHigh.check ruleR07RLRR boxR07RLRR = true := by decide +kernel

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRR boxR07RLRR).symm.trans geometryR07RLRR) hit

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 0 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-11022198358867218),(-16488161809813376,-16318180760227671),(-16366056546282410,-16145404664123229),(-4127048258206496,-3060194505646371),(-4802235840677225,-4305441243766195)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 1, 6, 0]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (256,12779,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16998104958570491,-16318180760227671),(-16505649399756446,-16145404664123229),(-5282205709956340,-2873328267603753),(-4279517803735110,-3153166095777867)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16998104958570491,-16318180760227671),(-16505649399756446,-16325527031939838),(-5282205709956340,-2873328267603753),(-4279517803735110,-3153166095777867)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨51449358174460928,[7, 8, 5, 1, 0]⟩,.terminal⟩,⟨⟨20608235863467008,[7, 8, 1, 6, 0]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16998104958570491,-16318180760227671),(-16325527031939838,-16145404664123229),(-5282205709956340,-2873328267603753),(-4279517803735110,-3153166095777867)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16998104958570491,-16658142859399081),(-16325527031939838,-16145404664123229),(-5282205709956340,-2873328267603753),(-4279517803735110,-3153166095777867)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨51449358174460928,[7, 8, 5, 1, 0]⟩,.terminal⟩,⟨⟨20608235863467008,[7, 8, 1, 6, 0]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16658142859399081,-16318180760227671),(-16325527031939838,-16145404664123229),(-5282205709956340,-2873328267603753),(-4279517803735110,-3153166095777867)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16658142859399081,-16488161809813376),(-16325527031939838,-16145404664123229),(-5282205709956340,-2873328267603753),(-4279517803735110,-3153166095777867)]

def boxR08RRLL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16658142859399081,-16488161809813376),(-16325527031939838,-16145404664123229),(-5282205709956340,-4077766988780047),(-4279517803735110,-3153166095777867)]

def ruleR08RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 12, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLL : EfficientHigh.check ruleR08RRLL boxR08RRLL = true := by decide +kernel

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLL boxR08RRLL).symm.trans geometryR08RRLL) hit

def boxR08RRLR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16658142859399081,-16488161809813376),(-16325527031939838,-16145404664123229),(-4077766988780047,-2873328267603753),(-4279517803735110,-3153166095777867)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 10, 1, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 7 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16488161809813376,-16318180760227671),(-16325527031939838,-16145404664123229),(-5282205709956340,-2873328267603753),(-4279517803735110,-3153166095777867)]

def boxR08RRRL : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16488161809813376,-16318180760227671),(-16325527031939838,-16145404664123229),(-5282205709956340,-4077766988780047),(-4279517803735110,-3153166095777867)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 12, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(70742377520284405,75458536021636699),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(-21419183238456833,-19037877553598949),(-12646094783289426,-10763603109415486),(-16488161809813376,-16318180760227671),(-16325527031939838,-16145404664123229),(-4077766988780047,-2873328267603753),(-4279517803735110,-3153166095777867)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 10, 1, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 7 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (256,12779,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(160054629139643460,160938908858647015),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-12900917817693274,-10763603109415486),(-16998104958570491,-16318180760227671),(-15607224508652455,-15069044353181680),(-4710846635310802,-2719696793371279),(-4305441243766195,-3091394723288853)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (256,12787,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (256,12793,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16998104958570491,-16658142859399081),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨5984949320972032,[5, 1, 6, 4, 0, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42186156864016640,[5, 1, 6, 4, 7, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22870111714315520,[6, 4, 7, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1016376138623744,[0, 7, 8, 1, 6, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16658142859399081,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def boxR11RL : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16658142859399081,-16318180760227671),(-16145404664123229,-15607224508652455),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨5984949320972032,[5, 1, 6, 4, 0, 7, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42186156864016640,[5, 1, 6, 4, 7, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22870111714315520,[6, 4, 7, 8, 2, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1016376138623744,[0, 7, 8, 1, 6, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-8610882487532389),(-16658142859399081,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def boxR11RRL : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-16658142859399081,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def boxR11RRLL : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-16658142859399081,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def ruleR11RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 5, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR11RRLL : EfficientHigh.check ruleR11RRLL boxR11RRLL = true := by decide +kernel

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLL boxR11RRLL).symm.trans geometryR11RRLL) hit

def boxR11RRLR : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9687242798473938),(-16658142859399081,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def ruleR11RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 1, 11, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLR : EfficientHigh.check ruleR11RRLR boxR11RRLR = true := by decide +kernel

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLR boxR11RRLR).symm.trans geometryR11RRLR) hit

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 2 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16658142859399081,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def boxR11RRRL : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16658142859399081,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 5, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16658142859399081,-16318180760227671),(-15607224508652455,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,-976155579520525)]

def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 5, 1, 11, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := by decide +kernel

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 2 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (256,12793,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(159170349420639905,162707468296654125),(0,7074237752028440),(-20397725950284588,-19037877553598949),(-10763603109415486,-9508715785789328),(-16998104958570491,-16318180760227671),(-15890111814206254,-15069044353181680),(-2719696793371279,0),(-3738071277526596,-2152720621883098)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (256,12793,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-11763500225019628,-10763603109415486),(-13598483966856393,-12238635570170754),(-14170502728775347,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-1098562696816514)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (256,12874,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-17221764975064777,-13371683049909983),(-5439393586742557,-2719696793371279),(-2152720621883098,-215329708263540)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(7074237752028440,8842797190035550),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-17221764975064777,-13371683049909983),(-5439393586742557,-2719696793371279),(-2152720621883098,-215329708263540)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(66026219018932111,75458536021636699),(157401789982632795,159170349420639905),(8842797190035550,10611356628042660),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-16318180760227671,-13598483966856393),(-17221764975064777,-13371683049909983),(-5439393586742557,-2719696793371279),(-2152720621883098,-215329708263540)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (256,12919,14,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(155633230544625685,156075370404127462),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-7534522176590841,-7265432098855454),(-16318180760227671,-14958332363542032),(-13812842699040271,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,-329055326629840)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (256,13016,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0256B007
