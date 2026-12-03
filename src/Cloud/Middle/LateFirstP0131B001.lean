import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0131B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(215764251436867428,219301370312881648),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4177572881418069),(-10878787173485114,-8159090380113836),(0,1076360310941548)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 8, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (131,1907,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7586590994042647,-6458161865649292),(-16318180760227671,-13598483966856393),(-10110890290525187,-8610882487532389),(-6799241983428197,-5439393586742557),(0,1263451368677566)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 6, 1, 7, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (131,2193,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60131020892241743,61310060517579817),(10611356628042660,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7417792477129099,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6754369017461001),(-6119317785085377,-5439393586742557),(0,1248944733845850)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 10, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (131,2195,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-20397725950284588),(-7633721704575035,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-6658844426772741),(-6799241983428197,-5439393586742557),(0,1802378040822573)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 7, 10, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (131,2195,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60720540704910780,61310060517579817),(24759832132099540,28296951008113761),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-17678029156913310),(-10131683950436712,-9220308147956283),(-5609374636328262,-5439393586742557),(0,583588689505656)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 12, 1, 7, 10, 4]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (131,2199,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19335372014328146),(-4843621399236970,-4305441243766195),(-21571431567171750,-19037877553598949),(-8156322287638868,-5760936188618002),(-7838379683161557,-5439393586742557),(0,2152720621883097)]

def boxR05L : Box := [(57772941641565597,58362461454234633),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19335372014328146),(-4843621399236970,-4305441243766195),(-21571431567171750,-19037877553598949),(-8156322287638868,-5760936188618002),(-7838379683161557,-5439393586742557),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19335372014328146),(-4843621399236970,-4305441243766195),(-21571431567171750,-19037877553598949),(-8156322287638868,-5760936188618002),(-7838379683161557,-5439393586742557),(0,2152720621883097)]

def boxR05RL : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-21757574346970227,-19335372014328146),(-4843621399236970,-4305441243766195),(-21571431567171750,-19037877553598949),(-8156322287638868,-5760936188618002),(-7838379683161557,-5439393586742557),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-19335372014328146),(-4843621399236970,-4305441243766195),(-21571431567171750,-19037877553598949),(-8156322287638868,-5760936188618002),(-7838379683161557,-5439393586742557),(0,2152720621883097)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (131,2220,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19300233128595550),(-5381801554707744,-4843621399236970),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(57772941641565597,58362461454234633),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19300233128595550),(-5381801554707744,-4843621399236970),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19300233128595550),(-5381801554707744,-4843621399236970),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def boxR06RL : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19300233128595550),(-5381801554707744,-5112711476972357),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def boxR06RLL : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-21757574346970227,-19300233128595550),(-5381801554707744,-5112711476972357),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-19300233128595550),(-5381801554707744,-5112711476972357),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-19300233128595550),(-5112711476972357,-4843621399236970),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def boxR06RRL : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,222838489188895868),(-21757574346970227,-19300233128595550),(-5112711476972357,-4843621399236970),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(58362461454234633,58951981266903670),(14148475504056880,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-19300233128595550),(-5112711476972357,-4843621399236970),(-21543084830253169,-19037877553598949),(-8532702159729058,-6108748106975915),(-7859790876653987,-5439393586742557),(0,2152720621883097)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (131,2220,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨61876277872944896,[11, 2, 6, 1, 7, 4]⟩,.terminal⟩,⟨⟨10181316164983040,[11, 2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (131,2220,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7692514936702461,-4305499610417364),(-8159090380113836,-5439393586742557),(2152720621883097,4106957880412782)]

def boxR08L : Box := [(57772941641565597,58362461454234633),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7692514936702461,-4305499610417364),(-8159090380113836,-5439393586742557),(2152720621883097,4106957880412782)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(58362461454234633,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7692514936702461,-4305499610417364),(-8159090380113836,-5439393586742557),(2152720621883097,4106957880412782)]

def boxR08RL : Box := [(58362461454234633,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-7692514936702461,-5999007273559913),(-8159090380113836,-5439393586742557),(2152720621883097,4106957880412782)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 10, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(58362461454234633,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-19037877553598949,-16318180760227671),(-5999007273559913,-4305499610417364),(-8159090380113836,-5439393586742557),(2152720621883097,4106957880412782)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 7, 10, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (131,2241,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8038883541451794,-4628123076203379),(-8159090380113836,-5439393586742557),(2152720621883097,3601883865946793)]

def boxR09L : Box := [(57772941641565597,58362461454234633),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8038883541451794,-4628123076203379),(-8159090380113836,-5439393586742557),(2152720621883097,3601883865946793)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(58362461454234633,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-8038883541451794,-4628123076203379),(-8159090380113836,-5439393586742557),(2152720621883097,3601883865946793)]

def boxR09RL : Box := [(58362461454234633,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-5112711476972357),(-19037877553598949,-16318180760227671),(-8038883541451794,-4628123076203379),(-8159090380113836,-5439393586742557),(2152720621883097,3601883865946793)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 9, 10, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(58362461454234633,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5112711476972357,-4843621399236970),(-19037877553598949,-16318180760227671),(-8038883541451794,-4628123076203379),(-8159090380113836,-5439393586742557),(2152720621883097,3601883865946793)]

def boxR09RRL : Box := [(58362461454234633,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5112711476972357,-4843621399236970),(-19037877553598949,-16318180760227671),(-8038883541451794,-6333503308827587),(-8159090380113836,-5439393586742557),(2152720621883097,3601883865946793)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 10, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(58362461454234633,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5112711476972357,-4843621399236970),(-19037877553598949,-16318180760227671),(-6333503308827587,-4628123076203379),(-8159090380113836,-5439393586742557),(2152720621883097,3601883865946793)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 7, 10, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (131,2241,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6288281764249234,-4305441243766195),(-13598483966856393,-10878787173485114),(-7740854773662805,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 1, 9, 7, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (131,2241,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6395621638631893,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(56593902016227524,57772941641565597),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6395621638631893,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6395621638631893,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6395621638631893,-5350531441199044),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6395621638631893,-5873076539915469),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5873076539915469,-5350531441199044),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RLRL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5873076539915469,-5350531441199044),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 9, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR11RLRL : EfficientHigh.check ruleR11RLRL boxR11RLRL = true := by decide +kernel

theorem areaR11RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRL boxR11RLRL).symm.trans geometryR11RLRL) hit

def boxR11RLRR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5873076539915469,-5350531441199044),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RLRRL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5873076539915469,-5350531441199044),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11RLRRL : EfficientHigh.check ruleR11RLRRL boxR11RLRRL = true := by decide +kernel

theorem areaR11RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRL boxR11RLRRL).symm.trans geometryR11RLRRL) hit

def boxR11RLRRR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5873076539915469,-5350531441199044),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 6, 1, 9, 7, 8, 10]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR11RLRRR : EfficientHigh.check ruleR11RLRRR boxR11RLRRR = true := by decide +kernel

theorem areaR11RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLRRR boxR11RLRRR).symm.trans geometryR11RLRRR) hit

theorem areaR11RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLRR 6 hit with left | right
  · exact areaR11RLRRL p w left
  · exact areaR11RLRRR p w right

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLR 5 hit with left | right
  · exact areaR11RLRL p w left
  · exact areaR11RLRR p w right

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5350531441199044,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5350531441199044,-4827986342482620),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRLL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5350531441199044,-4827986342482620),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRLLL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5350531441199044,-4827986342482620),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRLLL : EfficientHigh.check ruleR11RRLLL boxR11RRLLL = true := by decide +kernel

theorem areaR11RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLL boxR11RRLLL).symm.trans geometryR11RRLLL) hit

def boxR11RRLLR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5350531441199044,-4827986342482620),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 9, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRLLR : EfficientHigh.check ruleR11RRLLR boxR11RRLLR = true := by decide +kernel

theorem areaR11RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLLR boxR11RRLLR).symm.trans geometryR11RRLLR) hit

theorem areaR11RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLL 6 hit with left | right
  · exact areaR11RRLLL p w left
  · exact areaR11RRLLR p w right

def boxR11RRLR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5350531441199044,-4827986342482620),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRLRL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5350531441199044,-4827986342482620),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RRLRL : EfficientHigh.check ruleR11RRLRL boxR11RRLRL = true := by decide +kernel

theorem areaR11RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRL boxR11RRLRL).symm.trans geometryR11RRLRL) hit

def boxR11RRLRR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-5350531441199044,-4827986342482620),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 6, 1, 9, 7, 8, 10]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR11RRLRR : EfficientHigh.check ruleR11RRLRR boxR11RRLRR = true := by decide +kernel

theorem areaR11RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRLRR boxR11RRLRR).symm.trans geometryR11RRLRR) hit

theorem areaR11RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRLR 6 hit with left | right
  · exact areaR11RRLRL p w left
  · exact areaR11RRLRR p w right

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRL 5 hit with left | right
  · exact areaR11RRLL p w left
  · exact areaR11RRLR p w right

def boxR11RRR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4827986342482620,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRRL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4827986342482620,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRRLL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4827986342482620,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRRLL : EfficientHigh.check ruleR11RRRLL boxR11RRRLL = true := by decide +kernel

theorem areaR11RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLL boxR11RRRLL).symm.trans geometryR11RRRLL) hit

def boxR11RRRLR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4827986342482620,-4305441243766195),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 1, 9, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRLR : EfficientHigh.check ruleR11RRRLR boxR11RRRLR = true := by decide +kernel

theorem areaR11RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLR boxR11RRRLR).symm.trans geometryR11RRRLR) hit

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRL 6 hit with left | right
  · exact areaR11RRRLL p w left
  · exact areaR11RRRLR p w right

def boxR11RRRR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4827986342482620,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR11RRRRL : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4827986342482620,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 5, 2, 6, 1, 9, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11RRRRL : EfficientHigh.check ruleR11RRRRL boxR11RRRRL = true := by decide +kernel

theorem areaR11RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRL boxR11RRRRL).symm.trans geometryR11RRRRL) hit

def boxR11RRRRR : Box := [(57772941641565597,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-4827986342482620,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR11RRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 5, 2, 6, 1, 9, 7, 8, 10]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR11RRRRR : EfficientHigh.check ruleR11RRRRR boxR11RRRRR = true := by decide +kernel

theorem areaR11RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRR boxR11RRRRR).symm.trans geometryR11RRRRR) hit

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRR 6 hit with left | right
  · exact areaR11RRRRL p w left
  · exact areaR11RRRRR p w right

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 5 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 4 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (131,2241,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12L : Box := [(56593902016227524,57772941641565597),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RL : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLL : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit

def boxR12RLR : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8072702332061615,-7534522176590841),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLRL : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLRLL : Box := [(57772941641565597,58362461454234633),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RLRLL : EfficientHigh.check ruleR12RLRLL boxR12RLRLL = true := by decide +kernel

theorem areaR12RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLL boxR12RLRLL).symm.trans geometryR12RLRLL) hit

def boxR12RLRLR : Box := [(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLRLRL : Box := [(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8072702332061615,-7803612254326228),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12RLRLRL : EfficientHigh.check ruleR12RLRLRL boxR12RLRLRL = true := by decide +kernel

theorem areaR12RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLRL boxR12RLRLRL).symm.trans geometryR12RLRLRL) hit

def boxR12RLRLRR : Box := [(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLRLRRL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRLRRL : EfficientHigh.check ruleR12RLRLRRL boxR12RLRLRRL = true := by decide +kernel

theorem areaR12RLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLRRL boxR12RLRLRRL).symm.trans geometryR12RLRLRRL) hit

def boxR12RLRLRRR : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLRLRRRL : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-11355284587307541,-9983083537419965),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRLRRRL : EfficientHigh.check ruleR12RLRLRRRL boxR12RLRLRRRL = true := by decide +kernel

theorem areaR12RLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLRRRL boxR12RLRLRRRL).symm.trans geometryR12RLRLRRRL) hit

def boxR12RLRLRRRR : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-9983083537419965,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRLRRRR : EfficientHigh.check ruleR12RLRLRRRR boxR12RLRLRRRR = true := by decide +kernel

theorem areaR12RLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRLRRRR boxR12RLRLRRRR).symm.trans geometryR12RLRLRRRR) hit

theorem areaR12RLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRLRRR 6 hit with left | right
  · exact areaR12RLRLRRRL p w left
  · exact areaR12RLRLRRRR p w right

theorem areaR12RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRLRR 1 hit with left | right
  · exact areaR12RLRLRRL p w left
  · exact areaR12RLRLRRR p w right

theorem areaR12RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRLR 4 hit with left | right
  · exact areaR12RLRLRL p w left
  · exact areaR12RLRLRR p w right

theorem areaR12RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLRL 0 hit with left | right
  · exact areaR12RLRLL p w left
  · exact areaR12RLRLR p w right

def boxR12RLRR : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLRR : EfficientHigh.check ruleR12RLRR boxR12RLRR = true := by decide +kernel

theorem areaR12RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLRR boxR12RLRR).symm.trans geometryR12RLRR) hit

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RLR 5 hit with left | right
  · exact areaR12RLRL p w left
  · exact areaR12RLRR p w right

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRL : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRLL : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRLLL : Box := [(57772941641565597,58362461454234633),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRLLL : EfficientHigh.check ruleR12RRLLL boxR12RRLLL = true := by decide +kernel

theorem areaR12RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLL boxR12RRLLL).symm.trans geometryR12RRLLL) hit

def boxR12RRLLR : Box := [(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRLLRL : Box := [(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-7265432098855454),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRLLRLL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-7265432098855454),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRLL : EfficientHigh.check ruleR12RRLLRLL boxR12RRLLRLL = true := by decide +kernel

theorem areaR12RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLL boxR12RRLLRLL).symm.trans geometryR12RRLLRLL) hit

def boxR12RRLLRLR : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-7265432098855454),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRLLRLRL : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-7265432098855454),(-10878787173485114,-8159090380113836),(-11355284587307541,-9983083537419965),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRLRL : EfficientHigh.check ruleR12RRLLRLRL boxR12RRLLRLRL = true := by decide +kernel

theorem areaR12RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLRL boxR12RRLLRLRL).symm.trans geometryR12RRLLRLRL) hit

def boxR12RRLLRLRR : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-7265432098855454),(-10878787173485114,-8159090380113836),(-9983083537419965,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRLRR : EfficientHigh.check ruleR12RRLLRLRR boxR12RRLLRLRR = true := by decide +kernel

theorem areaR12RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRLRR boxR12RRLLRLRR).symm.trans geometryR12RRLLRLRR) hit

theorem areaR12RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRLR 6 hit with left | right
  · exact areaR12RRLLRLRL p w left
  · exact areaR12RRLLRLRR p w right

theorem areaR12RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRL 1 hit with left | right
  · exact areaR12RRLLRLL p w left
  · exact areaR12RRLLRLR p w right

def boxR12RRLLRR : Box := [(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7265432098855454,-6996342021120067),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRLLRRL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7265432098855454,-6996342021120067),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRRL : EfficientHigh.check ruleR12RRLLRRL boxR12RRLLRRL = true := by decide +kernel

theorem areaR12RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRL boxR12RRLLRRL).symm.trans geometryR12RRLLRRL) hit

def boxR12RRLLRRR : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7265432098855454,-6996342021120067),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRLLRRRL : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7265432098855454,-6996342021120067),(-10878787173485114,-8159090380113836),(-11355284587307541,-9983083537419965),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRRRL : EfficientHigh.check ruleR12RRLLRRRL boxR12RRLLRRRL = true := by decide +kernel

theorem areaR12RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRRL boxR12RRLLRRRL).symm.trans geometryR12RRLLRRRL) hit

def boxR12RRLLRRRR : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7265432098855454,-6996342021120067),(-10878787173485114,-8159090380113836),(-9983083537419965,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 6, 1, 7, 10, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRLLRRRR : EfficientHigh.check ruleR12RRLLRRRR boxR12RRLLRRRR = true := by decide +kernel

theorem areaR12RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLLRRRR boxR12RRLLRRRR).symm.trans geometryR12RRLLRRRR) hit

theorem areaR12RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRRR 6 hit with left | right
  · exact areaR12RRLLRRRL p w left
  · exact areaR12RRLLRRRR p w right

theorem areaR12RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLRR 1 hit with left | right
  · exact areaR12RRLLRRL p w left
  · exact areaR12RRLLRRR p w right

theorem areaR12RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLLR 4 hit with left | right
  · exact areaR12RRLLRL p w left
  · exact areaR12RRLLRR p w right

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRLL 0 hit with left | right
  · exact areaR12RRLLL p w left
  · exact areaR12RRLLR p w right

def boxR12RRLR : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 5 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRRL : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRRLL : Box := [(57772941641565597,58362461454234633),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RRRLL : EfficientHigh.check ruleR12RRRLL boxR12RRRLL = true := by decide +kernel

theorem areaR12RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLL boxR12RRRLL).symm.trans geometryR12RRRLL) hit

def boxR12RRRLR : Box := [(58362461454234633,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRRLRL : Box := [(58362461454234633,58951981266903670),(21222713256085320,24759832132099540),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRLRL : EfficientHigh.check ruleR12RRRLRL boxR12RRRLRL = true := by decide +kernel

theorem areaR12RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRL boxR12RRRLRL).symm.trans geometryR12RRRLRL) hit

def boxR12RRRLRR : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RRRLRRL : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-11355284587307541,-9983083537419965),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 10, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRLRRL : EfficientHigh.check ruleR12RRRLRRL boxR12RRRLRRL = true := by decide +kernel

theorem areaR12RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRRL boxR12RRRLRRL).symm.trans geometryR12RRRLRRL) hit

def boxR12RRRLRRR : Box := [(58362461454234633,58951981266903670),(24759832132099540,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-9983083537419965,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 6, 1, 7, 10, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRLRRR : EfficientHigh.check ruleR12RRRLRRR boxR12RRRLRRR = true := by decide +kernel

theorem areaR12RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRLRRR boxR12RRRLRRR).symm.trans geometryR12RRRLRRR) hit

theorem areaR12RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLRR 6 hit with left | right
  · exact areaR12RRRLRRL p w left
  · exact areaR12RRRLRRR p w right

theorem areaR12RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRLR 1 hit with left | right
  · exact areaR12RRRLRL p w left
  · exact areaR12RRRLRR p w right

theorem areaR12RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRRL 0 hit with left | right
  · exact areaR12RRRLL p w left
  · exact areaR12RRRLR p w right

def boxR12RRRR : Box := [(57772941641565597,58951981266903670),(21222713256085320,28296951008113761),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6996342021120067,-6458161865649292),(-8159090380113836,-5439393586742557),(-11355284587307541,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 6, 1, 7, 10, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12RRRR : EfficientHigh.check ruleR12RRRR boxR12RRRR = true := by decide +kernel

theorem areaR12RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRRR boxR12RRRR).symm.trans geometryR12RRRR) hit

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRR 5 hit with left | right
  · exact areaR12RRRL p w left
  · exact areaR12RRRR p w right

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 4 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (131,2338,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(222838489188895868,226375608064910089),(-21427183793122864,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-10960818259113831,-8610882487532389),(-5439393586742557,-2719696793371279),(0,1971722033722988)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (131,2385,11,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,57772941641565597),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RLL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RLRL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-21757574346970227,-19037877553598949),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 10, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRL : EfficientHigh.check ruleR14RLRL boxR14RLRL = true := by decide +kernel

theorem areaR14RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRL boxR14RLRL).symm.trans geometryR14RLRL) hit

def boxR14RLRR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RLRRL : Box := [(57772941641565597,58362461454234633),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RLRRL : EfficientHigh.check ruleR14RLRRL boxR14RLRRL = true := by decide +kernel

theorem areaR14RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRL boxR14RLRRL).symm.trans geometryR14RLRRL) hit

def boxR14RLRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RLRRRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8072702332061615,-7803612254326228),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14RLRRRL : EfficientHigh.check ruleR14RLRRRL boxR14RLRRRL = true := by decide +kernel

theorem areaR14RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRRL boxR14RLRRRL).symm.trans geometryR14RLRRRL) hit

def boxR14RLRRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7803612254326228,-7534522176590841),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RLRRRRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7803612254326228,-7534522176590841),(-19037877553598949,-16318180760227671),(-12560109176899907,-10585495832216148),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR14RLRRRRL : EfficientHigh.check ruleR14RLRRRRL boxR14RLRRRRL = true := by decide +kernel

theorem areaR14RLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRRRL boxR14RLRRRRL).symm.trans geometryR14RLRRRRL) hit

def boxR14RLRRRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7803612254326228,-7534522176590841),(-19037877553598949,-16318180760227671),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR14RLRRRRR : EfficientHigh.check ruleR14RLRRRRR boxR14RLRRRRR = true := by decide +kernel

theorem areaR14RLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRRRRR boxR14RLRRRRR).symm.trans geometryR14RLRRRRR) hit

theorem areaR14RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRRR 6 hit with left | right
  · exact areaR14RLRRRRL p w left
  · exact areaR14RLRRRRR p w right

theorem areaR14RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRRR 4 hit with left | right
  · exact areaR14RLRRRL p w left
  · exact areaR14RLRRRR p w right

theorem areaR14RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRR 0 hit with left | right
  · exact areaR14RLRRL p w left
  · exact areaR14RLRRR p w right

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLR 5 hit with left | right
  · exact areaR14RLRL p w left
  · exact areaR14RLRR p w right

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-6458161865649292),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRLL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-21757574346970227,-19037877553598949),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 10]⟩,.terminal⟩] (.branch (1,0) .done (.branch (2,1) (.branch (1,1) .done .done) .done))

theorem geometryR14RRLL : EfficientHigh.check ruleR14RRLL boxR14RRLL = true := by decide +kernel

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLL boxR14RRLL).symm.trans geometryR14RRLL) hit

def boxR14RRLR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRLRL : Box := [(57772941641565597,58362461454234633),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRLRL : EfficientHigh.check ruleR14RRLRL boxR14RRLRL = true := by decide +kernel

theorem areaR14RRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRL boxR14RRLRL).symm.trans geometryR14RRLRL) hit

def boxR14RRLRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRLRRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-7265432098855454),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRLRRLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-7265432098855454),(-19037877553598949,-16318180760227671),(-12560109176899907,-10585495832216148),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR14RRLRRLL : EfficientHigh.check ruleR14RRLRRLL boxR14RRLRRLL = true := by decide +kernel

theorem areaR14RRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRLL boxR14RRLRRLL).symm.trans geometryR14RRLRRLL) hit

def boxR14RRLRRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7534522176590841,-7265432098855454),(-19037877553598949,-16318180760227671),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR14RRLRRLR : EfficientHigh.check ruleR14RRLRRLR boxR14RRLRRLR = true := by decide +kernel

theorem areaR14RRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRLR boxR14RRLRRLR).symm.trans geometryR14RRLRRLR) hit

theorem areaR14RRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRRL 6 hit with left | right
  · exact areaR14RRLRRLL p w left
  · exact areaR14RRLRRLR p w right

def boxR14RRLRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7265432098855454,-6996342021120067),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRLRRRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7265432098855454,-6996342021120067),(-19037877553598949,-16318180760227671),(-12560109176899907,-10585495832216148),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR14RRLRRRL : EfficientHigh.check ruleR14RRLRRRL boxR14RRLRRRL = true := by decide +kernel

theorem areaR14RRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRRL boxR14RRLRRRL).symm.trans geometryR14RRLRRRL) hit

def boxR14RRLRRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-7265432098855454,-6996342021120067),(-19037877553598949,-16318180760227671),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR14RRLRRRR : EfficientHigh.check ruleR14RRLRRRR boxR14RRLRRRR = true := by decide +kernel

theorem areaR14RRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLRRRR boxR14RRLRRRR).symm.trans geometryR14RRLRRRR) hit

theorem areaR14RRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRRR 6 hit with left | right
  · exact areaR14RRLRRRL p w left
  · exact areaR14RRLRRRR p w right

theorem areaR14RRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLRR 4 hit with left | right
  · exact areaR14RRLRRL p w left
  · exact areaR14RRLRRR p w right

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLR 0 hit with left | right
  · exact areaR14RRLRL p w left
  · exact areaR14RRLRR p w right

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 5 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRRL : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRRLL : Box := [(57772941641565597,58362461454234633),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRLL : EfficientHigh.check ruleR14RRRLL boxR14RRRLL = true := by decide +kernel

theorem areaR14RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLL boxR14RRRLL).symm.trans geometryR14RRRLL) hit

def boxR14RRRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRRLRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-12560109176899907,-10585495832216148),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR14RRRLRL : EfficientHigh.check ruleR14RRRLRL boxR14RRRLRL = true := by decide +kernel

theorem areaR14RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRL boxR14RRRLRL).symm.trans geometryR14RRRLRL) hit

def boxR14RRRLRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRRLRRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRRLRRLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(222838489188895868,226375608064910089),(-16318180760227671,-14958332363542032),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRRLRRLLL : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(222838489188895868,226375608064910089),(-16318180760227671,-14958332363542032),(-6996342021120067,-6458161865649292),(-21757574346970227,-20397725950284588),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14RRRLRRLLL : EfficientHigh.check ruleR14RRRLRRLLL boxR14RRRLRRLLL = true := by decide +kernel

theorem areaR14RRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRRLLL boxR14RRRLRRLLL).symm.trans geometryR14RRRLRRLLL) hit

def boxR14RRRLRRLLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(222838489188895868,226375608064910089),(-16318180760227671,-14958332363542032),(-6996342021120067,-6458161865649292),(-20397725950284588,-19037877553598949),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 12, 1, 10, 11]⟩,(.rotate 4 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR14RRRLRRLLR : EfficientHigh.check ruleR14RRRLRRLLR boxR14RRRLRRLLR = true := by decide +kernel

theorem areaR14RRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRRLLR boxR14RRRLRRLLR).symm.trans geometryR14RRRLRRLLR) hit

theorem areaR14RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLRRLL 5 hit with left | right
  · exact areaR14RRRLRRLLL p w left
  · exact areaR14RRRLRRLLR p w right

def boxR14RRRLRRLR : Box := [(58362461454234633,58951981266903670),(35371188760142201,38908307636156421),(222838489188895868,226375608064910089),(-14958332363542032,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14RRRLRRLR : EfficientHigh.check ruleR14RRRLRRLR boxR14RRRLRRLR = true := by decide +kernel

theorem areaR14RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRRLR boxR14RRRLRRLR).symm.trans geometryR14RRRLRRLR) hit

theorem areaR14RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLRRL 3 hit with left | right
  · exact areaR14RRRLRRLL p w left
  · exact areaR14RRRLRRLR p w right

def boxR14RRRLRRR : Box := [(58362461454234633,58951981266903670),(38908307636156421,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-21757574346970227,-19037877553598949),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR14RRRLRRR : EfficientHigh.check ruleR14RRRLRRR boxR14RRRLRRR = true := by decide +kernel

theorem areaR14RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRRR boxR14RRRLRRR).symm.trans geometryR14RRRLRRR) hit

theorem areaR14RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLRR 1 hit with left | right
  · exact areaR14RRRLRRL p w left
  · exact areaR14RRRLRRR p w right

theorem areaR14RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLR 6 hit with left | right
  · exact areaR14RRRLRL p w left
  · exact areaR14RRRLRR p w right

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRL 0 hit with left | right
  · exact areaR14RRRLL p w left
  · exact areaR14RRRLR p w right

def boxR14RRRR : Box := [(57772941641565597,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRRRL : Box := [(57772941641565597,58362461454234633),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRRL : EfficientHigh.check ruleR14RRRRL boxR14RRRRL = true := by decide +kernel

theorem areaR14RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRRL boxR14RRRRL).symm.trans geometryR14RRRRL) hit

def boxR14RRRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12560109176899907,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RRRRRL : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-12560109176899907,-10585495832216148),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR14RRRRRL : EfficientHigh.check ruleR14RRRRRL boxR14RRRRRL = true := by decide +kernel

theorem areaR14RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRRRL boxR14RRRRRL).symm.trans geometryR14RRRRRL) hit

def boxR14RRRRRR : Box := [(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-10585495832216148,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR14RRRRRR : EfficientHigh.check ruleR14RRRRRR boxR14RRRRRR = true := by decide +kernel

theorem areaR14RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRRRR boxR14RRRRRR).symm.trans geometryR14RRRRRR) hit

theorem areaR14RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRRR 6 hit with left | right
  · exact areaR14RRRRRL p w left
  · exact areaR14RRRRRR p w right

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRR 0 hit with left | right
  · exact areaR14RRRRL p w left
  · exact areaR14RRRRR p w right

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 5 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (131,2385,16,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(35371188760142201,42445426512170641),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12105708944865151,-8610882487532389),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 10]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (131,2385,20,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0131B001
