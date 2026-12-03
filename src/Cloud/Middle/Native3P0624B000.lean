import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0624B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨47041828434608128,[0, 7, 2, 8, 1]⟩,.terminal⟩,⟨⟨13773932261473536,[0, 7, 8, 1, 4]⟩,.terminal⟩,⟨⟨7619001039462656,[0, 7, 8, 3, 5]⟩,.terminal⟩,⟨⟨3622832302383616,[0, 2, 8, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 5]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-13992684042240132,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-13992684042240132,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 3, 1, 5]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(226375608064910089,233449845816938529),(0,7074237752028440),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-13992684042240132,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR00RRR : native3View.lookup (624,23,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(624,23,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (624,23,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR01RLL : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR01RLR : native3View.lookup (624,36,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(624,36,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,75458536021636699),(229912726940924309,233449845816938529),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 8, 3, 1, 4]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (624,36,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]

def boxR02LL : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨52281808794701824,[8, 11, 5, 6, 0, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3422826118099456,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨7800498528242176,[0, 2, 8, 11, 6]⟩,.terminal⟩,⟨⟨8309778707899392,[3, 4, 0, 7, 2, 8]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨242681888985088,[4, 0, 7, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(0,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨52281808794701824,[8, 11, 5, 6, 0, 7]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3422826118099456,[0, 2, 8, 3, 6]⟩,.terminal⟩,⟨⟨7800498528242176,[0, 2, 8, 11, 6]⟩,.terminal⟩,⟨⟨8309778707899392,[3, 4, 0, 7, 2, 8]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨242681888985088,[4, 0, 7, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(226375608064910089,229912726940924309),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]

theorem exactR02RRR : native3View.lookup (624,116,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(624,116,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (624,116,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (624,141,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (624,141,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (624,141,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,0)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(226375608064910089,240524083568966969),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨48136100509659392,[1, 11, 4, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2887973727600640,[0, 2, 1, 11]⟩,.terminal⟩,⟨⟨21033519800667904,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (624,141,3,0) = some boxR06 := by native_decide
end FifthStrict.CloudMiddle.Native3P0624B000
