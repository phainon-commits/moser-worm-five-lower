import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0609B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) .done .done)) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (609,329,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (609,329,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,329,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (609,329,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,329,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (609,329,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,1) (.branch (0,0) (.branch (0,1) .done .done) .done) .done)) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (609,329,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,329,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (609,329,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR03RLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 3, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (609,361,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR04RL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR04RLL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (609,361,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,361,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 3, 1, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (2,1) (.branch (0,3) .done (.branch (0,1) .done .done)) .done) .done))

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (609,361,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR05RLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (609,361,1,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,361,1,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 12]⟩,(.cut 3 6 true (.side 3 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (609,361,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR06RLL : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (609,361,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,361,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨54929407211140864,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨17128186826787072,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (609,361,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(0,7074237752028440),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(0,7074237752028440),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 8, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(0,7074237752028440),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (609,367,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(0,7074237752028440),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(0,7074237752028440),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(0,7074237752028440),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (609,372,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (609,373,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨34322342976600576,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨21798370839871488,[9, 2, 3, 1, 12]⟩,.terminal⟩,⟨⟨15936880221455872,[0, 9, 2, 1]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR10RLL : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (609,376,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,376,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨34322342976600576,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨21798370839871488,[9, 2, 3, 1, 12]⟩,.terminal⟩,⟨⟨15936880221455872,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 3, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (609,376,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,7074237752028440),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨34322342976600576,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨21798370839871488,[9, 2, 3, 1, 12]⟩,.terminal⟩,⟨⟨15936880221455872,[0, 9, 2, 1]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (609,376,1,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,376,1,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨34322342976600576,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨21798370839871488,[9, 2, 3, 1, 12]⟩,.terminal⟩,⟨⟨15936880221455872,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR11RRL : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (609,376,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,376,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨34322342976600576,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨21798370839871488,[9, 2, 3, 1, 12]⟩,.terminal⟩,⟨⟨15936880221455872,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (609,376,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨34322342976600576,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨21798370839871488,[9, 2, 3, 1, 12]⟩,.terminal⟩,⟨⟨15936880221455872,[0, 9, 2, 1]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR12RL : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def boxR12RLL : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨34322342976600576,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨21798370839871488,[9, 2, 3, 1, 12]⟩,.terminal⟩,⟨⟨15936880221455872,[0, 9, 2, 1]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(19037877553598947,20397725950284586),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-4305441243766195,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (609,376,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,28296951008113761),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,28296951008113761),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 5, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,28296951008113761),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR13RL : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def boxR13RLL : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(0,14148475504056880),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR13RLR : native3View.lookup (609,426,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,426,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,75458536021636699),(336026293221350912,339563412097365133),(14148475504056880,28296951008113761),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(0,10878787173485113),(-10763603109415486,-8610882487532389),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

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

theorem source_R13 : hybridView.lookup (609,426,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,28296951008113761),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,28296951008113761),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,28296951008113761),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-8610882487532389,0)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(0,14148475504056880),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR14RLR : native3View.lookup (609,521,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,521,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(14148475504056880,28296951008113761),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (609,521,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(0,28296951008113761),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,0)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(0,28296951008113761),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 5, 0]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(0,28296951008113761),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-8610882487532389,0)]

def boxR15RL : Box := [(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-8610882487532389,0)]

def boxR15RLL : Box := [(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR15RLL : native3View.lookup (609,523,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,523,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(0,14148475504056880),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR15RLR : native3View.lookup (609,523,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,523,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (609,523,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0609B003
