import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B194
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00LLL : Box := [(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR00LLL : native3View.lookup (625,8756,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8756,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR00LLR : native3View.lookup (625,8756,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8756,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR00RLL : Box := [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 3 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR00RLR : native3View.lookup (625,8756,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8756,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(63668139768255964,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,8756,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR01RLL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-1076360310941549,0)]

theorem exactR01RLL : native3View.lookup (625,8757,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8757,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨1244830296231168,[0, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨52236380859279360,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨15885634144686592,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2690748737730816,[0, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,8757,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 3, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR02RLL : native3View.lookup (625,8769,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8769,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨47578507005318400,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨1607979401842432,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨14663830747719424,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨3722115017441280,[4, 0, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨143541253826048,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4341620611780352,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR02RRL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (625,8769,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8769,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨47578507005318400,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨1607979401842432,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨14663830747719424,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨3722115017441280,[4, 0, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨143541253826048,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4341620611780352,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,8769,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR03RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR03RLL : native3View.lookup (625,8769,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8769,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨47578507005318400,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨1607979401842432,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨14663830747719424,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨3722115017441280,[4, 0, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨143541253826048,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4341620611780352,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 3, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done .done))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,8769,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

theorem exactR04LLL : native3View.lookup (625,8769,3,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8769,3,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨47578507005318400,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨1607979401842432,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨14663830747719424,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨3722115017441280,[4, 0, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨143541253826048,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4341620611780352,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def boxR04LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (0,1) (.branch (0,0) .done (.branch (0,3) .done .done)) .done) .done) .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨47578507005318400,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨1607979401842432,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨14663830747719424,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨3722115017441280,[4, 0, 2, 7, 1, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨143541253826048,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨4341620611780352,[2, 1, 3, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-4305441243766195,0),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,8769,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (625,8775,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,8775,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (625,8775,1,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,1,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (625,8775,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (625,8775,3,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,3,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (625,8775,4,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,4,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,8775,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (625,8775,5,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,5,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (625,8775,6,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,6,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,8775,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (625,8775,7,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,7,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (625,8775,8,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8775,8,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (0,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,8775,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (625,8776,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8776,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (625,8776,4,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8776,4,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (625,8776,5,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8776,5,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (625,8776,6,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8776,6,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,8776,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,8776,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (625,8777,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8777,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,8777,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,8777,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (625,8777,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8777,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (625,8777,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8777,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (625,8777,3,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8777,3,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (625,8777,4,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8777,4,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,8777,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (625,8777,5,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8777,5,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,8777,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (625,8785,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8785,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (625,8785,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,8785,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,8785,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B194
