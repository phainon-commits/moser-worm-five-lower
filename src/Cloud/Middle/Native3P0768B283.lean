import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B283
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,27841,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨21820110762362368,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20231214858025728,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4285372604101376,[2, 7, 1, 4, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11333834503123200,[1, 12, 0, 6, 2, 7]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13469909050623232,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨917152259692032,[1, 4, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,27841,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨3827251211568128,[6, 2, 7, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14009618801632768,[9, 6, 2, 7, 10, 1, 5, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15173407470772992,[7, 1, 5, 4, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13626431462605056,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18256680563152640,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7164204528196352,[0, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,2) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)) .done)))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,27842,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨3827251211568128,[6, 2, 7, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14009618801632768,[9, 6, 2, 7, 10, 1, 5, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨15173407470772992,[7, 1, 5, 4, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13626431462605056,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18256680563152640,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7164204528196352,[0, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,27842,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨83248029487872,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11671085413700352,[6, 2, 7, 10, 1, 11, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36286750332587776,[1, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨24016510262151936,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR04RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨83248029487872,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11671085413700352,[6, 2, 7, 10, 1, 11, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36286750332587776,[1, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨24016510262151936,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195)]

theorem exactR04RRR : native3View.lookup (768,27843,0,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27843,0,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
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

theorem source_R04 : hybridView.lookup (768,27843,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨83248029487872,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11671085413700352,[6, 2, 7, 10, 1, 11, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36286750332587776,[1, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨24016510262151936,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def boxR05RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨83248029487872,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11671085413700352,[6, 2, 7, 10, 1, 11, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36286750332587776,[1, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨24016510262151936,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def boxR05RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-6458161865649292,-5381801554707744)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨83248029487872,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨11671085413700352,[6, 2, 7, 10, 1, 11, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36286750332587776,[1, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨24016510262151936,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

theorem exactR05RRR : native3View.lookup (768,27843,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27843,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (768,27843,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨23421046197183232,[2, 7, 1, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6265447897821952,[6, 2, 7, 10, 1, 12, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨748720211942656,[7, 1, 4, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19489997348066816,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9974949118643456,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12157433264269824,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,27844,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨23421046197183232,[2, 7, 1, 5, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6265447897821952,[6, 2, 7, 10, 1, 12, 0]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨748720211942656,[7, 1, 4, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19489997348066816,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9974949118643456,[6, 2, 7, 10, 1, 5, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12157433264269824,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR07RLL : native3View.lookup (768,27844,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27844,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (768,27844,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨11671085413700352,[6, 2, 7, 10, 1, 11, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36286750332587776,[1, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨83248029487872,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨24016510262151936,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

def boxR08RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨11671085413700352,[6, 2, 7, 10, 1, 11, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36286750332587776,[1, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨83248029487872,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨24016510262151936,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

def boxR08RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-6458161865649292,-5381801554707744)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨11671085413700352,[6, 2, 7, 10, 1, 11, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36286750332587776,[1, 0, 9, 6, 2, 7]⟩,.terminal⟩,⟨⟨83248029487872,[0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨24016510262151936,[6, 2, 7, 10, 1, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]

theorem exactR08RRR : native3View.lookup (768,27851,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27851,1,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (768,27851,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨21738667303532288,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨974605604086016,[7, 1, 5, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12050525818265600,[12, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13139706734409472,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24154088577634560,[9, 6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (1,1) .done .done))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,27853,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨21738667303532288,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨974605604086016,[7, 1, 5, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12050525818265600,[12, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13139706734409472,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24154088577634560,[9, 6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,27853,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨23550174270459904,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22069466393993472,[6, 2, 7, 10, 1, 11, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨14107386559773952,[2, 7, 10, 1, 11, 4, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨11571230617925632,[2, 7, 10, 1, 12, 4, 9, 6]⟩,(.cut 4 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨759336195774976,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-16318180760227671,-14958332363542032),(-12916323731298583,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨23550174270459904,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22069466393993472,[6, 2, 7, 10, 1, 11, 0, 9]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨14107386559773952,[2, 7, 10, 1, 11, 4, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨11571230617925632,[2, 7, 10, 1, 12, 4, 9, 6]⟩,(.cut 4 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨759336195774976,[6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done))))

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,27855,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))) .done)

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (768,27857,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27857,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,27857,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR13LLL : native3View.lookup (768,27857,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27857,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (768,27857,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27857,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR13LRL : native3View.lookup (768,27857,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27857,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-14958332363542032,-13598483966856393),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,27857,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨24213454849413632,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15130198549429504,[2, 7, 10, 1, 11, 4, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨11258047622858240,[9, 6, 2, 7, 10, 1, 12, 0]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10985282875765760,[6, 2, 7, 10, 1, 11, 8, 0, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10470610140460800,[7, 1, 11, 5, 4, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,27859,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨24213454849413632,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15130198549429504,[2, 7, 10, 1, 11, 4, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨11258047622858240,[9, 6, 2, 7, 10, 1, 12, 0]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10985282875765760,[6, 2, 7, 10, 1, 11, 8, 0, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10470610140460800,[7, 1, 11, 5, 4, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR15RLL : native3View.lookup (768,27859,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,27859,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(74279496396298625,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨24213454849413632,[2, 7, 10, 1, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15130198549429504,[2, 7, 10, 1, 11, 4, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨11258047622858240,[9, 6, 2, 7, 10, 1, 12, 0]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10985282875765760,[6, 2, 7, 10, 1, 11, 8, 0, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10470610140460800,[7, 1, 11, 5, 4, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done)))))

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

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

theorem source_R15 : hybridView.lookup (768,27859,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B283
