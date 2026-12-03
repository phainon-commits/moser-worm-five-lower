import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B299
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR00L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (768,28258,7,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28258,7,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR00LLR : native3View.lookup (768,28258,8,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28258,8,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,28258,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (768,28258,9,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28258,9,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (768,28258,10,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28258,10,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,28258,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (768,28258,11,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28258,11,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR02LLR : native3View.lookup (768,28258,12,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28258,12,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,28258,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨21563678667876864,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 6 true (.side 0 true) (.cut 3 6 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16841963131837184,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13826603940482560,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10779088521251584,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9046259776479744,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,28259,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨21563678667876864,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 6 true (.side 0 true) (.cut 3 6 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16841963131837184,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13826603940482560,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10779088521251584,[5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9046259776479744,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,28259,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (768,28260,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28260,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨33830654209456640,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨38226939828471296,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))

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

theorem source_R05 : hybridView.lookup (768,28260,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (768,28260,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28260,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (768,28260,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28260,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨33830654209456640,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨38226939828471296,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))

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

theorem source_R06 : hybridView.lookup (768,28260,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (768,28260,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28260,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨33830654209456640,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨38226939828471296,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,28260,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (768,28260,4,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28260,4,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (768,28260,5,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28260,5,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨33830654209456640,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨38226939828471296,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (768,28260,6,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28260,6,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨33830654209456640,[7, 1, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨38226939828471296,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done)))

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,28260,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨8692126472282112,[7, 1, 8, 4, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32034295488231424,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨18134024468583936,[7, 1, 5, 4, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6909134651603200,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6288012957227264,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,28261,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (768,28262,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28262,0,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (768,28262,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (768,28262,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28262,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (768,28262,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28262,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (768,28262,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR12LRL : native3View.lookup (768,28262,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28262,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (768,28262,4,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28262,4,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,28262,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR13LLL : native3View.lookup (768,28262,5,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28262,5,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR13LLR : native3View.lookup (768,28262,6,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28262,6,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR13LRL : native3View.lookup (768,28262,7,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28262,7,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR13R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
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

theorem source_R13 : hybridView.lookup (768,28262,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,28263,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28263,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,0) (.branch (0,3) .done (.branch (1,1) .done .done)) .done))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (768,28263,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28263,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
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

theorem source_R14 : hybridView.lookup (768,28263,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(0,3537118876014220),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,28263,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28263,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (768,28263,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28263,3,0),boxR15RRR,exactR15RRR,hit⟩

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

theorem source_R15 : hybridView.lookup (768,28263,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B299
