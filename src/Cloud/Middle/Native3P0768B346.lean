import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B346
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (768,28618,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (768,28618,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,28618,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,28618,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR02LRL : native3View.lookup (768,28618,3,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,3,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR02LRR : native3View.lookup (768,28618,4,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,4,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,28618,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (768,28618,5,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,5,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,28618,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (768,28618,6,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,6,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (768,28618,7,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,7,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,28618,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05L : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (768,28618,8,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,8,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (768,28618,9,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28618,9,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,28618,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨38842754429599744,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23247573088428288,[6, 2, 7, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7922245069349632,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2045021450550272,[2, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,28621,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨38842754429599744,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23247573088428288,[6, 2, 7, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7922245069349632,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2045021450550272,[2, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,28621,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (768,28624,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28624,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (768,28624,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28624,1,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (768,28624,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (768,28624,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28624,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (768,28624,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14278408165199213,-13598483966856393),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (1,1) .done .done))) .done) .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,28626,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨13181346811541248,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19762024858631424,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17604003598620416,[9, 6, 2, 7, 10, 1, 3, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9275600825296896,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12234617943837952,[7, 1, 11, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,28627,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨13181346811541248,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19762024858631424,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17604003598620416,[9, 6, 2, 7, 10, 1, 3, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9275600825296896,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12234617943837952,[7, 1, 11, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,28627,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨13181346811541248,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19762024858631424,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17604003598620416,[9, 6, 2, 7, 10, 1, 3, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9275600825296896,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12234617943837952,[7, 1, 11, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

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

theorem source_R13 : hybridView.lookup (768,28627,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨12988066779926272,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10191793825294336,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23226858285454336,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨361775370739456,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25289099776513536,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,28628,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨12988066779926272,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10191793825294336,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23226858285454336,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨361775370739456,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25289099776513536,[7, 1, 11, 3, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR15RRL : native3View.lookup (768,28628,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28628,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (768,28628,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B346
