import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,14148475504056880),(0,679924198342819),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨47847019941584128,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2887136426346752,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16923906783441408,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2443475200133632,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨1956055686422016,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR00RLL : native3View.lookup (848,424,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,424,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 8 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,424,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def boxR01LLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR01LLL : native3View.lookup (848,426,1,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,426,1,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR01LLR : native3View.lookup (848,426,2,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,426,2,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨40307970616274432,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10907498480852224,[6, 2, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨11849798357385472,[6, 2, 10, 1, 4, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8992326583415808,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,426,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def boxR02LLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR02LLL : native3View.lookup (848,428,3,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,428,3,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR02LLR : native3View.lookup (848,428,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,428,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def boxR02RLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

theorem exactR02RLL : native3View.lookup (848,428,5,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,428,5,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

theorem exactR02RLR : native3View.lookup (848,428,6,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,428,6,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11839963420357035,-11301783264886261),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,428,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR03LL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨13534419064260096,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨58523174973667840,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def boxR03LRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,679924198342819),(-2690900777353873,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (848,430,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,430,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(0,679924198342819),(-2690900777353873,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (848,430,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,430,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 0 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨13534419064260096,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨58523174973667840,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,430,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨28071893702152448,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨22766581924128512,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨21219118411646976,[6, 2, 7, 10, 1, 8, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR04RL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def boxR04RLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

theorem exactR04RLL : native3View.lookup (848,432,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,432,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

theorem exactR04RLR : native3View.lookup (848,432,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,432,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]

def boxR04RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (848,432,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,432,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (848,432,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,432,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,432,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨20832836693562368,[2, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14278223956593664,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15829327657187840,[2, 10, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13678231943673344,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7438973786910720,[2, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-4305441243766195,-3767261088295421)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647)]

def boxR05RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647)]

theorem exactR05RRL : native3View.lookup (848,433,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,433,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3767261088295421,-3229080932824647)]

theorem exactR05RRR : native3View.lookup (848,433,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,433,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,433,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨20832836693562368,[2, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14278223956593664,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨15829327657187840,[2, 10, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13678231943673344,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7438973786910720,[2, 10, 1, 11, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

def boxR06RLL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

theorem exactR06RLL : native3View.lookup (848,433,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,433,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873)]

theorem exactR06RLR : native3View.lookup (848,433,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,433,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(73100456770960552,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]

def boxR06RRL : Box := [(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (848,433,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,433,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(0,679924198342819),(-10225422953944712,-9687242798473938),(-3399620991714099,-2719696793371279),(-11301783264886261,-10763603109415486),(679924198342819,1359848396685639),(-2690900777353873,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (848,433,5,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,433,5,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,433,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-8610882487532389,-6458161865649292)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨40588150114586624,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14243206985878528,[9, 6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10592344031554304,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3053897352316416,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2654789594239488,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨925205959352576,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR07RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-6458161865649292,-4305441243766195)]

theorem exactR07RRL : native3View.lookup (848,437,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,437,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR07RRR : native3View.lookup (848,437,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,437,1,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,437,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨40588150114586624,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14243206985878528,[9, 6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10592344031554304,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3053897352316416,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2654789594239488,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨925205959352576,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,437,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨40588150114586624,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14243206985878528,[9, 6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10592344031554304,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3053897352316416,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2654789594239488,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨925205959352576,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,437,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨40588150114586624,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14243206985878528,[9, 6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10592344031554304,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3053897352316416,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2654789594239488,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨925205959352576,[9, 6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (848,437,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,437,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,437,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def boxR11LL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(5305678314021330,6189958033024885),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨25798873744694528,[6, 2, 10, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨10758777548700160,[2, 1, 11, 12, 0, 6]⟩,.terminal⟩,⟨⟨35499942744533248,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(6189958033024885,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def boxR11LRL : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(6189958033024885,7074237752028440),(0,339962099171409),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

theorem exactR11LRL : native3View.lookup (848,446,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,446,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(6189958033024885,7074237752028440),(339962099171409,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-3229080932824647,-2690900777353873)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨25798873744694528,[6, 2, 10, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨10758777548700160,[2, 1, 11, 12, 0, 6]⟩,.terminal⟩,⟨⟨35499942744533248,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,3) (.branch (0,0) .done .done) .done)) .done))))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,679924198342819),(-2690900777353873,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,446,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR12L : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,5305678314021330),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨22707235862399744,[6, 2, 10, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨10179655435805184,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨24997274350884608,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨14173428388838400,[6, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,451,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨10051329497192704,[6, 2, 7, 10, 1, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10973307607632640,[6, 2, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38935021261328128,[2, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨966664052768000,[1, 4, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11131271619006464,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR13RLL : native3View.lookup (848,457,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,457,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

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

theorem source_R13 : hybridView.lookup (848,457,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(0,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(0,3537118876014220),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,74279496396298625),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(0,679924198342819),(-10225422953944712,-9687242798473938),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨19506675319475200,[4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20313725592852480,[6, 2, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14864867569494016,[2, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17372325556106240,[2, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,458,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def boxR15LLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

theorem exactR15LLL : native3View.lookup (848,460,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,460,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(8842797190035550,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨43980304667471104,[8, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨15912465858040064,[2, 1, 11, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6332409154086400,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5832414358330368,[8, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15LRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (848,460,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,460,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(8842797190035550,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨43980304667471104,[8, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨15912465858040064,[2, 1, 11, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6332409154086400,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5832414358330368,[8, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,3) .done .done))

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(8842797190035550,10611356628042660),(0,679924198342819),(-10763603109415486,-10225422953944712),(-4079545190056918,-3399620991714099),(-11839963420357035,-11301783264886261),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨43980304667471104,[8, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨15912465858040064,[2, 1, 11, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6332409154086400,[2, 1, 11, 4, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5832414358330368,[8, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,460,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B008
