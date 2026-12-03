import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B686
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨6168698641077760,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19704557619022336,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10283216588752896,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19350940860182016,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16550180328892928,[9, 6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR00LRL : native3View.lookup (768,35214,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35214,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (768,35214,5,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35214,5,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨6168698641077760,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19704557619022336,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10283216588752896,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19350940860182016,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16550180328892928,[9, 6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (768,35214,6,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35214,6,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (768,35214,7,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35214,7,0),boxR00RRR,exactR00RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,35214,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨6168698641077760,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19704557619022336,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10283216588752896,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19350940860182016,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16550180328892928,[9, 6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01LRL : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR01LRL : native3View.lookup (768,35214,8,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35214,8,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (768,35214,9,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35214,9,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨6168698641077760,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19704557619022336,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10283216588752896,[2, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19350940860182016,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16550180328892928,[9, 6, 2, 10, 1, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,35214,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨31594091187415552,[2, 1, 8, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨13085957283897088,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12149836985967360,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨11432390734190592,[6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨3795317846457344,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (768,35215,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35215,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR02LRR : native3View.lookup (768,35215,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35215,2,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨31594091187415552,[2, 1, 8, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨13085957283897088,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨12149836985967360,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨11432390734190592,[6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨3795317846457344,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR02RRL : native3View.lookup (768,35215,3,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35215,3,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RRR : native3View.lookup (768,35215,4,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35215,4,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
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

theorem source_R02 : hybridView.lookup (768,35215,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,35226,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35226,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (768,35226,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35226,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,35226,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (768,35226,2,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35226,2,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04RLR : native3View.lookup (768,35226,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35226,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,35226,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR05LRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (768,35226,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35226,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR05RRL : native3View.lookup (768,35226,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35226,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (768,35226,6,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35226,6,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,35226,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,35226,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,35226,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR08RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨27089269295032064,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21535756059447296,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9892831203979264,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6958284449584896,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6581453029884416,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) .done (.branch (1,1) (.branch (1,3) (.branch (0,1) .done .done) .done) .done))

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,35227,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨27089269295032064,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21535756059447296,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9892831203979264,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6958284449584896,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6581453029884416,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (768,35227,2,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35227,2,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨27089269295032064,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21535756059447296,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9892831203979264,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6958284449584896,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6581453029884416,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (768,35227,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35227,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,35227,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨27089269295032064,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21535756059447296,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9892831203979264,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6958284449584896,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6581453029884416,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LRR : native3View.lookup (768,35227,5,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35227,5,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,35227,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨27089269295032064,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21535756059447296,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9892831203979264,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6958284449584896,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6581453029884416,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (768,35227,6,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35227,6,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨27089269295032064,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨21535756059447296,[2, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9892831203979264,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨6958284449584896,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6581453029884416,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done))

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-2719696793371279,-2039772595028460),(-9687242798473938,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR11LRR : native3View.lookup (768,35227,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35227,7,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,35227,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12LRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (768,35229,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35229,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (768,35229,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35229,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (768,35229,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35229,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,35229,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨42327968776530432,[2, 1, 8, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨13454783302214144,[2, 1, 4, 12, 0, 6]⟩,.terminal⟩,⟨⟨16274841959183360,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-10225422953944712),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (768,35230,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35230,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-10225422953944712),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,35230,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35230,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (768,35230,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14LL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR14LLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-9687242798473938,-9149062643003164),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-9149062643003164,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (768,35233,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35233,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR14RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-9149062643003164),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9149062643003164,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,35233,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35233,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9687242798473938,-9149062643003164),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-2039772595028460,-1699810495857050),(-9149062643003164,-8610882487532389),(-5779355685913967,-5439393586742557),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (768,35233,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35233,2,0),boxR14RRR,exactR14RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,35233,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-10763603109415486,-9687242798473938),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR15RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR15RLR : native3View.lookup (768,35235,3,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35235,3,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (768,35235,4,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35235,4,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-1699810495857050,-1359848396685640),(-9687242798473938,-8610882487532389),(-5779355685913967,-5439393586742557),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (768,35235,5,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,35235,5,0),boxR15RRR,exactR15RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,35235,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B686
