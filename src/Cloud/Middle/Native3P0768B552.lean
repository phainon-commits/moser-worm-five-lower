import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B552
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR00L : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (768,30384,15,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30384,15,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (768,30384,16,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30384,16,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (768,30384,17,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30384,17,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR00LRR : native3View.lookup (768,30384,18,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30384,18,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR00RL : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR00RLL : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR00RLL : native3View.lookup (768,30384,19,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30384,19,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR00RLR : native3View.lookup (768,30384,20,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30384,20,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def boxR00RRL : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

theorem exactR00RRR : native3View.lookup (768,30384,21,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30384,21,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,30384,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01L : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 12, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR01LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨29202154006867200,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39804926730632192,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3050513300428544,[9, 6, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done))

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR01LRR : native3View.lookup (768,30385,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30385,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,1768559438007110),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR01RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨29202154006867200,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39804926730632192,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3050513300428544,[9, 6, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,(.rotate 2 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,30385,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR02L : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨29202154006867200,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39804926730632192,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3050513300428544,[9, 6, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done))

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR02LLR : native3View.lookup (768,30385,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30385,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨29202154006867200,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39804926730632192,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3050513300428544,[9, 6, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done))

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR02LRR : native3View.lookup (768,30385,5,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30385,5,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def boxR02RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨29202154006867200,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨39804926730632192,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨3050513300428544,[9, 6, 2, 7, 1, 8, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (0,3) (.branch (1,0) (.branch (1,3) .done .done) .done) .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) (.branch (2,0) .done .done) .done))) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,30385,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(0,1768559438007110),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,30387,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (768,30387,3,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30387,3,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (768,30387,4,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30387,4,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR04RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (768,30387,5,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30387,5,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,30387,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done))

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR05RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,30387,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done .done) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (768,30387,6,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30387,6,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def boxR06RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (768,30387,7,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30387,7,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-2152720621883098,-1076360310941549)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,30387,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR07L : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def boxR07RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨25565393136120064,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14982590319816960,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9876308879401984,[2, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8286818056761856,[4, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7313293287625984,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6033190358201088,[12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-3399620991714099),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,30387,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (1,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done) .done)))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR08RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) .done (.branch (1,3) (.branch (1,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done)))

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR08RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (768,30388,0,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30388,0,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(1768559438007110,3537118876014220),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,30388,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (768,30389,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨29014636146158080,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨4721007622938624,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨3284334250739200,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨35037616018092032,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR09LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR09LRL : native3View.lookup (768,30389,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨29014636146158080,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨4721007622938624,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨3284334250739200,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨35037616018092032,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (768,30389,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR09RLR : native3View.lookup (768,30389,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR09RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (768,30389,4,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,4,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR09RRR : native3View.lookup (768,30389,5,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,5,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,30389,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (768,30389,6,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,6,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨29014636146158080,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨4721007622938624,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨3284334250739200,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨35037616018092032,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (768,30389,7,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,7,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨29014636146158080,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨4721007622938624,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨3284334250739200,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨35037616018092032,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (768,30389,8,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,8,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR10RLR : native3View.lookup (768,30389,9,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,9,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR10RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR10RRL : native3View.lookup (768,30389,10,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,10,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR10RRR : native3View.lookup (768,30389,11,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,11,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,30389,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR11L : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR11LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR11LLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨29014636146158080,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨4721007622938624,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨3284334250739200,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨35037616018092032,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) (.branch (1,3) .done .done) .done)

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR11LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-16318180760227671,-15638256561884852),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨29014636146158080,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨4721007622938624,[2, 1, 3, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨3284334250739200,[2, 1, 8, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨35037616018092032,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR11RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR11RLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

theorem exactR11RLR : native3View.lookup (768,30389,12,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,12,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR11RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

theorem exactR11RRR : native3View.lookup (768,30389,13,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,13,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,30389,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (768,30389,14,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,14,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (768,30389,15,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,15,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR12LRL : native3View.lookup (768,30389,16,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,16,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR12LRR : native3View.lookup (768,30389,17,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,17,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (768,30389,18,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,18,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR12RLR : native3View.lookup (768,30389,19,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,19,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR12RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (768,30389,20,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,20,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR12RRR : native3View.lookup (768,30389,21,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,21,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,30389,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (768,30389,22,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,22,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (768,30389,23,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,23,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (768,30389,24,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,24,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR13LRR : native3View.lookup (768,30389,25,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,25,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR13RLL : native3View.lookup (768,30389,26,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,26,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (768,30389,27,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,27,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

def boxR13RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR13RRL : native3View.lookup (768,30389,28,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,28,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-2152720621883098,-1076360310941549)]

theorem exactR13RRR : native3View.lookup (768,30389,29,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,29,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,30389,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR14L : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR14LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR14LLL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

theorem exactR14LLR : native3View.lookup (768,30389,30,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,30,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR14LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

theorem exactR14LRR : native3View.lookup (768,30389,31,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,31,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR14RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR14RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

theorem exactR14RRR : native3View.lookup (768,30389,32,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,30389,32,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,30389,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR15L : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR15LL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR15LRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14958332363542032,-14278408165199213),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR15RL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14958332363542032,-14278408165199213),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def boxR15RRL : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(71921417145622478,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-3399620991714099,-3059658892542689),(-1076360310941549,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,30389,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B552
