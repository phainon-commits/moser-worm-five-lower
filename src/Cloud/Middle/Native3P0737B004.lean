import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0737B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00L : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR00RLL : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR00RLL : native3View.lookup (737,1016,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1016,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR00RLR : native3View.lookup (737,1016,2,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1016,2,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00RRL : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(68384298269608258,70742377520284405),(337794852659358022,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (737,1016,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1016,3,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (737,1016,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR01LLL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

theorem exactR01LLL : native3View.lookup (737,1026,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10763603109415486)]

theorem exactR01LLR : native3View.lookup (737,1026,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR01LRL : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

theorem exactR01LRL : native3View.lookup (737,1026,2,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,2,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10763603109415486)]

theorem exactR01LRR : native3View.lookup (737,1026,3,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,3,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (737,1026,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR02LRL : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10763603109415486)]

theorem exactR02LRR : native3View.lookup (737,1026,4,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,4,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (737,1026,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR03LLL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

theorem exactR03LLL : native3View.lookup (737,1026,5,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,5,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10763603109415486)]

theorem exactR03LLR : native3View.lookup (737,1026,6,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,6,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR03LRL : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

theorem exactR03LRL : native3View.lookup (737,1026,7,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,7,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10763603109415486)]

theorem exactR03LRR : native3View.lookup (737,1026,8,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,8,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (737,1026,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR04LLL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

theorem exactR04LLL : native3View.lookup (737,1026,9,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,9,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10763603109415486)]

theorem exactR04LLR : native3View.lookup (737,1026,10,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,10,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def boxR04LRL : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-10763603109415486)]

theorem exactR04LRL : native3View.lookup (737,1026,11,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,11,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-10763603109415486)]

theorem exactR04LRR : native3View.lookup (737,1026,12,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1026,12,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-12916323731298583,-10763603109415486)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (737,1026,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,0),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR05LLL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]

theorem exactR05LLL : native3View.lookup (737,1027,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1027,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389)]

theorem exactR05LLR : native3View.lookup (737,1027,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1027,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]

theorem exactR05LRL : native3View.lookup (737,1027,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1027,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389)]

theorem exactR05LRR : native3View.lookup (737,1027,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1027,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (737,1027,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (737,1027,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR07LLL : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]

theorem exactR07LLL : native3View.lookup (737,1027,4,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1027,4,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(56593902016227524,75458536021636699),(282969510081137611,297117985585194491),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389)]

theorem exactR07LLR : native3View.lookup (737,1027,5,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1027,5,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def boxR07LRL : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-10763603109415486,-8610882487532389)]

theorem exactR07LRL : native3View.lookup (737,1027,6,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1027,6,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,75458536021636699),(297117985585194491,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389)]

theorem exactR07LRR : native3View.lookup (737,1027,7,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1027,7,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(282969510081137611,311266461089251372),(191004419304767886,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-10763603109415486,-8610882487532389)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (737,1027,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR08LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR08LLL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR08LLL : native3View.lookup (737,1031,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR08LLR : native3View.lookup (737,1031,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR08LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR08LRL : native3View.lookup (737,1031,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR08LRR : native3View.lookup (737,1031,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR08RL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR08RLL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR08RLR : native3View.lookup (737,1031,4,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,4,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR08RRL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR08RRR : native3View.lookup (737,1031,5,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,5,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (737,1031,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR09RL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR09RLL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR09RLR : native3View.lookup (737,1031,6,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,6,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR09RRL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR09RRL : native3View.lookup (737,1031,7,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,7,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR09RRR : native3View.lookup (737,1031,8,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,8,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (737,1031,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR10LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 8, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR10LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR10LRL : native3View.lookup (737,1031,9,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,9,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (737,1031,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR11L : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR11LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR11LLL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR11LLL : native3View.lookup (737,1031,10,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,10,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR11LLR : native3View.lookup (737,1031,11,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,11,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR11LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (2,0) .done .done) .done)) .done) .done))

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR11LRR : native3View.lookup (737,1031,12,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,12,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR11RL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR11RLL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR11RLR : native3View.lookup (737,1031,13,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,13,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR11RRL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR11RRR : native3View.lookup (737,1031,14,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,14,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (737,1031,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR12L : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR12LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 9, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR12LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR12LRL : native3View.lookup (737,1031,15,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,15,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 3 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR12RL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR12RLL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR12RLL : native3View.lookup (737,1031,16,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,16,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR12RLR : native3View.lookup (737,1031,17,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,17,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR12RRL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR12RRL : native3View.lookup (737,1031,18,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,18,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR12RRR : native3View.lookup (737,1031,19,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,19,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (737,1031,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR13L : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR13LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR13LLL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR13LLL : native3View.lookup (737,1031,20,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,20,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR13LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR13LRL : native3View.lookup (737,1031,21,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,21,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 7, 8, 3, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done))) .done)

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 5 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR13RL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR13RLL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR13RLL : native3View.lookup (737,1031,22,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,22,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(10878787173485113,16318180760227669),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 12, 7, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

def boxR13RRL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR13RRL : native3View.lookup (737,1031,23,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,23,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389)]

theorem exactR13RRR : native3View.lookup (737,1031,24,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1031,24,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (737,1031,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389)]

def boxR14L : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389)]

def boxR14LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR14LLL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

theorem exactR14LLL : native3View.lookup (737,1032,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1032,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

theorem exactR14LLR : native3View.lookup (737,1032,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1032,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR14LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

theorem exactR14LRL : native3View.lookup (737,1032,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1032,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

theorem exactR14LRR : native3View.lookup (737,1032,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1032,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389)]

def boxR14RL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR14RLL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

theorem exactR14RLR : native3View.lookup (737,1032,4,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1032,4,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 3 6 true (.side 9 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done))) .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (737,1032,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(311266461089251372,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389)]

def boxR15LL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR15LLL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 7, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (0,1) .done .done)

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

theorem exactR15LLR : native3View.lookup (737,1032,5,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1032,5,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def boxR15LRL : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 8, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(56593902016227524,75458536021636699),(311266461089251372,325414936593308252),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 8, 1, 3, 4, 10]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-12916323731298583,-8610882487532389)]

def boxR15RL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def boxR15RLL : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,5439393586742556),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 7, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(5439393586742556,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389)]

theorem exactR15RLR : native3View.lookup (737,1032,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,1032,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(56593902016227524,75458536021636699),(325414936593308252,339563412097365133),(194541538180782106,198078657056796327),(0,10878787173485113),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 7, 1, 3, 4, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (737,1032,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0737B004
