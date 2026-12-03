import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B071
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨12139335812761600,[2, 7, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨38999305517822720,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20918952707343616,[7, 3, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,4329,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨12139335812761600,[2, 7, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨38999305517822720,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20918952707343616,[7, 3, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR01RLL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (625,4329,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (625,4329,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR01RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (625,4329,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (625,4329,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,3,0),boxR01RRR,exactR01RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,4329,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨12139335812761600,[2, 7, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨38999305517822720,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20918952707343616,[7, 3, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 1, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (625,4329,4,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,4,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (625,4329,5,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,5,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,4329,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨12139335812761600,[2, 7, 3, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨38999305517822720,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20918952707343616,[7, 3, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR03RLL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (625,4329,6,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,6,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (625,4329,7,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,7,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

def boxR03RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (625,4329,8,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,8,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (625,4329,9,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4329,9,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,4329,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR04RL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨8918566173799680,[0, 2, 7, 10, 3, 5]⟩,.terminal⟩,⟨⟨30343521867310080,[2, 7, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨12106393231376384,[5, 0, 9, 6, 2, 7, 10, 3]⟩,.terminal⟩,⟨⟨14968858100751616,[4, 0, 9, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5720254664690176,[5, 0, 9, 2, 7, 10, 3]⟩,.terminal⟩] (.branch (1,0) (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (1,3) .done (.branch (1,1) .done .done)))) .done) .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR04RRL : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (625,4333,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4333,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨8918566173799680,[0, 2, 7, 10, 3, 5]⟩,.terminal⟩,⟨⟨30343521867310080,[2, 7, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨12106393231376384,[5, 0, 9, 6, 2, 7, 10, 3]⟩,.terminal⟩,⟨⟨14968858100751616,[4, 0, 9, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5720254664690176,[5, 0, 9, 2, 7, 10, 3]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (625,4333,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨67670418919461376,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4387175118466560,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done))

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
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,4351,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨67670418919461376,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4387175118466560,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (625,4351,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4351,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (625,4351,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4351,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (625,4351,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4351,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (625,4351,5,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4351,5,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,4351,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨67670418919461376,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4387175118466560,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (625,4351,6,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4351,6,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(70742377520284405,75458536021636699),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (625,4351,7,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4351,7,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,4351,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-8072702332061615),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨67670418919461376,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4387175118466560,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (625,4351,11,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4351,11,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 7 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,4351,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (625,4379,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (625,4379,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (625,4379,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (625,4379,3,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,3,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (625,4379,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (625,4379,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR09RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (625,4379,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (625,4379,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,7,0),boxR09RRR,exactR09RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,4379,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (625,4379,8,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,8,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (625,4379,9,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,9,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10LRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (625,4379,10,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,10,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (625,4379,11,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,11,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10RLL : native3View.lookup (625,4379,12,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,12,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (625,4379,13,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,13,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR10RRL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (625,4379,14,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,14,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8610882487532389,-8072702332061615),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (625,4379,15,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4379,15,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,4379,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨12490996394047232,[7, 1, 3, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨26508426874245888,[7, 1, 3, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨4642087228826880,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28416083540807936,[5, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (625,4381,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4381,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (625,4381,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4381,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨12490996394047232,[7, 1, 3, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨26508426874245888,[7, 1, 3, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨4642087228826880,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28416083540807936,[5, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (625,4381,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨12490996394047232,[7, 1, 3, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨26508426874245888,[7, 1, 3, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨4642087228826880,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28416083540807936,[5, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-9149062643003164),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (625,4381,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4381,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(10878787173485113,11558711371827932),(-9149062643003164,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (625,4381,3,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4381,3,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-8072702332061615,-7534522176590841),(11558711371827932,12238635570170752),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨12490996394047232,[7, 1, 3, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨26508426874245888,[7, 1, 3, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨4642087228826880,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨28416083540807936,[5, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,4381,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR13RL : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,4392,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR14RLL : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (625,4392,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4392,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (625,4392,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4392,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,4392,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

theorem exactR15RLL : native3View.lookup (625,4392,2,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4392,2,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR15RRL : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(66026219018932111,68384298269608258),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 3]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,4392,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B071
