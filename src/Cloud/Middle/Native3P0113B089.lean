import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B089
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(58951981266903670,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(58951981266903670,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨55724649840904192,[1, 4, 12, 0, 9, 2, 10]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨16332944197023744,[1, 4, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(58951981266903670,61310060517579817),(91965090776369723,99039328528398163),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (113,2543,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR01LLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (113,2554,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2554,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR01LLR : native3View.lookup (113,2554,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2554,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨44671136056573696,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨18500007947560960,[1, 7, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨6881196884486912,[7, 0, 9, 5, 10, 1]⟩,.terminal⟩,⟨⟨2005253149306368,[0, 2, 1, 7, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 0 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,2554,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨4013008021632768,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨61485814718440704,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6558771297854464,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,0) .done .done))))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨4013008021632768,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨61485814718440704,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6558771297854464,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (113,2556,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2556,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,2556,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨4013008021632768,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨61485814718440704,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6558771297854464,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (2,0) .done .done))))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR03RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨4013008021632768,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩,⟨⟨61485814718440704,[7, 12, 0, 9, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6558771297854464,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (113,2556,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2556,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 0 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,2556,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨60519351722427392,[1, 7, 12, 0, 9, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3832188343203840,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7706053972296704,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR04LRL : native3View.lookup (113,2558,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (113,2558,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR04RL : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨60519351722427392,[1, 7, 12, 0, 9, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3832188343203840,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7706053972296704,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR04RRL : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (113,2558,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (113,2558,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,2558,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (113,2558,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨60519351722427392,[1, 7, 12, 0, 9, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3832188343203840,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7706053972296704,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR06LRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (113,2558,4,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,4,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (113,2558,5,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,5,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR06RL : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨60519351722427392,[1, 7, 12, 0, 9, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3832188343203840,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7706053972296704,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR06RRL : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (113,2558,6,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,6,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (113,2558,7,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,7,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,2558,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨60519351722427392,[1, 7, 12, 0, 9, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3832188343203840,[1, 7, 12, 0, 9, 8, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7706053972296704,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR07LRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR07LRL : native3View.lookup (113,2558,8,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,8,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (113,2558,9,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2558,9,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (113,2558,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR08LLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨8780246029173504,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨59672247435942656,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3605100572811776,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (113,2559,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2559,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR08LRL : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨8780246029173504,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨59672247435942656,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3605100572811776,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (113,2559,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2559,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨8780246029173504,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨59672247435942656,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3605100572811776,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (113,2559,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2559,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR08RRL : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨8780246029173504,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨59672247435942656,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3605100572811776,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (113,2559,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2559,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 0 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,2559,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR09LLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨8780246029173504,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨59672247435942656,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3605100572811776,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (113,2559,4,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2559,4,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR09LRL : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨8780246029173504,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨59672247435942656,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3605100572811776,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (113,2559,5,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2559,5,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def boxR09RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨8780246029173504,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩,⟨⟨59672247435942656,[10, 1, 7, 12, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3605100572811776,[1, 7, 12, 0, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

theorem exactR09RLR : native3View.lookup (113,2559,6,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2559,6,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(63668139768255964,66026219018932111),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2039772595028458,2379734694199868),(-2690900777353873,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 10, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,2559,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (113,2561,4,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,4,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR10LRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (113,2561,5,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,5,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR10RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (113,2561,6,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,6,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR10RRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (113,2561,7,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,7,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (113,2561,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (113,2561,8,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,8,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (113,2561,9,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,9,0),boxR11RRR,exactR11RRR,hit⟩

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

theorem source_R11 : hybridView.lookup (113,2561,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (113,2561,10,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,10,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (113,2561,11,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,11,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (113,2561,12,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,12,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (113,2561,13,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,13,0),boxR12RRR,exactR12RRR,hit⟩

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

theorem source_R12 : hybridView.lookup (113,2561,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (113,2561,15,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,15,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(2719696793371278,3399620991714097),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (113,2561,16,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,16,0),boxR13RRR,exactR13RRR,hit⟩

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

theorem source_R13 : hybridView.lookup (113,2561,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR14LLR : native3View.lookup (113,2561,17,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,17,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (113,2561,18,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,18,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR14RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (113,2561,19,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,19,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(3537118876014220,5305678314021330),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (113,2561,20,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,20,0),boxR14RRR,exactR14RRR,hit⟩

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

theorem source_R14 : hybridView.lookup (113,2561,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (113,2561,21,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,21,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (113,2561,22,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,22,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4079545190056917,4759469388399736),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (113,2561,23,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,23,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-10225422953944712),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨25754092148548096,[12, 0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46303501889379840,[1, 7, 12, 0, 9, 5]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10225422953944712,-9687242798473938),(2379734694199868,2719696793371278),(-2690900777353873,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (113,2561,24,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2561,24,0),boxR15RRR,exactR15RRR,hit⟩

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

theorem source_R15 : hybridView.lookup (113,2561,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B089
