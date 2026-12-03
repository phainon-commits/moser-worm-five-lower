import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B079
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (625,4555,6,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4555,6,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (625,4555,7,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4555,7,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(10878787173485113,11558711371827932),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(11558711371827932,12238635570170752),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR00RRR : native3View.lookup (625,4555,8,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4555,8,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,4555,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (625,4560,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(12238635570170752,12918559768513571),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (625,4560,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4560,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(12918559768513571,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(12238635570170752,12918559768513571),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (625,4560,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4560,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(12918559768513571,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR02LRR : native3View.lookup (625,4560,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4560,2,0),boxR02LRR,exactR02LRR,hit⟩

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

def boxR02R : Box := [(58951981266903670,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨33325205016507904,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨6352119639111680,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨7794481614354432,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨2088649661210368,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨12497705661031936,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨9999432445711616,[11, 5, 12, 0, 9, 6, 2, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (1,3) (.branch (1,1) .done .done) .done) .done)))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,4560,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(66026219018932111,68384298269608258),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(66026219018932111,68384298269608258),(321877817717294032,323646377155301142),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(66026219018932111,68384298269608258),(323646377155301142,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (625,4571,0,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4571,0,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(68384298269608258,70742377520284405),(321877817717294032,325414936593308252),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,4571,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (0,0) .done .done)))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-1614540466412324,-1076360310941549)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨18866358437257216,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25236016193954304,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨19623889483185408,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨8331329923531008,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨18866358437257216,[1, 5, 0, 6, 7, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25236016193954304,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨19623889483185408,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨8331329923531008,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (625,4597,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,4604,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(56593902016227524,58951981266903670),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,58951981266903670),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(58951981266903670,61310060517579817),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,4605,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,4610,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (625,4610,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4610,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8072702332061615,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (625,4610,1,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4610,1,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8072702332061615,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR08LRR : native3View.lookup (625,4610,2,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4610,2,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,4610,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8072702332061615,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,4610,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (625,4617,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4617,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨47816214103767040,[1, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨17755958974907392,[0, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨5418409251148032,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨1067011708105472,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,4617,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (625,4618,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,4618,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (625,4618,1,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,1,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (625,4618,2,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,2,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 0 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(12238635570170752,13598483966856391),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (1,0) .done .done)))) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,4618,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (625,4618,3,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,3,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (625,4618,4,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,4,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (625,4618,5,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,5,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,4618,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (625,4618,6,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,6,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14LLR : native3View.lookup (625,4618,7,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,7,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (625,4618,8,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,8,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14RLR : native3View.lookup (625,4618,9,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,9,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,4618,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (625,4618,10,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,10,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (625,4618,11,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,11,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR15RLL : native3View.lookup (625,4618,12,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,12,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (625,4618,13,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,4618,13,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,4618,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B079
