import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0113B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8790888122046655),(0,2719696793371278),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8790888122046655),(0,2719696793371278),(-1076360310941549,-538180155470775)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-8790888122046655),(0,2719696793371278),(-538180155470775,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (113,3825,8,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def boxR01LLL : Box := [(61310060517579817,62489100142917890),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit

def boxR01LLR : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 0 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(88427971900355503,91965090776369723),(3537118876014220,5305678314021330),(18357953355256127,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (113,3836,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def boxR02LLL : Box := [(61310060517579817,62489100142917890),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(62489100142917890,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def boxR02LLRL : Box := [(62489100142917890,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR02LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LLRL : EfficientHigh.check ruleR02LLRL boxR02LLRL = true := by decide +kernel

theorem areaR02LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRL boxR02LLRL).symm.trans geometryR02LLRL) hit

def boxR02LLRR : Box := [(62489100142917890,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR02LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LLRR : EfficientHigh.check ruleR02LLRR boxR02LLRR = true := by decide +kernel

theorem areaR02LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLRR boxR02LLRR).symm.trans geometryR02LLRR) hit

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLR 6 hit with left | right
  · exact areaR02LLRL p w left
  · exact areaR02LLRR p w right

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 0 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(18357953355256127,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (113,3836,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def boxR03LLL : Box := [(61310060517579817,62489100142917890),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit

def boxR03LLR : Box := [(62489100142917890,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def boxR03LLRL : Box := [(62489100142917890,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR03LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LLRL : EfficientHigh.check ruleR03LLRL boxR03LLRL = true := by decide +kernel

theorem areaR03LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRL boxR03LLRL).symm.trans geometryR03LLRL) hit

def boxR03LLRR : Box := [(62489100142917890,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]

def ruleR03LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03LLRR : EfficientHigh.check ruleR03LLRR boxR03LLRR = true := by decide +kernel

theorem areaR03LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLRR boxR03LLRR).symm.trans geometryR03LLRR) hit

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLR 6 hit with left | right
  · exact areaR03LLRL p w left
  · exact areaR03LLRR p w right

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 0 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-1614540466412324,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(91965090776369723,95502209652383943),(3537118876014220,5305678314021330),(18357953355256127,19037877553598947),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨60050652073244160,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨8545582651477248,[11, 4, 12, 0, 2, 10]⟩,.terminal⟩,⟨⟨3461359313206528,[0, 2, 10, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (113,3836,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(6189958033024885,7074237752028440),(17678029156913308,18357953355256127),(-7205680140439352,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-9177602494273764),(4079545190056917,4759469388399736),(-2152720621883098,-1614540466412324)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (113,3841,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(62489100142917890,63668139768255964),(88427971900355503,91965090776369723),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-9474666410878587,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-313831718737447)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (113,3860,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,64847179393594037),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,0)]

def boxR06L : Box := [(63668139768255964,64847179393594037),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,17848010206499012),(-6458161865649292,-5919981710178518),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,0)]

def boxR06LL : Box := [(63668139768255964,64847179393594037),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,17763019681706160),(-6458161865649292,-5919981710178518),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,0)]

def boxR06LLL : Box := [(63668139768255964,64257659580925000),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,17763019681706160),(-6458161865649292,-5919981710178518),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit

def boxR06LLR : Box := [(64257659580925000,64847179393594037),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,17763019681706160),(-6458161865649292,-5919981710178518),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 2, 1, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(63668139768255964,64847179393594037),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17763019681706160,17848010206499012),(-6458161865649292,-5919981710178518),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(63668139768255964,64847179393594037),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17848010206499012,18017991256084717),(-6458161865649292,-5919981710178518),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨37219131024434432,[0, 8, 5, 3, 7]⟩,.terminal⟩,⟨⟨15202080954074368,[0, 5, 3, 7]⟩,.terminal⟩,⟨⟨19636382059419136,[0, 2, 5, 3, 7]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (113,3909,8,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,64847179393594037),(88427971900355503,91965090776369723),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9371234219820604,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1018784131577422)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (113,3914,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,64847179393594037),(88427971900355503,91965090776369723),(0,3537118876014220),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,8159090380113834),(-9634558609169047,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-515964799228881)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (113,3914,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(64847179393594037,66026219018932111),(86659412462348393,88427971900355503),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(6799241983428195,7479166181771014),(-9162185051453410,-8610882487532389),(4079545190056917,4759469388399736),(-2152720621883098,-1076360310941549)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 3, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (113,3925,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7169014354289093,-6458161865649292),(6799241983428195,7139204082599604),(-9687242798473938,-8988815200774095),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (113,3976,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-7534522176590841),(7479166181771014,8159090380113834),(-10763603109415486,-9008425674991517),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (113,3982,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,3537118876014220),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (113,4279,16,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,679924198342819),(-7534522176590841,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,679924198342819),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,679924198342819),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,679924198342819),(-7399977137723148,-7265432098855454),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨31274005394622464,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨40783588643305472,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(0,679924198342819),(-7265432098855454,-6996342021120067),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨31274005394622464,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨40783588643305472,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (113,4387,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-5650891632443131,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-5650891632443131,-5516346593575438),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5650891632443131,-5516346593575438),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(56593902016227524,57772941641565597),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5650891632443131,-5516346593575438),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit

def boxR14LLR : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5650891632443131,-5516346593575438),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14LLRL : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5650891632443131,-5516346593575438),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LLRL : EfficientHigh.check ruleR14LLRL boxR14LLRL = true := by decide +kernel

theorem areaR14LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRL boxR14LLRL).symm.trans geometryR14LLRL) hit

def boxR14LLRR : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5650891632443131,-5516346593575438),(3399620991714097,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLRR : EfficientHigh.check ruleR14LLRR boxR14LLRR = true := by decide +kernel

theorem areaR14LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRR boxR14LLRR).symm.trans geometryR14LLRR) hit

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLR 5 hit with left | right
  · exact areaR14LLRL p w left
  · exact areaR14LLRR p w right

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 0 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14958332363542030),(-5650891632443131,-5516346593575438),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨29016890524768000,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨43040703513159936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(56593902016227524,57772941641565597),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRL : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLL : Box := [(57772941641565597,58951981266903670),(84890853024341283,85332992883843060),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLLL : Box := [(57772941641565597,58951981266903670),(84890853024341283,85332992883843060),(5305678314021330,7074237752028440),(14278408165199210,14448389214784915),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done)

theorem geometryR14RLRLLL : EfficientHigh.check ruleR14RLRLLL boxR14RLRLLL = true := by decide +kernel

theorem areaR14RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLLL boxR14RLRLLL).symm.trans geometryR14RLRLLL) hit

def boxR14RLRLLR : Box := [(57772941641565597,58951981266903670),(84890853024341283,85332992883843060),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLLRL : Box := [(57772941641565597,58951981266903670),(84890853024341283,85111922954092171),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLLRLL : Box := [(57772941641565597,58951981266903670),(84890853024341283,85111922954092171),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLLRLL : EfficientHigh.check ruleR14RLRLLRLL boxR14RLRLLRLL = true := by decide +kernel

theorem areaR14RLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLLRLL boxR14RLRLLRLL).symm.trans geometryR14RLRLLRLL) hit

def boxR14RLRLLRLR : Box := [(57772941641565597,58951981266903670),(84890853024341283,85111922954092171),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLLRLR : EfficientHigh.check ruleR14RLRLLRLR boxR14RLRLLRLR = true := by decide +kernel

theorem areaR14RLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLLRLR boxR14RLRLLRLR).symm.trans geometryR14RLRLLRLR) hit

theorem areaR14RLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLLRL 7 hit with left | right
  · exact areaR14RLRLLRLL p w left
  · exact areaR14RLRLLRLR p w right

def boxR14RLRLLRR : Box := [(57772941641565597,58951981266903670),(85111922954092171,85332992883843060),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLLRRL : Box := [(57772941641565597,58951981266903670),(85111922954092171,85332992883843060),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLLRRL : EfficientHigh.check ruleR14RLRLLRRL boxR14RLRLLRRL = true := by decide +kernel

theorem areaR14RLRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLLRRL boxR14RLRLLRRL).symm.trans geometryR14RLRLLRRL) hit

def boxR14RLRLLRRR : Box := [(57772941641565597,58951981266903670),(85111922954092171,85332992883843060),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLLRRR : EfficientHigh.check ruleR14RLRLLRRR boxR14RLRLLRRR = true := by decide +kernel

theorem areaR14RLRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLLRRR boxR14RLRLLRRR).symm.trans geometryR14RLRLLRRR) hit

theorem areaR14RLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLLRR 7 hit with left | right
  · exact areaR14RLRLLRRL p w left
  · exact areaR14RLRLLRRR p w right

theorem areaR14RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLLR 1 hit with left | right
  · exact areaR14RLRLLRL p w left
  · exact areaR14RLRLLRR p w right

theorem areaR14RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLL 3 hit with left | right
  · exact areaR14RLRLLL p w left
  · exact areaR14RLRLLR p w right

def boxR14RLRLR : Box := [(57772941641565597,58951981266903670),(85332992883843060,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLRL : Box := [(57772941641565597,58951981266903670),(85332992883843060,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14448389214784915),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLRLRL : EfficientHigh.check ruleR14RLRLRL boxR14RLRLRL = true := by decide +kernel

theorem areaR14RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRL boxR14RLRLRL).symm.trans geometryR14RLRLRL) hit

def boxR14RLRLRR : Box := [(57772941641565597,58951981266903670),(85332992883843060,85775132743344838),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLRRL : Box := [(57772941641565597,58951981266903670),(85332992883843060,85554062813593949),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLRRLL : Box := [(57772941641565597,58951981266903670),(85332992883843060,85554062813593949),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLRRLL : EfficientHigh.check ruleR14RLRLRRLL boxR14RLRLRRLL = true := by decide +kernel

theorem areaR14RLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRRLL boxR14RLRLRRLL).symm.trans geometryR14RLRLRRLL) hit

def boxR14RLRLRRLR : Box := [(57772941641565597,58951981266903670),(85332992883843060,85554062813593949),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLRRLR : EfficientHigh.check ruleR14RLRLRRLR boxR14RLRLRRLR = true := by decide +kernel

theorem areaR14RLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRRLR boxR14RLRLRRLR).symm.trans geometryR14RLRLRRLR) hit

theorem areaR14RLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLRRL 7 hit with left | right
  · exact areaR14RLRLRRLL p w left
  · exact areaR14RLRLRRLR p w right

def boxR14RLRLRRR : Box := [(57772941641565597,58951981266903670),(85554062813593949,85775132743344838),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RLRLRRRL : Box := [(57772941641565597,58951981266903670),(85554062813593949,85775132743344838),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLRRRL : EfficientHigh.check ruleR14RLRLRRRL boxR14RLRLRRRL = true := by decide +kernel

theorem areaR14RLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRRRL boxR14RLRLRRRL).symm.trans geometryR14RLRLRRRL) hit

def boxR14RLRLRRRR : Box := [(57772941641565597,58951981266903670),(85554062813593949,85775132743344838),(5305678314021330,7074237752028440),(14448389214784915,14618370264370620),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RLRLRRRR : EfficientHigh.check ruleR14RLRLRRRR boxR14RLRLRRRR = true := by decide +kernel

theorem areaR14RLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRLRRRR boxR14RLRLRRRR).symm.trans geometryR14RLRLRRRR) hit

theorem areaR14RLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLRRR 7 hit with left | right
  · exact areaR14RLRLRRRL p w left
  · exact areaR14RLRLRRRR p w right

theorem areaR14RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLRR 1 hit with left | right
  · exact areaR14RLRLRRL p w left
  · exact areaR14RLRLRRR p w right

theorem areaR14RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRLR 3 hit with left | right
  · exact areaR14RLRLRL p w left
  · exact areaR14RLRLRR p w right

theorem areaR14RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLRL 1 hit with left | right
  · exact areaR14RLRLL p w left
  · exact areaR14RLRLR p w right

def boxR14RLRR : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14278408165199210,14618370264370620),(-5516346593575438,-5381801554707744),(3399620991714097,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RLRR : EfficientHigh.check ruleR14RLRR boxR14RLRR = true := by decide +kernel

theorem areaR14RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLRR boxR14RLRR).symm.trans geometryR14RLRR) hit

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLR 5 hit with left | right
  · exact areaR14RLRL p w left
  · exact areaR14RLRR p w right

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 0 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RRL : Box := [(56593902016227524,57772941641565597),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit

def boxR14RRR : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RRRL : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RRRLL : Box := [(57772941641565597,58951981266903670),(84890853024341283,85332992883843060),(5305678314021330,7074237752028440),(14618370264370620,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RRRLL : FullHigh.Rule := .corner [⟨⟨29663030076074752,[0, 2, 1, 3, 7]⟩,.terminal⟩,⟨⟨42394563961853184,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRLL : EfficientHigh.check ruleR14RRRLL boxR14RRRLL = true := by decide +kernel

theorem areaR14RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLL boxR14RRRLL).symm.trans geometryR14RRRLL) hit

def boxR14RRRLR : Box := [(57772941641565597,58951981266903670),(85332992883843060,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RRRLRL : Box := [(57772941641565597,58951981266903670),(85332992883843060,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14788351313956325),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RRRLRLL : Box := [(57772941641565597,58951981266903670),(85332992883843060,85554062813593949),(5305678314021330,7074237752028440),(14618370264370620,14788351313956325),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RRRLRLLL : Box := [(57772941641565597,58951981266903670),(85332992883843060,85554062813593949),(5305678314021330,7074237752028440),(14618370264370620,14788351313956325),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14RRRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRRLRLLL : EfficientHigh.check ruleR14RRRLRLLL boxR14RRRLRLLL = true := by decide +kernel

theorem areaR14RRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRLLL boxR14RRRLRLLL).symm.trans geometryR14RRRLRLLL) hit

def boxR14RRRLRLLR : Box := [(57772941641565597,58951981266903670),(85332992883843060,85554062813593949),(5305678314021330,7074237752028440),(14618370264370620,14788351313956325),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RRRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RRRLRLLR : EfficientHigh.check ruleR14RRRLRLLR boxR14RRRLRLLR = true := by decide +kernel

theorem areaR14RRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRLLR boxR14RRRLRLLR).symm.trans geometryR14RRRLRLLR) hit

theorem areaR14RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLRLL 7 hit with left | right
  · exact areaR14RRRLRLLL p w left
  · exact areaR14RRRLRLLR p w right

def boxR14RRRLRLR : Box := [(57772941641565597,58951981266903670),(85554062813593949,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14788351313956325),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14RRRLRLRL : Box := [(57772941641565597,58951981266903670),(85554062813593949,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14788351313956325),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]

def ruleR14RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRRLRLRL : EfficientHigh.check ruleR14RRRLRLRL boxR14RRRLRLRL = true := by decide +kernel

theorem areaR14RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRLRL boxR14RRRLRLRL).symm.trans geometryR14RRRLRLRL) hit

def boxR14RRRLRLRR : Box := [(57772941641565597,58951981266903670),(85554062813593949,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14788351313956325),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RRRLRLRR : EfficientHigh.check ruleR14RRRLRLRR boxR14RRRLRLRR = true := by decide +kernel

theorem areaR14RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRLRR boxR14RRRLRLRR).symm.trans geometryR14RRRLRLRR) hit

theorem areaR14RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLRLR 7 hit with left | right
  · exact areaR14RRRLRLRL p w left
  · exact areaR14RRRLRLRR p w right

theorem areaR14RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLRL 1 hit with left | right
  · exact areaR14RRRLRLL p w left
  · exact areaR14RRRLRLR p w right

def boxR14RRRLRR : Box := [(57772941641565597,58951981266903670),(85332992883843060,85775132743344838),(5305678314021330,7074237752028440),(14788351313956325,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RRRLRR : EfficientHigh.check ruleR14RRRLRR boxR14RRRLRR = true := by decide +kernel

theorem areaR14RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLRR boxR14RRRLRR).symm.trans geometryR14RRRLRR) hit

theorem areaR14RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLR 3 hit with left | right
  · exact areaR14RRRLRL p w left
  · exact areaR14RRRLRR p w right

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRL 1 hit with left | right
  · exact areaR14RRRLL p w left
  · exact areaR14RRRLR p w right

def boxR14RRRR : Box := [(57772941641565597,58951981266903670),(84890853024341283,85775132743344838),(5305678314021330,7074237752028440),(14618370264370620,14958332363542030),(-5516346593575438,-5381801554707744),(3399620991714097,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14RRRR : EfficientHigh.check ruleR14RRRR boxR14RRRR = true := by decide +kernel

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRR boxR14RRRR).symm.trans geometryR14RRRR) hit

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 5 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 0 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (113,4393,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-5650891632443131,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-5650891632443131,-5516346593575438),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(56593902016227524,58951981266903670),(84890853024341283,85775132743344838),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-5516346593575438,-5381801554707744),(2719696793371278,4079545190056917),(-7534522176590841,-7399977137723148),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (113,4393,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0113B008
